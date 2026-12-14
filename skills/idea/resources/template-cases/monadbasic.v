Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.Lists.List.
Require Import Lia.
From SetsClass Require Import SetsClass.
From FP Require Import SetsFixedpoints.


Import SetsNotation.
Local Open Scope sets.


Section  stmonad.
  Context {Σ: Type}.
  Definition M (A: Type) : Type := Σ -> A.
  Definition ret {A: Type}(a: A) : M A := fun _ => a.
  Definition rbind {A B: Type}(m: M A)(f: A -> M B): M B :=
    fun s => f (m s) s.
  Definition getst: M Σ := fun s => s.

  Definition program (A: Type): Type := Σ -> A -> Σ -> Prop.

  Coercion M_to_program {A: Type}(m: M A): program A :=
              fun s1 a s2 => a = m s1 /\ s2 = s1.

  Definition step : Type := Σ -> Σ -> Prop.

  Coercion step_to_program (m: step): program unit :=
              fun s1 a s2 => a = tt /\ m s1 s2.

  Definition bind {A B: Type}(m: program A)(f: A -> program B): program B :=
      fun s1 b s2  => exists a s0, m s1 a s0 /\ f a s0 b s2. 
  
  Definition seq  {A B: Type} (m1: program A)(m2: program B) : program B  := bind m1 (fun _ => m2).

  Definition mcompose {A B C:Type}
  (f: A -> program B) (g: B -> program C): (A -> program C) :=
    fun x => bind (f x) g.

  Definition choice {A: Type}
    (f g: program A): program A := f ∪ g.

  Definition test (P: Prop): program unit :=
    fun s1 _ s2 => s1 = s2 /\ P.

  (* do not return anything, encoded by returning the dummy constant tt. *)
  Definition put (s: Σ) : program unit := fun s1 a s2 => a = tt /\ s2 = s.

  Definition Id {A: Type} (a: A) : program A := M_to_program (ret a).

End  stmonad.


Module MonadNotation.

  Declare Scope stmonad_scope.
  Delimit Scope stmonad_scope with stmonad.

  Notation "c >>= f" := (@bind _ _ _  c f) (at level 58, left associativity) : stmonad_scope.
  Notation "f =<< c" := (@bind _ _ _ c f) (at level 61, right associativity) : stmonad_scope.
  Notation "f >=> g" := (@mcompose _ _ _ _ f g) (at level 61, right associativity) : stmonad_scope.

  Notation "'return' v" := (M_to_program (ret v)) (at level 60, no associativity) : stmonad_scope.
  Notation "'get'" := (M_to_program (getst)) (at level 60, no associativity) : stmonad_scope.

  Notation "e1 ;; e2" := (@seq _ _ _ e1 e2)
    (at level 61, right associativity) : stmonad_scope.

  Notation "x <- c1 ;; c2" := (@bind _ _ _  c1 (fun x => c2))
    (at level 61, c1 at next level, right associativity) : stmonad_scope.
  
  Notation " x : T <- c1 ;; c2" :=(@bind _ _ _ c1 (fun x : T => c2))
    (at level 61, c1 at next level, right associativity) : stmonad_scope.

  Notation "' pat <- c1 ;; c2" :=
    (@bind _ _ _  c1 (fun x => match x with pat => c2 end))
    (at level 61, pat pattern, c1 at next level, right associativity) : stmonad_scope.

  Notation "'let*' p ':=' c1 'in' c2" := (@bind _ _ _  c1 (fun p => c2))
    (at level 61, p as pattern, c1 at next level, right associativity) : stmonad_scope.

  Notation "'MONAD' A " := (@program unit A) (at level 60, no associativity) : stmonad_scope.

End MonadNotation.

Arguments program Σ%type_scope A%type_scope: clear implicits.

Section mono_and_continuous_lemmas.

  Definition increasing {A: Type} {_SETS_A : Sets.SETS A} (T : nat -> A):= @sseq_mono A _SETS_A T.
  Definition mono {A: Type} {_SETS_A : Sets.SETS A}  {B: Type} {_SETS_B : Sets.SETS B}  
    (f : A -> B) := Proper (Sets.included ==> Sets.included) f.
  Definition continuous {A: Type} {_SETS_A : Sets.SETS A} {B: Type} {_SETS_B : Sets.SETS B} 
    (f : A -> B) := @sseq_continuous  A _SETS_A B _SETS_B f.
  Context {Σ: Type}.

  Lemma increasing_mono_increasing:
  forall {A B: Type} {_SETS_A : Sets.SETS A}  {_SETS_B : Sets.SETS B}
         (f: A -> B)
         (l: nat -> A),
    increasing l -> mono f -> increasing (fun n => f (l n)).
  Admitted.


  Lemma increasing_program_plus : forall {A B:Type} (m n: nat) (c: nat -> A -> program Σ B), 
    increasing c -> c n ⊆ c (n + m).
  Admitted.


  Lemma increasing_program_le : forall {A B:Type} (m n: nat) (c: nat -> A -> program Σ B), 
    n <= m ->  increasing c -> c n ⊆ c m.
  Admitted.


  Lemma bind_omega_union_distr_l:
  forall
    {A B: Type}
    (c1: program Σ A)
    (c2: nat -> A ->program Σ B),
    bind c1 (⋃ c2) == ⋃ (fun n => bind c1 (c2 n)).
  Admitted.

  Lemma bind_omega_union_distr_r:
  forall
    {A B: Type}
    (c1: nat -> program Σ A)
    (c2: A -> program Σ B),
    bind (⋃ c1) c2  == ⋃ (fun n => bind (c1 n) c2).
  Admitted.

  Lemma bind_omega_union_distr_r':
  forall
    {A B C: Type}
    (c1: nat -> A -> program Σ B)
    (c2: B -> program Σ C) a,
    bind ((⋃ c1) a) c2  == ⋃ (fun n => bind (c1 n a) c2).
  Admitted.

  Lemma mcompose_omega_union_distr_r:
  forall
    {A B C: Type}
    (c1: nat -> A -> program Σ B)
    (c2: B -> program Σ C),
    mcompose (⋃ c1) c2  == ⋃ (fun n => mcompose (c1 n) c2).
  Admitted.

  Lemma bind_omega_union_distr_both:
  forall
    {A B C: Type}
    (c1: nat -> A -> program Σ B)
    (c2: nat -> B -> program Σ C),
    increasing c1 -> increasing c2 ->
    (fun a => bind ((⋃ c1) a) (⋃ c2)) == ⋃ (fun n => fun a => bind (c1 n a) (c2 n)).
  Admitted.

  Lemma bind_mono_left:
    forall {A B: Type}  (c2: A -> program Σ B),
      mono (fun c1 => (bind c1 c2)).
  Admitted.

  Lemma bind_mono_left':
    forall {A B C D: Type}  (c2: D -> B -> program Σ C) a,
      mono (fun (c1:A -> program Σ B) => (fun d => bind (c1 a) (c2 d))).
  Admitted.

  Lemma bind_mono_right:
    forall {A B: Type}  (c1: program Σ A),
      mono (fun (c2 : A -> program Σ B) => (bind c1 c2)).
  Admitted.

  Lemma bind_mono_compose_right:
    forall {A B C: Type}  (c1: A -> program Σ B) (f: (A -> program Σ C) -> (B -> program Σ C)),
      mono f ->
      mono (fun (c2 : A -> program Σ C) =>(fun a => (bind (c1 a) (f c2)))).
  Admitted.

  Lemma bind_continuous_left:
    forall {A B: Type}  (c2: A -> program Σ B),
      continuous (fun c1 => (bind c1 c2)).
  Admitted.

  Lemma bind_continuous_right:
    forall {A B: Type}  (c1: program Σ A),
      continuous (fun (c2: A -> program Σ B)  => (bind c1 c2)).
  Admitted.
  

  Lemma bind_continuous_compose_right:
    forall {A B C: Type}  (c1: A -> program Σ B) (f: (A -> program Σ C) -> (B -> program Σ C)),
      continuous f ->
      continuous (fun (c2 : A -> program Σ C) => (fun a => (bind (c1 a) (f c2)))).
  Admitted.

  Lemma  omega_union_introa: forall {A B: Type} (l: nat -> A -> program Σ B) a,
    (⋃ l) a == (⋃ (fun n => l n a)).
  Admitted.
  
  Lemma choice_proper: forall {A: Type},
    Proper (Sets.included ==> Sets.included ==> Sets.included) (@choice Σ A).
  Admitted.

  Lemma choice_equiv_equiv : forall {A : Type} (c1 c2 c3 c4 : program Σ A), c1 == c2 -> c3 == c4 -> choice c1 c3 == choice c2 c4.
  Admitted.
   
  Lemma choice_mono_right: forall {A: Type} (c1: program Σ A),
    mono (fun c2 => choice c1 c2).
  Admitted.

  Lemma choice_continuous_right: forall {A: Type} (c1: program Σ A),
    continuous (fun c2 => choice c1 c2).
  Admitted.

  Lemma choice_mono_compose_right: forall {A B: Type} (c1: program Σ A) (f: program Σ B -> program Σ A),
    mono f ->
    mono (fun c2 => choice c1 (f c2)).
  Admitted.

  Lemma choice_continuous_compose_right: forall {A B: Type} (c1: program Σ A) (f: program Σ B -> program Σ A),
    continuous f ->
    continuous (fun c2 => choice c1 (f c2)).
  Admitted.

  Lemma choice_omega_union_distr_l:
  forall
    {A: Type}
    (c1: program Σ A)
    (c2: nat -> program Σ A),
    choice c1 (⋃ c2) == ⋃ (fun n => choice c1 (c2 n)).
  Admitted.

End mono_and_continuous_lemmas.

Section  while_monad.

  Context {Σ: Type}.
  Import MonadNotation.
  Local Open Scope stmonad.

  Definition while_f (cond:  (program Σ bool))  (body : (program Σ unit)) 
                     (W :  Σ -> unit -> Σ -> Prop) 
                        : Σ -> unit -> Σ -> Prop :=
  (x <- cond ;; (match x with 
  | true =>  seq body (fun (s': Σ ) => W s') 
  | false => M_to_program (ret tt)
  end)).
  
 (* program Σ bool *) (* program Σ unit *)
  Definition while (cond: (program Σ bool)) (body : program Σ unit)  := Lfix (while_f cond body).

  Definition whileret_f {A: Type}  (cond: A -> (program Σ bool)) (body : A -> (program Σ A)) 
                     (W :  A -> program Σ A) 
                        : A -> program Σ A :=
  fun a => (x <- (cond a) ;; match x with 
  | true =>  bind (body a) W
  | false => M_to_program (ret a)
  end).

  Definition whileret {A: Type}  (cond: (A -> (program Σ bool))) (body : A -> (program Σ A))  := Lfix (whileret_f cond body).

  Definition whilebreak_f {A B: Type} (body: A -> program Σ (A + B)) (W: A -> program Σ B): A -> program Σ B :=
    fun a =>
      x <- body a;;
      match x with
      | inl a' => W a'
      | inr b => return b
      end.

  Definition whilebreak {A B: Type} (body: A -> program Σ (A + B)): A -> program Σ B :=
    Lfix (whilebreak_f body).

  Definition Repeat_f  (body : (program Σ unit)) 
                      (W :  Σ -> unit -> Σ -> Prop) 
                          : Σ -> unit -> Σ -> Prop :=
    W ;; body.

  Definition Repeat (body : (program Σ unit))  := Lfix (Repeat_f body).

  Definition return_some {A: Type} (a: option A): program Σ bool :=
    match a with 
    | Some _ => return true
    | None => return false
    end.
    
  Lemma whilef_mono:
    forall cond body,
    mono (fun x => while_f cond body x).
  Admitted.

  Lemma whilef_continuous:
    forall cond body,
    continuous (fun x => while_f cond body x).
  Admitted.

  Lemma whileretf_mono:
    forall {A: Type}  cond (body : A -> (program Σ A)),
    mono (fun x => whileret_f cond body x).
  Admitted.

  Lemma whileretf_continuous:
    forall {A: Type}  cond (body : A -> (program Σ A)),
    continuous (fun x => whileret_f cond body x).
  Admitted.

  Lemma whilebreak_f_mono:
    forall {A B} (body: A -> program Σ (A + B)),
      mono (whilebreak_f body).
  Admitted.

  Lemma whilebreak_f_continuous:
    forall {A B} (body: A -> program Σ (A + B)),
      continuous (whilebreak_f body).
  Admitted.

  Lemma Repeatf_mono:
    forall body,
    mono (fun x => Repeat_f body x).
  Admitted.

  Lemma Repeatf_continuous:
    forall body,
    continuous (fun x => Repeat_f body x).
  Admitted.

End  while_monad.

Section monad_equiv_lemmas.

  Context {Σ: Type}.
  Import MonadNotation.
  Local Open Scope stmonad.

  Lemma bind_equiv {A B: Type}: forall (c1 c1': program Σ A) (c2 c2': A -> program Σ B), 
    c1 == c1' -> c2 == c2'  ->
    bind c1 c2  == bind c1' c2'.
  Admitted.


  Lemma bindpat_equiv {A B: Type}: forall (c1 c1': program Σ A) (c2 c2': A -> program Σ B), 
    c1 == c1' -> c2 == c2'  ->
    ' pat <- c1 ;; (c2 pat) == ' pat <- c1' ;; (c2' pat).
  Admitted.


  Lemma bind_mcompose {A B C: Type}: forall (c1 : program Σ A) (c2: A -> program Σ B) (c3: B -> program Σ C), 
    bind (bind c1 c2) c3  == bind c1 (mcompose c2 c3).
  Admitted.

  Lemma mcompose_assoc {A B C D: Type}: 
    forall (c1 : A -> program Σ B) (c2: B -> program Σ C) (c3: C -> program Σ D), 
    mcompose (mcompose c1 c2) c3 == mcompose c1 (mcompose c2 c3).
  Admitted.

  (* Lemma bind_mcompose2 {A B C: Type}: forall (c1 : program Σ A) (c2: A -> program Σ B) (c3: B -> program Σ C), 
     bind c1 (bind c2 c3) == ?.
  Proof. *)

  Lemma while_unfold: forall (cond: (program Σ bool)) (body : program Σ unit), 
    while cond body == (x <- cond ;; 
                      (if x then  body;; while cond body
                       else return tt)).
  Admitted.


  Lemma whileret_unfold: forall {A: Type} (cond: (A -> (program Σ bool))) (body : A -> (program Σ A))  (a: A), 
    whileret cond body a == (x <- (cond a);; 
                            if x then y <- body a ;; whileret cond body y
                                else return a).
  Admitted.

  Lemma whilebreak_unfold:
    forall {A B} (body: A -> program Σ (A + B)),
    whilebreak body == fun a =>
                         x <- body a;; 
                         match x with
                         | inl a0 => whilebreak body a0
                         | inr b0 => return b0
                         end.
  Admitted.

  Lemma bind_ID_left : forall {A B : Type} (m : A -> program Σ B),
    Id >=> m == m.
  Admitted.

  Lemma bind_ID_right  : forall {A : Type} (m : program Σ A),
    x <- m ;; Id x == m.
  Admitted.


  Lemma bind_ret_left : forall {A B : Type} x (m : A -> program Σ B),
    bind (return x) m == m x.
  Admitted.

  
  Lemma bind_seq_equiv {A B C: Type}: 
    forall (c0: program Σ A) (c1: program Σ B) (c2: B -> program Σ C),
      x <- (c0;; c1);; c2 x == c0;; x <- c1;; c2 x.
  Admitted.

  Lemma bind_fun_seq_equiv {A B C D: Type}: 
    forall (c0: D -> program Σ A) (c1: program Σ B) (c2: B -> program Σ C),
      (fun d => x <- (c0 d;; c1);; c2 x) == (fun d => ((c0 d);; x <- c1;; c2 x)).
  Admitted.
  

  
  (* same as bind_seq_equiv *)
  Lemma bind_bind_equiv {A B C: Type}: 
    forall (c0: program Σ A) (c1: A -> program Σ B) (c2: B -> program Σ C),
      x <- (y <- c0;; c1 y);; c2 x == y <- c0;; x <- c1 y;; c2 x.
  Admitted.

  Lemma bind_choice_equiv {A B: Type}: 
    forall (c0 c1: program Σ A) (c2: A -> program Σ B),
      x <- (choice c0 c1);; c2 x == choice (x <- c0;; c2 x) (x <- c1;; c2 x).
  Admitted.

  Lemma choice_bind_equiv {A B: Type}: 
    forall (c0: program Σ A) (c1 c2: A -> program Σ B),
      x <- c0 ;; (choice (c1 x) (c2 x)) == choice (bind c0 c1) (bind c0 c2).
  Admitted.

  Lemma choice_comm {A: Type}:
    forall (c0 c1: program Σ A),
      choice c0 c1 == choice c1 c0.
  Admitted.

  Lemma choice_case_equiv {A: Type}:
    forall (c0 c1 c2 c3: program Σ A),
      c0 == c2 ->
      c1 == c3 ->
      choice c0 c1 == choice c2 c3.
  Admitted.

  Lemma return_equiv {A B: Type}: 
    forall (a: A) (c: A -> program Σ B),
      x <- return a;; c x == c a.
  Admitted.

  Lemma return_equiv' {A B C: Type}: 
    forall (f: A -> B) (c: A -> B -> program Σ C),
       (fun k => x <- return (f k);; c k x) == (fun k => c  k (f k)).
  Admitted.

  Lemma common_step_equiv {A B: Type}:
    forall (c0: program Σ A) (c1 c2: A -> program Σ B),
      (forall a, c1 a == c2 a) ->
      x <- c0;; c1 x == x <- c0;; c2 x.
  Admitted.
  
  Lemma choice_l_equiv {A: Type}:
    forall (c0 c1: program Σ A),
      c1 == ∅ -> choice c0 c1 == c0.
  Admitted.

  Lemma choice_r_equiv {A: Type}:
    forall (c0 c1: program Σ A),
      c0 == ∅ -> choice c0 c1 == c1.
  Admitted.


End monad_equiv_lemmas.



Section Program_trans.
  Context {Σ₁ Σ₂: Type}.

  Definition programcall  {A : Type} (f: Σ₁ -> Σ₂) (g : Σ₂ -> Σ₁) 
                          (c: program Σ₂ A) : program Σ₁ A :=
    fun s1 a s2 => exists s0, c (f s1) a s0 /\ s2 = (g s0).
  
End Program_trans.



#[export] Instance programbind_Proper
  {Σ: Type} {A B: Type}:
  Proper (Sets.equiv ==> Sets.equiv ==> Sets.equiv ) (@bind Σ A B).
Admitted.


#[export] Instance programseq_Proper
  {Σ: Type} {A B: Type}:
  Proper (Sets.equiv ==> Sets.equiv ==> Sets.equiv ) (@seq Σ A B).
Admitted.

#[export] Instance programmcomposeProper
  {Σ: Type} {A B C: Type}:
  Proper (Sets.equiv ==> Sets.equiv ==> Sets.equiv ) (@mcompose Σ A B C).
Admitted.

#[export] Instance programbindpat_Proper
  {Σ: Type}  {A B: Type}:
  Proper (Sets.equiv ==> Sets.equiv ==> Sets.equiv )  (fun c1 c2 => (@bind Σ A B  c1 (fun x => match x with pat => c2 end))).
Admitted.

#[export] Instance programbind_included_Proper
  {Σ: Type} {A B: Type}:
  Proper (Sets.included ==> Sets.included  ==> Sets.included ) (@bind Σ A B).
Admitted.

Definition ATrue {Σ: Type} : Σ -> Prop := fun _ => True.


Ltac prog_nf :=
  repeat 
  (rewrite bind_seq_equiv || 
   rewrite bind_bind_equiv ||
   rewrite bind_choice_equiv ||
   rewrite return_equiv || 
   rewrite return_equiv').

Ltac prog_nf_in H :=
  repeat 
  (rewrite bind_seq_equiv in H || 
   rewrite bind_bind_equiv in H ||
   rewrite bind_choice_equiv in H ||
   rewrite return_equiv in H || 
   rewrite return_equiv' in H).

Tactic Notation "prog_nf" "in" hyp(H) :=
  prog_nf_in H.