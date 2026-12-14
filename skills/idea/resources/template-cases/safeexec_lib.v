Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.Lists.List.
From SetsClass Require Import SetsClass.
From StateMonad.monadnrm Require Import monadbasic.

Import SetsNotation.
Local Open Scope sets.

Definition safe {Σ: Type} {A: Type} (σ : Σ) (c:  program Σ A) (X : A -> Σ -> Prop) := 
    forall r σ', c σ r σ' -> (r, σ') ∈ X.  

Definition safeExec {Σ: Type} {A: Type} (P: Σ -> Prop) (c: program Σ A) (X: A -> Σ -> Prop) :=
  exists σₕ, P σₕ /\ safe σₕ c X.


Definition hs_eval {Σ: Type}  {A: Type} (c : program Σ A) (P : Σ -> Prop) (P' : (Σ -> Prop)) (a : A) := 
  forall (σₕ : Σ), P σₕ -> exists (σₕ' : Σ), c σₕ a σₕ' /\ P' σₕ'.

(* ⥅  rightarrowplus *)
Notation " P '-@' s '-⥅' P' '♯' a " := (hs_eval s P P' a) (at level 70, no associativity).

Notation " P '-@' s '-→' P' " := (exists a,  hs_eval s P P' a) (at level 70, no associativity).


Import MonadNotation.
Local Open Scope stmonad.
(**********************************************************************************)
(*    safe exec  rules                                                            *)
(**********************************************************************************)
Ltac splits :=
  match goal with 
  | |- _ /\ _ => split;splits
  | |- _ => idtac end.

Local Ltac my_destruct Σ H :=
  match type of H with
  | exists (_ : ?A), _ =>  
              match A with 
              | Σ => let σ := fresh "σₕ" in destruct H as [σ H];my_destruct Σ H
              | program Σ ?A => let c := fresh "c" in destruct H as [c H];my_destruct Σ H
              | _ => destruct H as [? H];my_destruct Σ H
              end
  | _ /\ _ => let H0 := fresh "H" in 
              destruct H as [H H0];
              my_destruct Σ H;
              my_destruct Σ H0
  | _ \/ _ => destruct H as [H | H];
              my_destruct Σ H
  | _ => (discriminate || contradiction  || idtac)
  end.

Section  safeexec_rules.
  Context {Σ: Type}.

  Definition asrt : Type :=  Σ -> Prop.

  Ltac destructs H := my_destruct Σ H.

  (* ⟨ True ⟩  x = choice {0,1} ; y = x + choice {0, 1} ≾  x <- choice {0, 1}; y <- x + choice {0, 1}; store (x,y) ⟨ xₗ = ret.1 /\ yₗ = ret.2 ⟩

  { [| safeExec True (x <- choice {0, 1}; y <- x + choice {0, 1}; store (x,y)) X |]   }
  x = choice {0,1} ; y = x + choice {0, 1}

  { (x = 0 \/ x = 1) && (y = x + 0 \/ y = x + 1)  /\ [| safeExec True (x <- choice {0, 1}; y <- x + choice {0, 1}; store (x,y)) X |]   }
 
  { (x = 0 ) && (y = x + 0 \/ y = x + 1)  /\ [| safeExec True (x <- choice {0, 1}; y <- x + choice {0, 1}; store (x,y))) X |]   \/
    (x = 1) && (y = x + 0 \/ y = x + 1)  /\ [| safeExec True (x <- choice {0, 1}; y <- x + choice {0, 1}; store (x,y)) X |]   }

  hs_eval' (x <- choice {0, 1}) True ((fun _ => True) 0) 0

   { (x = 0 ) && (y = x + 0 \/ y = x + 1)  /\ [| safeExec True (y <- 0 + choice {0, 1}; store (0,y)) X |]   \/
    (x = 1) && (y = x + 0 \/ y = x + 1)  /\ [| safeExec True (x <- choice {0, 1}; y = x + choice {0, 1}) X |]   }


  {∃ x' y'. x = x'  /\ y = y'  /\  [| safeExec (x' = x /\ y' = y) (return tt) X |]  } *)

  Lemma return_eq : forall {A : Type} (s: Σ) s0 (a a0: A),
    (return a) s a0 s0 <-> s0 = s /\ a0 = a.
  Admitted.


  Lemma highstependret_derive : forall  {A : Type} (c1: program Σ A)  (P  : Σ -> Prop) a P',
  P -@ c1 -⥅ (P' a) ♯ a ->
  (forall X, safeExec P (c1) X ->  safeExec (P' a) (return a) X).
  Admitted.


  Lemma highstepend_derive : forall  (c1: program Σ unit)  (P  : Σ -> Prop) P',
  P -@ c1 -→ P' ->
  (forall X, safeExec P (c1) X ->  safeExec P' (return tt) X).
  Admitted.

  
  Lemma highstepbind_derive : forall  {A B: Type} (c1: program Σ A) (c2: A -> program Σ B) (P  : Σ -> Prop) a P',
  P -@ c1 -⥅ (P') ♯ a ->
  (forall X, safeExec P (x <- c1;; c2 x) X ->  safeExec (P') (c2 a) X).
  Admitted.

  Lemma highstepseq_derive : forall  {A B: Type} (c1: program Σ A) (c2:  program Σ B) (P P': Σ -> Prop),
    P -@ c1 -→ P'  ->
    (forall X, safeExec P (c1 ;; c2) X ->  safeExec P' c2 X).
  Admitted.


  Lemma highret_eval1 : forall {A: Type}  (P  : Σ -> Prop) (a: A), 
    P -@ (return a) -→ P.
  Admitted.

  Lemma highret_eval2 : forall {A: Type}  (P  : Σ -> Prop) (a: A), 
    P -@ (return a) -⥅ P ♯ a.
  Admitted.

  Lemma hsevalbind_derive : forall  {A B: Type} (c1: program Σ A) (c2: A -> program Σ B) (P  : Σ -> Prop) P' a Q b,
  P -@ c1 -⥅ (P' a) ♯ a ->  (P' a) -@ (c2 a) -⥅ (Q b) ♯ b ->
  P -@ (x  <- c1 ;; c2 x) -⥅ (Q b) ♯ b.
  Admitted.

  Lemma hsevalbind_derive' : forall  {A B: Type} (c1: program Σ A) (c2: A -> program Σ B) (P  : Σ -> Prop) P' a Q b,
  P -@ c1 -⥅ P' ♯ a ->  P' -@ (c2 a) -⥅ Q ♯ b ->
  P -@ (x  <- c1 ;; c2 x) -⥅ Q ♯ b.
  Admitted.

  Lemma hsevalchoice_left_derive:
    forall {A: Type} (c1 c2: program Σ A) (P  : Σ -> Prop) Q a,
      P -@ c1 -⥅ Q ♯ a ->
      P -@ (choice c1 c2) -⥅ Q ♯ a.
  Admitted.

  Lemma hsevalchoice_right_derive:
    forall {A: Type} (c1 c2: program Σ A) (P: Σ -> Prop) Q a,
      P -@ c2 -⥅ Q ♯ a ->
      P -@ (choice c1 c2) -⥅ Q ♯ a.
  Admitted.

  Lemma hsevaltest_derive:
    forall (P: Σ -> Prop) (Q: Prop) a,
      Q -> P -@ (test Q) -⥅ P ♯ a.
  Admitted.

  Lemma safeExec_ex : forall {A B: Type} (P: A -> Σ -> Prop) (c:  program Σ B) X,
  (exists a, safeExec (P a) (c) X) <->  safeExec (fun σ => exists a, P a σ) (c) X.
  Admitted.


  Lemma safeExec_prorefine: forall {A : Type} (c1 c2: program Σ A)  (P  : Σ -> Prop) X,
  c2 ⊆ c1 ->
  safeExec P c1 X -> safeExec P c2 X.
  Admitted.


  Lemma safeExec_proequiv: forall {A : Type} (c1 c2: program Σ A)  (P  : Σ -> Prop) X,
  c1 == c2 ->
  safeExec P c1 X -> safeExec P c2 X.
  Admitted.

  Lemma hs_eval_proequiv: forall {A : Type} (c1 c2: program Σ A)  (P  Q: Σ -> Prop) a,
  c1 == c2 ->
  P -@ c1 -⥅ Q ♯ a ->
  P -@ c2 -⥅ Q ♯ a.
  Admitted.

  Lemma safeExec_bind : forall {A B: Type} (c1: program Σ A) (c2: A -> program Σ B) (P : Σ -> Prop) ,
    forall X, safeExec P (x <- c1 ;; c2 x) X ->
    exists X', safeExec P c1 X' /\
    (forall P' a, safeExec P'  (return a) X' -> 
              safeExec P' (c2 a) X).
  Admitted.


  Lemma safeExec_bind' : forall {A B: Type} (c1: program Σ A) (c2: A -> program Σ B) (P : Σ -> Prop) P',
    (forall X, safeExec P c1 X -> exists a, safeExec (P')  (return a) X) ->
    (forall X, safeExec P (x <- c1 ;; c2 x) X -> exists a, safeExec (P') (c2 a) X).
  Admitted.

  Lemma safeExec_choice_left: forall {A: Type} (c1 c2: program Σ A) P X,
    safeExec P (choice c1 c2) X ->
    safeExec P c1 X.
  Admitted.

  Lemma safeExec_choice_right: forall {A: Type} (c1 c2: program Σ A) P X,
    safeExec P (choice c1 c2) X ->
    safeExec P c2 X.
  Admitted.

  Lemma safeExec_test_bind: forall {A: Type} (Q: Prop) (c: program Σ A) P X,
    Q ->
    safeExec P (test Q;; c) X ->
    safeExec P c X.
  Admitted.

  Lemma safeExec_bind_rightsubst : forall {A B: Type} (c1: program Σ A) (c2 c2': A -> program Σ B) (P : Σ -> Prop) X X',
    (forall σ a, safe σ (c2 a) X -> safe σ (c2' a) X') ->
    (safeExec P (x <- c1 ;; c2 x) X -> safeExec P (x <- c1 ;; c2' x) X').
  Admitted.

  Lemma safeExec_subst : forall {A: Type} (c1 c1': program Σ A)  (P : Σ -> Prop) X X',
    (forall σ, safe σ c1 X -> safe σ c1' X') ->
    (safeExec P (c1) X -> safeExec P (c1') X').
  Admitted.

  Lemma safeExec_monad_Atrue_finnal: forall  {A: Type} (m: MONAD A) ,
    safeExec ATrue m (fun r x => m tt r x).
  Admitted.

  Lemma safeExec_return_Atrue_finnal: forall  {A: Type}  (m: program Σ A) (l : A) (σ: Σ) ,
    safeExec ATrue (return l) (fun r x => m σ r x) ->
    exists σ', m σ l σ'.
  Admitted.

  Lemma safeExec_choice_l {A: Type}:
    forall (c0 c1: program Σ A) X (s: Σ -> Prop),
      safeExec s (choice c0 c1) X -> safeExec s c0 X.
  Admitted.
  
  (* same as choice_l *)
  Lemma safeExec_choice_r {A: Type}:
    forall (c0 c1: program Σ A) X (s: Σ -> Prop),
      safeExec s (choice c0 c1) X -> safeExec s c1 X.
  Admitted.

  Lemma safeExec_test {A: Type}:
    forall (s: Σ -> Prop) (P: Prop) (c: program Σ A) X,
      P ->
      safeExec s (test P;; c) X ->
      safeExec s c X.
  Admitted.

  Lemma hseval_stateless_ret: forall  {A: Type}  (m: MONAD A) (a : A),
    m tt a tt ->
    ATrue -@ m -⥅ ATrue ♯ a.
  Admitted.

End  safeexec_rules.

#[export] Instance safeExec_programrefine_impl_Proper
  {Σ: Type} {A: Type} (P: Σ -> Prop):
  Proper (Sets.included ==> eq ==> (Basics.flip Basics.impl)) (@safeExec Σ A P).
Admitted.

#[export] Instance safeExec_programequiv_iff_Proper
  {Σ: Type} {A: Type} (P: Σ -> Prop):
  Proper (Sets.equiv ==> eq ==>  iff) (@safeExec Σ A P).
Admitted.

#[export] Instance safeExec_programequiv_iff_Proper'
  {Σ: Type} {A: Type} (P: Σ -> Prop):
  Proper (Sets.equiv ==> eq ==>  iff) (@safeExec Σ A P).
Admitted.

#[export] Instance hseval_programequiv_Proper
  {Σ: Type} {A: Type}:
  Proper (Sets.equiv ==> eq ==> eq ==> eq ==> iff ) (@hs_eval Σ A).
Admitted.

#[export] Instance hseval_programequiv_Proper'
  {Σ: Type} {A: Type}:
  Proper (Sets.equiv ==> eq ==> eq ==> eq ==> iff ) (@hs_eval Σ A).
Admitted.

Lemma  program_para_equiv {Σ: Type} {A B: Type}: forall 
  (f1 f2: A -> program Σ B),
  f1 == f2 -> forall x, f1 x == f2 x.
Admitted.

Arguments program_para_equiv {Σ} {A B}%type_scope [f1] [f2].

Ltac __prove_by_one_abs_step x :=
  match goal with
  | H: safeExec ?P1 (bind ?c11 ?c12) ?X |- safeExec ?P2 ?c2 ?X =>
      unify (c12 x) c2; 
      refine (highstepbind_derive _ _ _ x P2 _ X H);
      clear H
  end.

Tactic Notation "prove_by_one_abs_step" uconstr(x) :=
  __prove_by_one_abs_step x.

Ltac abs_choice_left :=
  apply hsevalchoice_left_derive.

Ltac abs_choice_right :=
  apply hsevalchoice_right_derive.

Ltac abs_test_step :=
  match goal with
  | |- hs_eval (test _) _ _ _ => apply hsevaltest_derive
  | |- hs_eval (bind (test _) _) ?P ?Q ?a =>
         refine (hsevalbind_derive' _ _ _
                   P tt Q a _ _);
          [ apply hsevaltest_derive | ]
  | |- hs_eval (seq (test _) _) ?P ?Q ?a =>
         refine (hsevalbind_derive' _ _ _
                   P tt Q a _ _);
          [ apply hsevaltest_derive | ]
  end.

Ltac abs_return_step :=
  apply highret_eval2.

Ltac safe_step H :=
  match type of H with
  | safeExec _ (seq (test _ ) _) _ => apply safeExec_test in H; [try safe_step H | auto]
  end.

Ltac safe_choice_l H :=
  apply safeExec_choice_l in H; try safe_step H.

Ltac safe_choice_r H :=
  apply safeExec_choice_r in H; try safe_step H.

Ltac safe_equiv :=
  eapply safeExec_proequiv; eauto.  

