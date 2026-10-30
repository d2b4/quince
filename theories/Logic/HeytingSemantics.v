(** Propositional formulas evaluated in Heyting and Boolean algebras,
    and the soundness of natural deduction for them. Over the signature
    [prop_sig A], with no function symbols and every predicate nullary,
    a formula is evaluated in a Heyting algebra [H] under a valuation
    [v : A -> H]: [⊥] as bottom, an atom by [v], the connectives as
    implication, meet and join, and a quantifier as the value of its
    body, which the atoms make independent of terms. Evaluation is then
    invariant under substitution, and every rule of intuitionistic
    natural deduction is sound: a derivation of [φ] from [Γ] gives
    [⋀Γ ≤ φ]. Classically, Peirce's law holds in every Boolean algebra,
    with the implication [¬x ∨ y], so classical natural deduction is
    sound there.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Corollary 71 and Fact 75 (p. 25),
    there for complete algebras and all first-order formulas. Reading
    the quantifiers as their bodies is a choice of this file, not the
    paper's: it makes the quantifier rules sound, so that soundness goes
    by induction over derivations that pass through quantified formulas.

    Contents:
    1. Propositional formulas
    2. Evaluation
    3. Soundness for Heyting algebras
    4. Soundness of classical deduction for Boolean algebras

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction; TypeTheory Binding,
    Substitution; Hierarchy Operations, Notations, FinSets, List,
    Lattice, LatticeOrder, BoundedLattice, Complement,
    DistributiveLattice, BooleanAlgebra, Exponential, Heyting; HoTT
    Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets List Lattice LatticeOrder
  BoundedLattice Complement DistributiveLattice BooleanAlgebra Exponential Heyting.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Propositional formulas *)

Definition prop_sig (A : Type) : FolSig
  := Build_FolSig Empty (fun e => match e with end) A (fun _ => 0%nat).

Definition patom {A : Type} {n : nat} (P : A) : form (prop_sig A) n
  := fatom (P : fol_pred (prop_sig A)) (fun i : Fin 0 => Empty_rec i).

(** Quantifier-free formulas. *)
Fixpoint qfree {Sg : FolSig} {n : nat} (φ : form Sg n) : Type
  := match φ with
     | @fbot _ _ => Unit
     | @fatom _ _ _ _ => Unit
     | @fimp _ _ φ ψ => (qfree φ * qfree ψ)%type
     | @fand _ _ φ ψ => (qfree φ * qfree ψ)%type
     | @forr _ _ φ ψ => (qfree φ * qfree ψ)%type
     | @fall _ _ _ => Empty
     | @fex _ _ _ => Empty
     end.

Example qfree_peirce {A : Type} (P Q : A)
  : qfree (fimp (fimp (fimp (patom (n := 0) P) (patom Q)) (patom P)) (patom P))
  := ((tt, tt, tt), tt).

(** * 2. Evaluation *)

Section Eval.

  Context {A H : Type} `{IsHeytingAlgebra H} (v : A -> H).

  Fixpoint heval {n : nat} (φ : form (prop_sig A) n) : H
    := match φ with
       | @fbot _ _ => ⊥
       | @fatom _ _ P _ => v P
       | @fimp _ _ φ ψ => himp (heval φ) (heval ψ)
       | @fand _ _ φ ψ => heval φ ⊓ heval ψ
       | @forr _ _ φ ψ => heval φ ⊔ heval ψ
       | @fall _ _ φ => heval φ
       | @fex _ _ φ => heval φ
       end.

  (** A list of hypotheses is evaluated as their meet. *)
  Fixpoint heval_ctx {n : nat} (Γ : list (form (prop_sig A) n)) : H
    := match Γ with
       | nil => ⊤
       | φ :: Γ => heval_ctx Γ ⊓ heval φ
       end.

  Example heval_patom (P : A) : heval (patom (n := 0) P) = v P := idpath.

  Lemma heval_fsubst {m : nat} (φ : form (prop_sig A) m) {n : nat}
    (σ : Fin m -> term (prop_sig A) n) : heval (fsubst φ σ) = heval φ.
  Proof.
    revert n σ.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intros n σ; cbn.
    1, 2: reflexivity.
    1-3: exact (ap011 _ (IHφ _ σ) (IHψ _ σ)).
    1, 2: exact (IH _ _).
  Qed.

  Lemma heval_ctx_shift {n : nat} (Γ : list (form (prop_sig A) n))
    : heval_ctx (ctx_shift Γ) = heval_ctx Γ.
  Proof.
    induction Γ as [|φ Γ IH].
    - reflexivity.
    - exact (ap011 meet IH (heval_fsubst φ _)).
  Qed.

  Lemma heval_ctx_inlist {n : nat} (Γ : list (form (prop_sig A) n)) (φ : form (prop_sig A) n)
    : InList φ Γ -> heval_ctx Γ ≤ heval φ.
  Proof.
    induction Γ as [|ψ Γ IH].
    - intros [].
    - intros [p | i].
      + destruct p. exact (meet_le_r _ _).
      + exact (transitivity (meet_le_l _ _) (IH i)).
  Qed.

  (** Disjunction elimination in a Heyting algebra. *)
  Lemma heyting_join_elim {z x y c : H} (h : z ≤ x ⊔ y) (hx : z ⊓ x ≤ c) (hy : z ⊓ y ≤ c)
    : z ≤ c.
  Proof.
    assert (k : z ≤ himp z c).
    { refine (transitivity h (join_le_case _ _ _ _ _)); apply himp_adjoint_r.
      - exact (transport (fun w => w ≤ c) (meet_comm z x) hx).
      - exact (transport (fun w => w ≤ c) (meet_comm z y) hy). }
    exact (transport (fun w => w ≤ c) (meet_idem z) (himp_adjoint_l k)).
  Qed.

  (** * 3. Soundness for Heyting algebras *)

  (** Every rule is sound; Peirce's law is sound where the algebra
      validates it. *)
  Theorem nd_sound (m : ndmode)
    (hp : m = clas -> forall x y z : H, z ≤ himp (himp (himp x y) x) x)
    {n : nat} {Γ : list (form (prop_sig A) n)} {φ : form (prop_sig A) n} (d : nd m Γ φ)
    : heval_ctx Γ ≤ heval φ.
  Proof.
    induction d as [n Γ φ i | n Γ φ ψ d IH | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ d IH | n Γ φ ψ d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ d1 IH1 d2 IH2 d3 IH3
                   | n Γ φ d IH | n Γ φ t d IH | n Γ φ t d IH | n Γ φ ψ d1 IH1 d2 IH2
                   | n Γ φ ψ p]; cbn in *.
    - exact (heval_ctx_inlist _ _ i).
    - exact (himp_adjoint_r IH).
    - exact (transitivity (meet_le_case _ _ _ IH1 IH2) (himp_eval _ _)).
    - exact (transitivity IH (bot_le _)).
    - exact (meet_le_case _ _ _ IH1 IH2).
    - exact (transitivity IH (meet_le_l _ _)).
    - exact (transitivity IH (meet_le_r _ _)).
    - exact (transitivity IH (join_le_l _ _)).
    - exact (transitivity IH (join_le_r _ _)).
    - exact (heyting_join_elim IH1 IH2 IH3).
    - exact (transport (fun w => w ≤ _) (heval_ctx_shift Γ) IH).
    - exact (transport (fun w => _ ≤ w) (heval_fsubst φ _)^ IH).
    - exact (transport (fun w => _ ≤ w) (heval_fsubst φ _) IH).
    - refine (transitivity (meet_le_case _ _ _ (reflexivity _) IH1) _).
      refine (transport (fun w => w ⊓ _ ≤ _) (heval_ctx_shift Γ) _).
      exact (transport (fun w => _ ≤ w) (heval_fsubst ψ _) IH2).
    - exact (hp p _ _ _).
  Qed.

  Theorem heyting_sound {n : nat} {Γ : list (form (prop_sig A) n)} {φ : form (prop_sig A) n}
    (d : nd intu Γ φ) : heval_ctx Γ ≤ heval φ.
  Proof.
    refine (nd_sound intu _ d).
    intro p. contradiction (transport (fun m => match m with intu => Unit | clas => Empty end)
                              p tt).
  Qed.

End Eval.

(** [P → P] evaluates to top in the booleans, whatever [P] is. *)
Example heval_bool_imp_self (b : Bool)
  : heval (fun _ : Unit => b) (fimp (patom (n := 0) tt) (patom tt)) = true.
Proof.
  destruct b; reflexivity.
Defined. (* data: an Example on booleans *)

(** * 4. Soundness of classical deduction for Boolean algebras *)

Section Boolean.

  Context {H : Type} `{IsBooleanAlgebra H}.

  Local Notation bimp := (@himp _ _ _ _ _ isheytingalgebra_of_boolean).

  (** Peirce's law: [(x → y) → x ≤ x]. *)
  Lemma boolean_peirce_le (x y : H) : bimp (bimp x y) x ≤ x.
  Proof.
    set (w := bimp (bimp x y) x).
    assert (k : w ⊓ compl x ≤ ⊥).
    { refine (transport (fun u => _ ≤ u) (meet_compl x) (meet_le_case _ _ _ _ (meet_le_r _ _))).
      refine (transitivity (meet_le_case _ _ _ (meet_le_l _ _) _) (himp_eval (bimp x y) x)).
      exact (transitivity (meet_le_r _ _) (join_le_l (compl x) y)). }
    assert (p : (w ⊓ x) ⊔ (w ⊓ compl x) = w).
    { exact ((meet_join_distr_l w x (compl x))^ @ ap (meet w) (join_compl x) @ meet_top_r w). }
    refine (transport (fun u => u ≤ x) p (join_le_case _ _ _ (meet_le_r _ _) _)).
    exact (transitivity k (bot_le x)).
  Qed.

  Lemma boolean_peirce (x y z : H) : z ≤ bimp (bimp (bimp x y) x) x.
  Proof.
    apply himp_adjoint_r.
    exact (transitivity (meet_le_r _ _) (boolean_peirce_le x y)).
  Qed.

  Theorem boolean_sound {A : Type} (v : A -> H) {n : nat} {Γ : list (form (prop_sig A) n)}
    {φ : form (prop_sig A) n} (d : nd clas Γ φ)
    : @heval_ctx A H _ _ _ _ isheytingalgebra_of_boolean v n Γ
      ≤ @heval A H _ _ _ _ isheytingalgebra_of_boolean v n φ.
  Proof.
    exact (nd_sound v clas (fun _ => boolean_peirce) d).
  Qed.

End Boolean.
