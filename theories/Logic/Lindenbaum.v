(** Lindenbaum-Tarski algebras, and the completeness of propositional
    natural deduction for Heyting and Boolean algebras. Mere
    derivability [φ ⊢ ψ] is a preorder on the formulas of a scope, with
    [∧], [∨], [⊥ → ⊥] and [⊥] as meets, joins, top and bottom and [→] as
    implication; in the classical mode it is distributive and [¬φ] is a
    complement. Its quotient, the Lindenbaum algebra, is therefore a
    Heyting algebra in either mode and a Boolean algebra in the
    classical one, by [OrderTheory/PreorderLattice] and
    [OrderTheory/PreorderHeyting].

    Evaluating a quantifier-free formula there, each atom sent to its
    class, gives the formula's class. So a quantifier-free formula
    valid in every Heyting algebra has the class of [⊤], and under
    Univalence, which makes the quotient effective, it is derivable;
    the same holds for classical deduction and Boolean algebras.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Fact 72, Theorem 74 (p. 25), Fact 76
    and Theorem 79 (pp. 25-26). The paper keeps the Lindenbaum algebra a
    preorder and completes it (Fact 68) for the first-order case; for
    propositional completeness the algebra itself is the universal one,
    and here it is quotiented onto Quince's lattice classes.

    Contents:
    1. Derived rules
    2. The derivability preorder
    3. The Lindenbaum algebras
    4. Completeness

    Layer: Logic.
    Dependencies: Logic Syntax, Fragments, NaturalDeduction,
    HeytingSemantics; OrderTheory PreorderLattice, PreorderHeyting;
    Hierarchy Operations, Notations, FinSets, List, Lattice,
    LatticeOrder, BoundedLattice, Complement, DistributiveLattice,
    BooleanAlgebra, Exponential, Heyting; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets List Lattice LatticeOrder
  BoundedLattice Complement DistributiveLattice BooleanAlgebra Exponential Heyting.
From Quince.OrderTheory Require Import PreorderLattice PreorderHeyting.
From Quince.Logic Require Import Syntax Fragments NaturalDeduction HeytingSemantics.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Derived rules *)

Section Derived.

  Context {Sg : FolSig} (m : ndmode) {n : nat}.

  Definition ctx_incl_nil (Γ : list (form Sg n)) : ctx_incl nil Γ := fun _ e => Empty_rec e.

  (** A derivation from one hypothesis, used under [k] more. *)
  Definition nd_under1 {φ ψ : form Sg n} (k : list (form Sg n)) (d : nd m (φ :: nil) ψ)
    (i : InList φ k) : nd m k ψ
    := nd_weaken m d k (fun χ j => match j with
                                   | inl p => transport (fun u => InList u k) p i
                                   | inr e => Empty_rec e
                                   end).

  Definition nd_top (Γ : list (form Sg n)) : nd m Γ (fimp fbot fbot)
    := nd_impI (nd_ax (inlist_here _ _)).

  Definition nd_nnlem (Γ : list (form Sg n)) (φ : form Sg n)
    : nd m Γ (fneg (fneg (forr φ (fneg φ)))).
  Proof.
    apply nd_impI. refine (nd_impE (nd_ax (inlist_here _ _)) _).
    apply nd_orI2, nd_impI. refine (nd_impE (nd_ax (inlist_there _ (inlist_here _ _))) _).
    apply nd_orI1, nd_ax. exact (inlist_here _ _).
  Defined. (* data: a derivation *)

End Derived.

Definition nd_lem {Sg : FolSig} {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
  : nd clas Γ (forr φ (fneg φ))
  := nd_dne (nd_nnlem clas Γ φ).

(** * 2. The derivability preorder *)

Section Preorder.

  Context {Sg : FolSig} (m : ndmode) (n : nat).

  Local Notation F := (form Sg n).

  Definition nd_le (φ ψ : F) : Type := merely (nd m (φ :: nil) ψ).

  Local Notation here := (inlist_here _ _).
  Local Notation there := (inlist_there _ (inlist_here _ _)).

  Definition nd_preorder : LatticePreorder F.
  Proof.
    snapply (Build_LatticePreorder F nd_le _ _ _ fand forr (fimp fbot fbot) fbot).
    - exact _.
    - intro φ. exact (tr (nd_ax here)).
    - intros φ ψ χ d e. strip_truncations. apply tr.
      exact (nd_cut m d (nd_under1 m _ e here)).
    - intros φ ψ. exact (tr (nd_andE1 (nd_ax here))).
    - intros φ ψ. exact (tr (nd_andE2 (nd_ax here))).
    - intros φ ψ χ d e. strip_truncations. exact (tr (nd_andI d e)).
    - intros φ ψ. exact (tr (nd_orI1 (nd_ax here))).
    - intros φ ψ. exact (tr (nd_orI2 (nd_ax here))).
    - intros φ ψ χ d e. strip_truncations. apply tr.
      exact (nd_orE (nd_ax here) (nd_under1 m _ d here) (nd_under1 m _ e here)).
    - intro φ. exact (tr (nd_top m _)).
    - intro φ. exact (tr (nd_botE (nd_ax here))).
  Defined. (* data: the preorder and its operations *)

  Lemma nd_imp_intro (φ ψ χ : F) : nd_le (fand χ φ) ψ -> nd_le χ (fimp φ ψ).
  Proof.
    intro d. strip_truncations. apply tr, nd_impI.
    refine (nd_cut m (nd_andI (nd_ax there) (nd_ax here)) (nd_under1 m _ d here)).
  Qed.

  Lemma nd_imp_elim (φ ψ : F) : nd_le (fand (fimp φ ψ) φ) ψ.
  Proof.
    exact (tr (nd_impE (nd_andE1 (nd_ax here)) (nd_andE2 (nd_ax here)))).
  Qed.

  Lemma nd_distr (φ ψ χ : F) : nd_le (fand φ (forr ψ χ)) (forr (fand φ ψ) (fand φ χ)).
  Proof.
    apply tr. refine (nd_orE (nd_andE2 (nd_ax here)) _ _).
    - exact (nd_orI1 (nd_andI (nd_andE1 (nd_ax there)) (nd_ax here))).
    - exact (nd_orI2 (nd_andI (nd_andE1 (nd_ax there)) (nd_ax here))).
  Qed.

  Lemma nd_compl_bot (φ : F) : nd_le (fand φ (fneg φ)) fbot.
  Proof.
    exact (tr (nd_impE (nd_andE2 (nd_ax here)) (nd_andE1 (nd_ax here)))).
  Qed.

End Preorder.

Lemma nd_compl_top {Sg : FolSig} (n : nat) (φ : form Sg n)
  : nd_le clas n (fimp fbot fbot) (forr φ (fneg φ)).
Proof.
  exact (tr (nd_lem _ φ)).
Qed.

(** * 3. The Lindenbaum algebras *)

Definition lindenbaum {Sg : FolSig} (m : ndmode) (n : nat) : Type
  := lp_quot (nd_preorder (Sg := Sg) m n).

Definition lclass {Sg : FolSig} {m : ndmode} {n : nat} (φ : form Sg n) : lindenbaum m n
  := lp_qclass (P := nd_preorder m n) φ.

Global Instance meet_lindenbaum {Sg : FolSig} m n : Meet (lindenbaum (Sg := Sg) m n) := _.
Global Instance join_lindenbaum {Sg : FolSig} m n : Join (lindenbaum (Sg := Sg) m n) := _.
Global Instance top_lindenbaum {Sg : FolSig} m n : Top (lindenbaum (Sg := Sg) m n) := _.
Global Instance bot_lindenbaum {Sg : FolSig} m n : Bot (lindenbaum (Sg := Sg) m n) := _.

Global Instance isheytingalgebra_lindenbaum `{Funext} {Sg : FolSig} (m : ndmode) (n : nat)
  : IsHeytingAlgebra (lindenbaum (Sg := Sg) m n)
  := isheytingalgebra_lp_quot (nd_preorder m n) fimp (nd_imp_intro m n) (nd_imp_elim m n).

Global Instance isbooleanalgebra_lindenbaum {Sg : FolSig} (n : nat)
  : IsBooleanAlgebra (lindenbaum (Sg := Sg) clas n)
  := isbooleanalgebra_lp_quot (nd_preorder clas n) (nd_distr clas n) fneg
       (nd_compl_top n) (nd_compl_bot clas n).

Section Classes.

  Context {Sg : FolSig} {m : ndmode} {n : nat}.

  Example lclass_meet (φ ψ : form Sg n) : lclass (m := m) (fand φ ψ) = lclass φ ⊓ lclass ψ
    := idpath.

  Example lclass_himp `{Funext} (φ ψ : form Sg n)
    : lclass (m := m) (fimp φ ψ) = himp (lclass φ) (lclass ψ)
    := idpath.

  Lemma lclass_le_of_nd {φ ψ : form Sg n} (d : nd m (φ :: nil) ψ)
    : lclass (m := m) φ ≤ lclass ψ.
  Proof.
    exact (lp_qclass_le (nd_preorder m n) (x := φ) (y := ψ) (tr d)).
  Qed.

  Lemma lclass_le `{Univalence} (φ ψ : form Sg n)
    : lclass (m := m) φ ≤ lclass ψ <-> merely (nd m (φ :: nil) ψ).
  Proof.
    split.
    - exact (lp_le_of_qclass_le (nd_preorder m n)).
    - exact (lp_qclass_le (nd_preorder m n)).
  Qed.

End Classes.

(** * 4. Completeness *)

Section Completeness.

  Context `{Funext} {A : Type}.

  (** A quantifier-free formula evaluates to its own class. *)
  Lemma heval_lindenbaum (m : ndmode) {n : nat} (φ : form (prop_sig A) n) (hq : qfree φ)
    : heval (fun P => lclass (m := m) (n := n) (patom P)) φ = lclass φ.
  Proof.
    induction φ as [n | n P ts | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ
                   | n φ IH | n φ IH]; cbn in hq |- *.
    - reflexivity.
    - exact (ap (fun ts => lclass (fatom P ts)) (path_forall _ _ (fun i => Empty_rec i))).
    - exact (ap011 himp (IHφ (fst hq)) (IHψ (snd hq))).
    - exact (ap011 meet (IHφ (fst hq)) (IHψ (snd hq))).
    - exact (ap011 join (IHφ (fst hq)) (IHψ (snd hq))).
    - contradiction hq.
    - contradiction hq.
  Qed.

  (** Validity in the Lindenbaum algebra makes the class that of [⊤]. *)
  Theorem lindenbaum_complete_class (m : ndmode) {n : nat} (φ : form (prop_sig A) n)
    (hq : qfree φ) (hv : ⊤ ≤ heval (fun P => lclass (m := m) (n := n) (patom P)) φ)
    : lclass (m := m) (fimp fbot fbot) ≤ lclass φ.
  Proof.
    exact (transport (fun u => ⊤ ≤ u) (heval_lindenbaum m φ hq) hv).
  Qed.

  Lemma nd_of_top_le `{Univalence} (m : ndmode) {n : nat} (φ : form (prop_sig A) n)
    (h : lclass (m := m) (fimp fbot fbot) ≤ lclass φ) : merely (nd m nil φ).
  Proof.
    pose proof (fst (lclass_le _ _) h) as d. strip_truncations.
    exact (tr (nd_cut m (nd_top m nil) d)).
  Qed.

  Theorem heyting_complete `{Univalence} (φ : form (prop_sig A) 0) (hq : qfree φ)
    (hv : forall (H : Type) `(IsHeytingAlgebra H) (v : A -> H), ⊤ ≤ heval v φ)
    : merely (nd intu nil φ).
  Proof.
    apply nd_of_top_le, (lindenbaum_complete_class intu φ hq).
    exact (hv _ _ _ _ _ _ _).
  Qed.

  Theorem boolean_complete `{Univalence} (φ : form (prop_sig A) 0) (hq : qfree φ)
    (hv : forall (H : Type) `(IsBooleanAlgebra H) (v : A -> H),
            ⊤ ≤ @heval A H _ _ _ _ isheytingalgebra_of_boolean v 0 φ)
    : merely (nd clas nil φ).
  Proof.
    apply nd_of_top_le, (lindenbaum_complete_class clas φ hq).
    refine (transport (fun I => ⊤ ≤ @heval A _ _ _ _ _ I _ 0 φ) _ (hv _ _ _ _ _ _ _)).
    apply path_ishprop.
  Qed.

End Completeness.
