(** The quotient of a lattice preorder with an implication is a Heyting
    algebra; with distributivity and complements, a Boolean algebra. An
    implication is given by its universal property, [z ∧ x ≤ y] giving
    [z ≤ x → y] and [(x → y) ∧ x ≤ y]; it is antitone in its first
    argument and monotone in its second, so it descends to the quotient
    of [OrderTheory/PreorderLattice], where it is an exponential for
    the lattice order. Distributivity of meets over joins, one
    inequality, and a complement [¬x] with [⊤ ≤ x ∨ ¬x] and
    [x ∧ ¬x ≤ ⊥] make the quotient Boolean.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Definition 66 (p. 23): property 2 is
    the implication's universal property.

    Contents:
    1. The implication on the quotient
    2. The Heyting algebra
    3. The Boolean algebra

    Layer: OrderTheory.
    Dependencies: OrderTheory PreorderLattice; Hierarchy Operations,
    Notations, Lattice, LatticeOrder, BoundedLattice, Complement,
    DistributiveLattice, BooleanAlgebra, Exponential, Heyting; HoTT
    Basics, Types, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Lattice LatticeOrder BoundedLattice
  Complement DistributiveLattice BooleanAlgebra Exponential Heyting.
From Quince.OrderTheory Require Import PreorderLattice.
Local Open Scope hierarchy_scope.

(** * 1. The implication on the quotient *)

Section Implication.

  Context {X : Type} (P : LatticePreorder X) (imp : X -> X -> X)
    (imp_intro : forall x y z, lp_le P (lp_meet P z x) y -> lp_le P z (imp x y))
    (imp_elim : forall x y, lp_le P (lp_meet P (imp x y) x) y).

  Lemma lp_imp_mono {x x' y y' : X} (h : lp_le P x' x) (k : lp_le P y y')
    : lp_le P (imp x y) (imp x' y').
  Proof.
    apply imp_intro.
    refine (lp_trans P (lp_meet_mono P (lp_refl P _) h) (lp_trans P (imp_elim x y) k)).
  Qed.

  Definition lp_imp_quot : lp_quot P -> lp_quot P -> lp_quot P.
  Proof.
    srefine (Quotient_rec2 (lp_equiv P) (lp_quot P) (fun x y => lp_qclass (imp x y)) _ _).
    - intros x x' y [h k]. exact (lp_qclass_path (lp_imp_mono k (lp_refl P y))
                                                (lp_imp_mono h (lp_refl P y))).
    - intros x y y' [h k]. exact (lp_qclass_path (lp_imp_mono (lp_refl P x) h)
                                                (lp_imp_mono (lp_refl P x) k)).
  Defined. (* computes: the implication reduces on classes *)

  Example lp_imp_quot_class (x y : X)
    : lp_imp_quot (lp_qclass x) (lp_qclass y) = lp_qclass (imp x y)
    := idpath.

  Context `{Funext}.

  Lemma lp_imp_quot_elim (x y z : lp_quot P) : z ≤ lp_imp_quot x y -> z ⊓ x ≤ y.
  Proof.
    lp_quot_ind x. lp_quot_ind y. lp_quot_ind z. intro h.
    refine (transport (fun w => w ⊓ lp_qclass x ≤ lp_qclass y) h _).
    apply lp_qclass_le.
    exact (lp_trans P (lp_meet_mono P (lp_meet_r P _ _) (lp_refl P x)) (imp_elim x y)).
  Qed.

  Lemma lp_imp_quot_intro (x y z : lp_quot P) : z ⊓ x ≤ y -> z ≤ lp_imp_quot x y.
  Proof.
    lp_quot_ind x. lp_quot_ind y. lp_quot_ind z. intro h.
    refine (transitivity (lp_qclass_le P (imp_intro x _ z (lp_refl P _))) _).
    refine (transport (fun w => lp_imp_quot (lp_qclass x) w ≤ lp_qclass (imp x y)) h _).
    exact (lp_qclass_le P (lp_imp_mono (lp_refl P x) (lp_meet_r P _ _))).
  Qed.

  (** * 2. The Heyting algebra *)

  Definition lp_exponential : Exponential (lp_quot P)
    := Build_Exponential lp_imp_quot
         (fun x y z => (lp_imp_quot_elim x y z, lp_imp_quot_intro x y z)).

  Definition isheytingalgebra_lp_quot : IsHeytingAlgebra (lp_quot P)
    := Build_IsHeytingAlgebra _ _ _ _ _ _ lp_exponential.

  Example himp_lp_quot (x y : X)
    : @himp _ _ _ _ _ isheytingalgebra_lp_quot (lp_qclass x) (lp_qclass y) = lp_qclass (imp x y)
    := idpath.

End Implication.

(** * 3. The Boolean algebra *)

Section Boolean.

  Context {X : Type} (P : LatticePreorder X)
    (distr : forall x y z,
        lp_le P (lp_meet P x (lp_join P y z)) (lp_join P (lp_meet P x y) (lp_meet P x z)))
    (compl : X -> X)
    (compl_top : forall x, lp_le P (lp_top P) (lp_join P x (compl x)))
    (compl_bot : forall x, lp_le P (lp_meet P x (compl x)) (lp_bot P)).

  Definition isdistributivelattice_lp_quot : IsDistributiveLattice (lp_quot P).
  Proof.
    snapply Build_IsDistributiveLattice.
    - exact _.
    - intros x y z. lp_quot_ind x. lp_quot_ind y. lp_quot_ind z.
      apply lp_qclass_path.
      + apply distr.
      + exact (lp_join_elim P (lp_meet_mono P (lp_refl P x) (lp_join_l P y z))
                              (lp_meet_mono P (lp_refl P x) (lp_join_r P y z))).
  Defined. (* data: an instance whose law later proofs project *)

  Definition isbooleanalgebra_lp_quot : IsBooleanAlgebra (lp_quot P).
  Proof.
    snapply Build_IsBooleanAlgebra.
    - exact _.
    - exact isdistributivelattice_lp_quot.
    - intro x. lp_quot_ind x.
      + exact (@ishprop_complement _ _ _ _ _ _ isdistributivelattice_lp_quot _).
      + exists (lp_qclass (compl x)). split.
        * exact (lp_qclass_path (lp_top_intro P _) (compl_top x)).
        * exact (lp_qclass_path (compl_bot x) (lp_bot_elim P _)).
  Defined. (* data: the complement of a class is the class of the complement *)

End Boolean.
