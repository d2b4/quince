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

  Context {X : Type} {R : X -> X -> Type} {mt jn : X -> X -> X} {tp bt : X}
    `{!IsLatticePreorder R mt jn tp bt} (imp : X -> X -> X)
    (imp_intro : forall x y z, R (mt z x) y -> R z (imp x y))
    (imp_elim : forall x y, R (mt (imp x y) x) y).

  Local Notation Q := (lp_quot R mt jn tp bt).
  Local Notation cls := (@lp_qclass X R mt jn tp bt).


  Lemma lp_imp_mono {x x' y y' : X} (h : R x' x) (k : R y y')
    : R (imp x y) (imp x' y').
  Proof.
    apply imp_intro.
    refine (lp_trans (lp_meet_mono (lp_refl _) h) (lp_trans (imp_elim x y) k)).
  Qed.

  Definition lp_imp_quot : Q -> Q -> Q.
  Proof.
    srefine (Quotient_rec2 (lp_equiv R) (Q) (fun x y => cls (imp x y)) _ _).
    - intros x x' y [h k]. exact (lp_qclass_path (lp_imp_mono k (lp_refl y))
                                                (lp_imp_mono h (lp_refl y))).
    - intros x y y' [h k]. exact (lp_qclass_path (lp_imp_mono (lp_refl x) h)
                                                (lp_imp_mono (lp_refl x) k)).
  Defined. (* computes: the implication reduces on classes *)

  Example lp_imp_quot_class (x y : X)
    : lp_imp_quot (cls x) (cls y) = cls (imp x y)
    := idpath.

  Context `{Funext}.

  Lemma lp_imp_quot_elim (x y z : Q) : z ≤ lp_imp_quot x y -> z ⊓ x ≤ y.
  Proof.
    lp_quot_ind x. lp_quot_ind y. lp_quot_ind z. intro h.
    refine (transport (fun w => w ⊓ cls x ≤ cls y) h _).
    apply lp_qclass_le.
    exact (lp_trans (lp_meet_mono (lp_meet_r _ _) (lp_refl x)) (imp_elim x y)).
  Qed.

  Lemma lp_imp_quot_intro (x y z : Q) : z ⊓ x ≤ y -> z ≤ lp_imp_quot x y.
  Proof.
    lp_quot_ind x. lp_quot_ind y. lp_quot_ind z. intro h.
    refine (transitivity (lp_qclass_le (imp_intro x _ z (lp_refl _))) _).
    refine (transport (fun w => lp_imp_quot (cls x) w ≤ cls (imp x y)) h _).
    exact (lp_qclass_le (lp_imp_mono (lp_refl x) (lp_meet_r _ _))).
  Qed.

  (** * 2. The Heyting algebra *)

  Definition lp_exponential : Exponential (Q)
    := Build_Exponential lp_imp_quot
         (fun x y z => (lp_imp_quot_elim x y z, lp_imp_quot_intro x y z)).

  Definition isheytingalgebra_lp_quot : IsHeytingAlgebra (Q)
    := Build_IsHeytingAlgebra _ _ _ _ _ _ lp_exponential.

  Example himp_lp_quot (x y : X)
    : @himp _ _ _ _ _ isheytingalgebra_lp_quot (cls x) (cls y) = cls (imp x y)
    := idpath.

End Implication.

(** * 3. The Boolean algebra *)

Section Boolean.

  Context {X : Type} {R : X -> X -> Type} {mt jn : X -> X -> X} {tp bt : X}
    `{!IsLatticePreorder R mt jn tp bt}
    (distr : forall x y z,
        R (mt x (jn y z)) (jn (mt x y) (mt x z)))
    (compl : X -> X)
    (compl_top : forall x, R tp (jn x (compl x)))
    (compl_bot : forall x, R (mt x (compl x)) bt).

  Local Notation Q := (lp_quot R mt jn tp bt).
  Local Notation cls := (@lp_qclass X R mt jn tp bt).


  Definition isdistributivelattice_lp_quot : IsDistributiveLattice (Q).
  Proof.
    snapply Build_IsDistributiveLattice.
    - exact _.
    - intros x y z. lp_quot_ind x. lp_quot_ind y. lp_quot_ind z.
      apply lp_qclass_path.
      + apply distr.
      + exact (lp_join_elim (lp_meet_mono (lp_refl x) (lp_join_l y z))
                              (lp_meet_mono (lp_refl x) (lp_join_r y z))).
  Defined. (* data: an instance whose law later proofs project *)

  Definition isbooleanalgebra_lp_quot : IsBooleanAlgebra (Q).
  Proof.
    snapply Build_IsBooleanAlgebra.
    - exact _.
    - exact isdistributivelattice_lp_quot.
    - intro x. lp_quot_ind x.
      + exact (@ishprop_complement _ _ _ _ _ _ isdistributivelattice_lp_quot _).
      + exists (cls (compl x)). split.
        * exact (lp_qclass_path (lp_top_intro _) (compl_top x)).
        * exact (lp_qclass_path (compl_bot x) (lp_bot_elim _)).
  Defined. (* data: the complement of a class is the class of the complement *)

End Boolean.
