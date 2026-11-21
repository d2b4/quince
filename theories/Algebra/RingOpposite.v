(** The opposite ring. Reversing the order of multiplication,
    [mult_op x y = y * x], keeps a semiring a semiring, a ring a ring
    and a commutative ring a commutative ring, with the same addition;
    in a commutative ring the opposite multiplication is the
    multiplication itself. Taking the opposite twice gives the
    multiplication back, by [idpath].

    Re-proved from Coq-HoTT Algebra.Rings.Ring ([rng_op], for rings;
    the module names no author) onto the Quince tower: an instance of
    [Mult] on the same carrier rather than a bundled ring. Upstream has
    no lemma [rng_op_op]: that the opposite of the opposite is the ring
    itself by [idpath] is upstream's test [test1] in
    test/Algebra/Rings/Ring.v, which [mult_op_op] states as a lemma.

    Contents:
    1. The opposite multiplication
    2. The opposite semiring and ring
    3. Commutative rings

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Rings.Ring (`rng_op`; the
    involution is upstream's test `test1` in `test/Algebra/Rings/Ring.v`,
    there is no `rng_op_op`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    913 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.

Local Open Scope hierarchy_scope.

(** * 1. The opposite multiplication *)

Definition mult_op {A : Type} `{Mult A} : Mult A := fun x y => y * x.

Definition mult_op_op {A : Type} `{Mult A} : @mult_op A mult_op = mult := idpath.

Example mult_op_example : @mult_op nat (fun x _ => x) 2%nat 3%nat = 3%nat := idpath.

(** * 2. The opposite semiring and ring *)

Definition ismonoid_mult_op {A : Type} `{Mult A, One A} `{!IsMonoid (A := A) mult one}
  : IsMonoid (A := A) mult_op one.
Proof.
  snapply Build_IsMonoid.
  - snapply Build_IsSemiGroup.
    + exact _.
    + intros x y z. exact (sg_assoc (op := mult) z y x)^.
  - exact (monoid_unit_r (op := mult)).
  - exact (monoid_unit_l (op := mult)).
Qed.

Definition issemiring_op {A : Type} `{IsSemiRing A} : @IsSemiRing A plus mult_op zero one.
Proof.
  snapply Build_IsSemiRing.
  - exact _.
  - exact ismonoid_mult_op.
  - intros x y z. exact (semiring_distr_r y z x).
  - intros x y z. exact (semiring_distr_l z x y).
  - exact semiring_absorb_r.
  - exact semiring_absorb_l.
Qed.

Definition isring_op {A : Type} `{IsRing A} : @IsRing A plus mult_op zero one neg.
Proof.
  snapply Build_IsRing.
  - exact _.
  - exact ismonoid_mult_op.
  - intros x y z. exact (ring_distr_r y z x).
  - intros x y z. exact (ring_distr_l z x y).
Qed.

(** * 3. Commutative rings *)

Definition iscommutativering_op {A : Type} `{IsCommutativeRing A}
  : @IsCommutativeRing A plus mult_op zero one neg.
Proof.
  snapply Build_IsCommutativeRing.
  - exact isring_op.
  - intros x y. exact (cring_mult_comm y x).
Qed.

Lemma mult_op_comm `{Funext} {A : Type} `{IsCommutativeRing A} : @mult_op A mult = mult.
Proof.
  apply path_forall; intro x; apply path_forall; intro y. exact (cring_mult_comm y x).
Qed.
