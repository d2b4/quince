(** The natural numbers on the hierarchy: the kernel's [nat] with its
    addition, multiplication and order registered as operation-class
    instances; a commutative semiring, a total order, a strict order
    and a tight apartness; initial among semirings through [of_nat];
    and the distance between two numbers.

    Re-proved from Coq-HoTT Classes.implementations.peano_naturals
    (the semiring and order instances, the distance) and
    Classes.theory.naturals (initiality) onto the Quince tower; the
    proofs are the kernel's Spaces.Nat.Core lemmas. Differences:
    initiality is stated for [of_nat] of Hierarchy/OrderedRing, as
    preservation of 0, 1, + and * and uniqueness among such maps,
    rather than through upstream's NaturalsToSemiRing class; the
    distance is the sum of the two truncated differences, with the
    specification upstream's NatDistance gives as its type. Bounded
    search is Combinatorics/BoundedSearch.

    Contents:
    1. Instances of the operation classes
    2. The commutative semiring [issemiring_nat]
    3. The orders [istotalorder_nat], [isstrictorder_nat] and the
       apartness [istightapart_nat]
    4. Initiality: [of_nat] is a semiring map and the only one
    5. Distance [nat_distance]

    Layer: Numbers.
    Dependencies: Hierarchy Operations, Notations, Orders, Apartness,
    Monoid, Ring, OrderedRing, HoTT Basics, Types, Truncations,
    Spaces.Nat.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness
  Monoid Ring OrderedRing.
Local Open Scope hierarchy_scope.

(** * 1. Instances of the operation classes *)

Global Instance plus_nat : Plus nat := nat_add.
Global Instance mult_nat : Mult nat := nat_mul.
Global Instance zero_nat : Zero nat := O.
Global Instance one_nat : One nat := S O.
Global Instance le_nat : Le nat := leq.
Global Instance lt_nat : Lt nat := Spaces.Nat.Core.lt.
Global Instance apart_nat : Apart nat := apart_decidable.

Example nat_two_plus_two : (2 : nat) + 2 = 4 := idpath.
Example nat_two_times_two : (2 : nat) * 2 = 4 := idpath.

(** * 2. The commutative semiring *)

Global Instance iscommutativemonoid_plus_nat : IsCommutativeMonoid (A := nat) plus zero.
Proof.
  constructor.
  - constructor.
    + constructor.
      * exact _.
      * exact nat_add_assoc.
    + exact nat_add_zero_l.
    + exact nat_add_zero_r.
  - exact nat_add_comm.
Qed.

Global Instance iscommutativemonoid_mult_nat : IsCommutativeMonoid (A := nat) mult one.
Proof.
  constructor.
  - constructor.
    + constructor.
      * exact _.
      * exact nat_mul_assoc.
    + exact nat_mul_one_l.
    + exact nat_mul_one_r.
  - exact nat_mul_comm.
Qed.

Global Instance issemiring_nat : IsSemiRing nat.
Proof.
  constructor.
  - exact _.
  - exact (commonoid_monoid (IsCommutativeMonoid := iscommutativemonoid_mult_nat)).
  - exact nat_dist_l.
  - exact nat_dist_r.
  - exact nat_mul_zero_l.
  - exact nat_mul_zero_r.
Qed.

(** * 3. The orders and the apartness *)

Global Instance istotalorder_nat : IsTotalOrder nat.
Proof.
  constructor.
  - constructor.
    + constructor.
      * exact _.
      * exact leq_refl.
      * exact (@leq_trans).
    + exact (@leq_antisym).
  - intros n m. apply tr.
    destruct (leq_dichotomy n m) as [p | q].
    + exact (inl p).
    + exact (inr (leq_lt q)).
Qed.

Global Instance isstrictorder_nat : IsStrictOrder nat.
Proof.
  constructor.
  - exact _.
  - exact lt_irrefl.
  - exact (@lt_trans).
Qed.

Definition istightapart_nat `{Funext} : IsTightApart nat := istightapart_decidable.

(** The strict order is the one the partial order determines. *)
Lemma nat_lt_iff_le_not_le (n m : nat) : (n < m) <-> ((n ≤ m) * (~ (m ≤ n)))%type.
Proof.
  split.
  - intro p. split.
    + exact (leq_lt p).
    + intro q. exact (lt_irrefl m (lt_leq_lt_trans q p)).
  - intros [p q].
    destruct (equiv_leq_lt_or_eq p) as [r | e].
    + exact r.
    + destruct e. elim (q (leq_refl n)).
Qed.

(** * 4. Initiality *)

Section Initiality.

  Context {A : Type} `{IsSemiRing A}.

  Definition of_nat_zero : of_nat (A := A) O = 0 := idpath.
  Definition of_nat_one : of_nat (A := A) (S O) = 1 := monoid_unit_r 1.

  Lemma of_nat_add (n m : nat) : of_nat (A := A) (n + m) = of_nat n + of_nat m.
  Proof.
    induction n as [| n IH].
    - exact (monoid_unit_l _)^.
    - cbn. refine (ap (plus one) IH @ _). exact (sg_assoc (op := plus) one _ _).
  Qed.

  Lemma of_nat_mul (n m : nat) : of_nat (A := A) (n * m) = of_nat n * of_nat m.
  Proof.
    induction n as [| n IH].
    - exact (semiring_absorb_l _)^.
    - cbn. refine (of_nat_add m (n * m) @ _). refine (ap (plus _) IH @ _).
      refine (_ @ (semiring_distr_r one (of_nat n) (of_nat m))^).
      exact (ap (fun w => w + _) (monoid_unit_l _)^).
  Qed.

  (** Any map preserving zero and successor is [of_nat]; hence any map
      preserving 0, 1 and + is. *)
  Lemma of_nat_unique (f : nat -> A) (f0 : f O = 0) (fS : forall n, f (S n) = 1 + f n)
    : forall n, f n = of_nat n.
  Proof.
    intro n. induction n as [| n IH].
    - exact f0.
    - exact (fS n @ ap (plus one) IH).
  Qed.

  Lemma of_nat_unique_hom (f : nat -> A) (f0 : f O = 0) (f1 : f (S O) = 1)
      (fadd : forall n m, f (n + m) = f n + f m)
    : forall n, f n = of_nat n.
  Proof.
    apply of_nat_unique.
    - exact f0.
    - intro n. exact (fadd (S O) n @ ap (fun w => w + f n) f1).
  Qed.

End Initiality.

Example of_nat_nat (n : nat) : of_nat n = n.
Proof. induction n as [| n IH]. { reflexivity. } { exact (ap S IH). } Qed.

(** * 5. Distance *)

Definition nat_distance (n m : nat) : nat := nat_sub n m + nat_sub m n.

Example nat_distance_3_5 : nat_distance 3 5 = 2 := idpath.
Example nat_distance_5_3 : nat_distance 5 3 = 2 := idpath.

Lemma nat_distance_refl (n : nat) : nat_distance n n = 0.
Proof.
  unfold nat_distance. refine (ap (fun w => w + w) (nat_sub_cancel n)).
Qed.

Lemma nat_distance_comm (n m : nat) : nat_distance n m = nat_distance m n.
Proof.
  exact (nat_add_comm _ _).
Qed.

(** The distance is the difference in the direction the order gives. *)
Lemma nat_distance_le {n m : nat} (p : n ≤ m) : n + nat_distance n m = m.
Proof.
  unfold nat_distance.
  refine (ap (fun w => n + (w + nat_sub m n)) (equiv_nat_sub_leq p) @ _).
  exact (nat_add_sub_r_cancel p).
Qed.

Lemma nat_distance_spec (n m : nat)
  : (n + nat_distance n m = m) + (m + nat_distance n m = n).
Proof.
  destruct (leq_dichotomy n m) as [p | q].
  - exact (inl (nat_distance_le p)).
  - right. refine (ap (plus m) (nat_distance_comm n m) @ _).
    exact (nat_distance_le (leq_lt q)).
Qed.
