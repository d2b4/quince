(** The binary naturals as a commutative semiring: addition and
    multiplication agree with [nat]'s across the equivalence
    ([nat_of_binnat_plus], [nat_of_binnat_mult], and the same for
    [binnat_of_nat]), so each law is [nat]'s carried across.

    Re-proved from Coq-HoTT Classes.implementations.binary_naturals
    (section semiring_laws) onto the Quince tower. Differences:
    [nat_of_binnat] preserves the operations, where upstream's [unary],
    the inverse of the equivalence, is shown to; the laws are the fields
    of [IsSemiRing] and of the two commutative monoids, where upstream
    gives [IsSemiCRing].

    Contents:
    1. The operations agree with [nat]'s
    2. The commutative semiring [issemiring_binnat]

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Classes.implementations.binary_naturals
    (semiring_laws); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 749
    upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Numbers Require Import Nat BinNat.
Local Open Scope hierarchy_scope.

(** * 1. The operations agree with [nat]'s *)

Lemma binnat_plus_succ_l (m n : binnat)
  : binnat_succ m + n = binnat_succ (m + n).
Proof.
  revert n. induction m as [| m IH | m IH]; intros [| n | n];
    try reflexivity; cbn; rewrite <- IH; reflexivity.
Qed.

Lemma binnat_of_nat_plus (m n : nat)
  : binnat_of_nat (m + n) = binnat_of_nat m + binnat_of_nat n.
Proof.
  induction m as [| m IH].
  - reflexivity.
  - cbn. rewrite binnat_plus_succ_l. exact (ap binnat_succ IH).
Qed.

Lemma nat_of_binnat_plus (m n : binnat)
  : nat_of_binnat (m + n) = nat_of_binnat m + nat_of_binnat n.
Proof.
  apply (equiv_inj binnat_of_nat).
  rewrite binnat_of_nat_plus, !binnat_of_nat_of_binnat. reflexivity.
Qed.

Lemma binnat_plus_assoc (x y z : binnat) : x + (y + z) = x + y + z.
Proof.
  apply (equiv_inj nat_of_binnat). rewrite !nat_of_binnat_plus.
  exact (nat_add_assoc _ _ _).
Qed.

Lemma binnat_plus_comm (x y : binnat) : x + y = y + x.
Proof.
  apply (equiv_inj nat_of_binnat). rewrite !nat_of_binnat_plus.
  exact (nat_add_comm _ _).
Qed.

Lemma binnat_mult_succ_l (m n : binnat)
  : binnat_succ m * n = n + m * n.
Proof.
  induction m as [| m IH | m IH].
  - exact (binnat_plus_comm bzero n).
  - change (m * n + m * n + n + n = n + (m * n + m * n + n)).
    exact (binnat_plus_comm _ n).
  - change (binnat_succ m * n + binnat_succ m * n + n
      = n + (m * n + m * n + n + n)).
    rewrite IH.
    rewrite (binnat_plus_comm n (m * n + m * n + n + n)).
    rewrite (binnat_plus_comm n (m * n)).
    rewrite <- !binnat_plus_assoc.
    rewrite (binnat_plus_comm n (m * n + (n + n))).
    rewrite <- !binnat_plus_assoc.
    reflexivity.
Qed.

Lemma binnat_of_nat_mult (m n : nat)
  : binnat_of_nat (m * n) = binnat_of_nat m * binnat_of_nat n.
Proof.
  induction m as [| m IH].
  - reflexivity.
  - cbn. rewrite binnat_mult_succ_l, <- IH. exact (binnat_of_nat_plus n (m * n)).
Qed.

Lemma nat_of_binnat_mult (m n : binnat)
  : nat_of_binnat (m * n) = nat_of_binnat m * nat_of_binnat n.
Proof.
  apply (equiv_inj binnat_of_nat).
  rewrite binnat_of_nat_mult, !binnat_of_nat_of_binnat. reflexivity.
Qed.

Example nat_of_binnat_mult_example
  : nat_of_binnat (binnat_of_nat 6 * binnat_of_nat 7) = 42 := idpath.

(** * 2. The commutative semiring *)

(** A law of [nat]'s operations carried to [binnat]. *)
Local Ltac binnat_by_nat :=
  apply (equiv_inj nat_of_binnat);
  rewrite ?nat_of_binnat_mult, ?nat_of_binnat_plus, ?nat_of_binnat_mult.

Global Instance iscommutativemonoid_plus_binnat
  : IsCommutativeMonoid (A := binnat) plus zero.
Proof.
  constructor.
  - constructor.
    + constructor.
      * exact _.
      * exact binnat_plus_assoc.
    + intro x. reflexivity.
    + intro x. binnat_by_nat. exact (nat_add_zero_r (nat_of_binnat x)).
  - exact binnat_plus_comm.
Qed.

Global Instance iscommutativemonoid_mult_binnat
  : IsCommutativeMonoid (A := binnat) mult one.
Proof.
  constructor.
  - constructor.
    + constructor.
      * exact _.
      * intros x y z. binnat_by_nat. exact (nat_mul_assoc _ _ _).
    + intro x. binnat_by_nat. exact (nat_mul_one_l (nat_of_binnat x)).
    + intro x. binnat_by_nat. exact (nat_mul_one_r (nat_of_binnat x)).
  - intros x y. binnat_by_nat. exact (nat_mul_comm _ _).
Qed.

Global Instance issemiring_binnat : IsSemiRing binnat.
Proof.
  constructor.
  - exact _.
  - exact (commonoid_monoid (IsCommutativeMonoid := iscommutativemonoid_mult_binnat)).
  - intros x y z. binnat_by_nat. exact (nat_dist_l _ _ _).
  - intros x y z. binnat_by_nat. exact (nat_dist_r _ _ _).
  - intro x. reflexivity.
  - intro x. binnat_by_nat. exact (nat_mul_zero_r (nat_of_binnat x)).
Qed.
