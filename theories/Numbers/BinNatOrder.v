(** The order on the binary naturals: [m ≤ n] and [m < n] are the
    orders of their images in [nat], so that [binnat] is a total order
    and a strict order with decidable trichotomy, both compatible with
    addition, with a tight apartness; addition cancels, and so does
    multiplication by a nonzero number. Truncated subtraction is
    Numbers/BinNatSub.

    Re-proved from Coq-HoTT Classes.implementations.binary_naturals
    (sections naturals, for the orders, other_laws and trichotomy) onto the Quince tower. Differences: the orders are
    [IsTotalOrder] and [IsStrictOrder] of Hierarchy/Orders with the
    compatibility laws stated as lemmas, where upstream gives a
    [FullPseudoSemiRingOrder]; the apartness is the decidable one, as
    for [nat] in Numbers/Nat, rather than [nat]'s carried across; the
    cancellation of multiplication goes through trichotomy, since the
    kernel's [nat] has no such lemma.

    Contents:
    1. The orders [istotalorder_binnat], [isstrictorder_binnat] and the
       apartness [istightapart_binnat]
    2. Trichotomy, and the order through addition
    3. Cancellation

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Classes.implementations.binary_naturals
    (the orders of naturals, other_laws, trichotomy); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 749 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness
  Monoid Ring.
From Quince.Numbers Require Import Nat BinNat BinNatSemiRing.
Local Open Scope hierarchy_scope.

(** * 1. The orders and the apartness *)

Global Instance le_binnat : Le binnat
  := fun m n => nat_of_binnat m ≤ nat_of_binnat n.
Global Instance lt_binnat : Lt binnat
  := fun m n => nat_of_binnat m < nat_of_binnat n.
Global Instance apart_binnat : Apart binnat := apart_decidable.

Global Instance istotalorder_binnat : IsTotalOrder binnat.
Proof.
  constructor.
  - constructor.
    + constructor.
      * intros x y. exact (ishprop_leq _ _).
      * intro x. exact (leq_refl _).
      * intros x y z p q. exact (leq_trans p q).
    + intros x y p q. apply (equiv_inj nat_of_binnat). exact (leq_antisym p q).
  - intros x y. apply tr.
    destruct (leq_dichotomy (nat_of_binnat x) (nat_of_binnat y)) as [p | q].
    + exact (inl p).
    + exact (inr (leq_lt q)).
Qed.

Global Instance isstrictorder_binnat : IsStrictOrder binnat.
Proof.
  constructor.
  - intros x y. exact (ishprop_lt _ _).
  - intro x. exact (lt_irrefl _).
  - intros x y z p q. exact (lt_trans p q).
Qed.

Definition istightapart_binnat `{Funext} : IsTightApart binnat
  := istightapart_decidable.

Example binnat_le_example : binnat_of_nat 3 ≤ binnat_of_nat 5.
Proof. exact (leq_succ_r (leq_succ_r (leq_refl 3))). Qed.

(** * 2. Trichotomy, and the order through addition *)

Definition binnat_trichotomy (x y : binnat) : ((x < y) + (x = y)) + (y < x).
Proof.
  destruct (nat_trichotomy (nat_of_binnat x) (nat_of_binnat y)) as [[l | e] | r].
  - exact (inl (inl l)).
  - exact (inl (inr (equiv_inj nat_of_binnat e))).
  - exact (inr r).
Defined. (* computes: the case the digits give *)

Example binnat_trichotomy_example
  : match binnat_trichotomy (binnat_of_nat 4) (binnat_of_nat 9) with
    | inl (inl _) => true | _ => false end = true := idpath.

(** [x ≤ y] exactly when [y] is [x] plus something. *)
Lemma binnat_le_plus {x y : binnat} (p : x ≤ y) : {w : binnat & y = x + w}.
Proof.
  destruct (equiv_leq_add _ _ p) as [k q].
  exists (binnat_of_nat k).
  apply (equiv_inj nat_of_binnat).
  rewrite nat_of_binnat_plus, nat_of_binnat_of_nat.
  exact (q^ @ nat_add_comm _ _).
Defined. (* computes: the witness is the difference *)

Lemma binnat_le_plus_r (x w : binnat) : x ≤ x + w.
Proof.
  unfold le, le_binnat. rewrite nat_of_binnat_plus. exact (leq_add_r _ _).
Qed.

Lemma binnat_plus_le_l (x : binnat) {y z : binnat} (p : y ≤ z) : x + y ≤ x + z.
Proof.
  unfold le, le_binnat. rewrite !nat_of_binnat_plus. exact (nat_add_l_monotone _ p).
Qed.

Lemma binnat_plus_le_reflect_l (x : binnat) {y z : binnat} (p : x + y ≤ x + z) : y ≤ z.
Proof.
  unfold le, le_binnat in *. rewrite !nat_of_binnat_plus in p.
  exact (leq_reflects_add_l _ p).
Qed.

Lemma binnat_plus_lt_l (x : binnat) {y z : binnat} (p : y < z) : x + y < x + z.
Proof.
  unfold lt, lt_binnat. rewrite !nat_of_binnat_plus.
  exact (nat_add_l_strictly_monotone _ p).
Qed.

Lemma binnat_plus_lt_reflect_l (x : binnat) {y z : binnat} (p : x + y < x + z) : y < z.
Proof.
  unfold lt, lt_binnat in *. rewrite !nat_of_binnat_plus in p.
  exact (lt_reflects_add_l _ p).
Qed.

Lemma binnat_mult_pos {x y : binnat} (p : 0 < x) (q : 0 < y) : 0 < x * y.
Proof.
  unfold lt, lt_binnat in *. rewrite nat_of_binnat_mult.
  exact (transport (fun w => w < _) (nat_mul_zero_r (nat_of_binnat x))
    (nat_mul_l_strictly_monotone _ p q)).
Qed.

(** * 3. Cancellation *)

Lemma binnat_plus_cancel_l (z : binnat) {x y : binnat} (p : z + x = z + y) : x = y.
Proof.
  apply (equiv_inj nat_of_binnat).
  apply (isinj_nat_add_l (nat_of_binnat z)).
  exact ((nat_of_binnat_plus z x)^ @ ap nat_of_binnat p @ nat_of_binnat_plus z y).
Qed.

Lemma binnat_mult_cancel_l (z : binnat) (nz : z <> 0) {x y : binnat}
  (p : z * x = z * y) : x = y.
Proof.
  assert (zpos : 0 < z).
  { destruct (binnat_trichotomy 0 z) as [[l | e] | r].
    - exact l.
    - elim (nz e^).
    - elim (not_lt_zero_r _ r). }
  pose (q := (nat_of_binnat_mult z x)^ @ ap nat_of_binnat p @ nat_of_binnat_mult z y).
  destruct (binnat_trichotomy x y) as [[l | e] | r].
  - elim (lt_irrefl _ (transport (fun w => w < nat_of_binnat z * nat_of_binnat y) q
      (nat_mul_l_strictly_monotone _ zpos l))).
  - exact e.
  - elim (lt_irrefl _ (transport (fun w => nat_of_binnat z * nat_of_binnat y < w) q
      (nat_mul_l_strictly_monotone _ zpos r))).
Qed.
