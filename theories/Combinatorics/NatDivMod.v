(** Division with remainder of natural numbers: the uniqueness of
    quotient and remainder, the specification [n = m * (n / m) + n mod m]
    and its variants, the bounds on the remainder, division by [0] and
    [1], and cancelling a factor or an added multiple.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Nat.Division, lines 166–342; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); its proofs are upstream's, over the
    kernel's Spaces.Nat.Core. Combinatorics/NatDivision re-exports the
    whole module.

    Contents:
    1. Division and remainder
    2. Properties of division
    3. Examples

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Spaces.Nat.Division (lines 166–342:
    nat_div_mod_unique to nat_div_mul_add_cancel_l); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 157 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivides.

Local Set Universe Minimization ToSet.

Local Open Scope nat_scope.

(** * 1. Division and remainder *)

(** * 2. Properties of division *)

Local Definition nat_div_mod_unique_helper b q1 q2 r1 r2
  : r1 < b -> r2 < b -> q1 < q2 -> b * q1 + r1 <> b * q2 + r2.
Proof.
  intros H1 H2 H3 p.
  rewrite 2 (nat_add_comm (b * _)) in p.
  apply nat_moveL_nV in p.
  rewrite nat_sub_l_add_r in p; only 2: rapply nat_mul_l_monotone.
  rewrite <- nat_dist_sub_l in p.
  rewrite nat_add_comm in p.
  apply nat_moveR_nV in p.
  napply (snd (@leq_iff_not_gt b (r1 - r2))).
  2: exact (lt_leq_lt_trans _ H1).
  rewrite p.
  snapply (leq_mul_r _ _ 0).
  by apply equiv_lt_lt_sub.
Qed.

(** Quotients and remainders are uniquely determined. *)
Definition nat_div_mod_unique d q1 q2 r1 r2
  : r1 < d -> r2 < d -> d * q1 + r1 = d * q2 + r2
    -> q1 = q2 /\ r1 = r2.
Proof.
  intros H1 H2 p.
  destruct (nat_trichotomy q1 q2) as [[q | q] | q].
  - contradiction (nat_div_mod_unique_helper d q1 q2 r1 r2).
  - split; trivial.
    destruct q.
    by apply isinj_nat_add_l in p.
  - by contradiction (nat_div_mod_unique_helper d q2 q1 r2 r1).
Defined. (* computes: NumberTheory/IntBezout's Example reduces nat_bezout through it *)

(** Divisibility by a positive natural number is a hprop. *)
Instance ishprop_nat_divides n m : 0 < n -> IsHProp (n | m).
Proof.
  intros H.
  apply hprop_allpath.
  intros [x p] [y q].
  rapply path_sigma_hprop.
  destruct H as [|n]; simpl.
  1: exact ((nat_mul_one_r _)^ @ p @ q^ @ nat_mul_one_r _).
  refine (fst (nat_div_mod_unique n.+1 x y 0 0 _ _ _)).
  lhs napply nat_add_zero_r.
  rhs napply nat_add_zero_r.
  rewrite 2 (nat_mul_comm n.+1).
  exact (p @ q^).
Qed.

(** This specifies the behaviour of [nat_div_mod_helper] when [u <= y]. *)
Definition nat_div_mod_helper_spec x y q u (H : u <= y)
  : let (q', u') := nat_div_mod x y q u in
     x + y.+1 * q + (y - u) = y.+1 * q' + (y - u') /\ u' <= y.
Proof.
  intros d r.
  induction x as [|x IHx] in y, q, u, H, d, r |- *; only 1: by split.
  destruct u as [|u].
  - destruct (IHx y q.+1 y _) as [p H'].
    split; trivial.
    rewrite <- p, nat_sub_zero_r, nat_sub_cancel, nat_add_zero_r.
    simpl.
    by rewrite nat_add_succ_r, <- 2 nat_add_assoc, nat_mul_succ_r.
  - destruct (IHx y q u _) as [p H'].
    split; trivial.
    rewrite <- p, 2 nat_add_succ_l, <- nat_add_succ_r.
    snapply ap.
    rewrite nat_sub_succ_r.
    apply nat_succ_pred.
    rapply lt_moveL_nV.
Defined. (* computes: NumberTheory/IntBezout's Example reduces nat_bezout through it *)

(** Division and modulo can be put in quotient-remainder form. *)
Definition nat_div_mod_spec x y : x = y * (x / y) + x mod y.
Proof.
  destruct y as [|y]; only 1: reflexivity.
  pose proof (p := fst (nat_div_mod_helper_spec x y 0 y _)).
  by rewrite nat_mul_zero_r, nat_sub_cancel, 2 nat_add_zero_r in p.
Defined. (* computes: NumberTheory/IntBezout's Example reduces nat_bezout through it *)

Definition nat_div_mod_spec' x y : x - y * (x / y) = x mod y.
Proof.
  apply nat_moveR_nV.
  rhs napply nat_add_comm.
  apply nat_div_mod_spec.
Qed.

Definition nat_div_mod_spec'' x y : x - x mod y = y * (x / y).
Proof.
  apply nat_moveR_nV.
  apply nat_div_mod_spec.
Qed.

Definition nat_mod_lt_r' n m r : r < m -> n mod m < m.
Proof.
  intros H; destruct H; only 1: exact _.
  rapply (lt_leq_lt_trans (m:=m)).
Defined. (* computes: NumberTheory/IntBezout's Example reduces nat_bezout through it *)
Hint Immediate nat_mod_lt_r' : typeclass_instances.

(** [n] modulo [m] is less than [m]. *)
Instance nat_mod_lt_r n m : 0 < m -> n mod m < m
  := nat_mod_lt_r' n m 0.

(** [n] modulo [m] is less than or equal to [m]. *)
Instance nat_mod_leq_l n m : n mod m <= n.
Proof.
  rewrite <- nat_div_mod_spec'.
  rapply leq_moveR_nV.
Qed.

(** Division is unique. *)
Definition nat_div_unique x y q r (H : r < y) (p : y * q + r = x) : x / y = q
  := fst (nat_div_mod_unique y (x / y) q (x mod y) r _ _ (p @ nat_div_mod_spec x y)^).

(** Modulo is unique. *)
Definition nat_mod_unique x y q r (H : r < y) (p : y * q + r = x) : x mod y = r
  := snd (nat_div_mod_unique y (x / y) q (x mod y) r _ _ (p @ nat_div_mod_spec x y)^).

(** [0] divided by any number is [0]. *)
Definition nat_div_zero_l n : 0 / n = 0.
Proof.
  by induction n.
Qed.

(** [n] divided by [0] is [0] by convention. *)
Definition nat_div_zero_r n : n / 0 = 0 := idpath.

(** [n] divided by [1] is [n]. *)
Definition nat_div_one_r n : n / 1 = n.
Proof.
  lhs_V napply nat_mul_one_l.
  lhs_V napply nat_add_zero_r.
  symmetry; apply nat_div_mod_spec.
Qed.

(** [n] divided by [n] is [1]. *)
Definition nat_div_cancel n : 0 < n -> n / n = 1.
Proof.
  intros [|m _]; trivial.
  napply (nat_div_unique _ _ _ 0); only 1: exact _.
  lhs napply nat_add_zero_r.
  napply nat_mul_one_r.
Qed.

(** A number divided by a larger number is 0. *)
Definition nat_div_lt n m : n < m -> n / m = 0.
Proof.
  intros H.
  snapply (nat_div_unique _ _ _ _ H).
  by rewrite nat_mul_zero_r, nat_add_zero_l.
Qed.

(** [n * m] divided by [n] is [m]. *)
Definition nat_div_mul_cancel_l n m : 0 < n -> (n * m) / n = m.
Proof.
  intros H.
  napply (nat_div_unique _ _ _ _ H).
  apply nat_add_zero_r.
Qed.

(** [n * m] divided by [n] is [m]. *)
Definition nat_div_mul_cancel_r n m : 0 < m -> (n * m) / m = n.
Proof.
  rewrite nat_mul_comm.
  apply nat_div_mul_cancel_l.
Qed.

(** More generally, [n * m + k] divided by [n] is [m + k / n]. *)
Definition nat_div_mul_add_cancel_l n m k : 0 < n -> (n * m + k) / n = m + k / n.
Proof.
  intros H.
  rapply (nat_div_unique _ _ _ (k mod n) _).
  rewrite nat_dist_l.
  lhs_V napply nat_add_assoc.
  f_ap.
  symmetry; apply nat_div_mod_spec.
Qed.

(** * 3. Examples *)

Example nat_div_seventeen_five : 17 / 5 = 3 := idpath.

Example nat_mod_seventeen_five : 17 mod 5 = 2 := idpath.
