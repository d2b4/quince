(** The numeric inequality behind Bernstein's inequality: for [|z| < 3],
    [e^z ≤ 1 + z + (z²/2) / (1 - |z|/3)]. Since [exp] is the series
    [Σ z^k / k!], [e^z - 1 - z] is its tail from [k = 2]; each term is at
    most [|z|^k / (2 · 3^(k-2))], because [k! ≥ 2 · 3^(k-2)], and these
    sum to [(z²/2) / (1 - |z|/3)] as a geometric series in [|z|/3].

    Original, following Vershynin, *High-Dimensional Probability*, 1st
    ed. (2018; the author's PDF of 2024-05-20), the hint to Exercise
    2.8.5, p. 38, for the statement.

    Contents:
    1. Factorials against powers of [3]
    2. The tail of the series of [exp]
    3. The bound on [exp]

    Layer: Analysis.
    Dependencies: Analysis Series, GeometricSeries, AbsoluteSeries,
    TaylorPoly, ExpSeries, Exp; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, AbsTriangle, Pow, Sum, Archimedean; Numbers
    Linarith; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Pow Sum
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Series GeometricSeries AbsoluteSeries TaylorPoly
  ExpSeries Exp.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. Factorials against powers of [3] *)

Lemma fact_geometric (k : nat) : 2 * pow 3 k ≤ Rfact (S (S k)).
Proof.
  induction k as [| k IH].
  - rewrite Rfact_S, Rfact_S, Rfact_O. cbn. linarith.
  - rewrite (Rfact_S (S (S k))), pow_S.
    assert (i : 3 ≤ INR k.+3) by (pose proof (INR_nonneg k); cbn; linarith).
    assert (e : 2 * (3 * pow 3 k) = 3 * (2 * pow 3 k)) by ring_paths. rewrite e.
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ _ IH) (Rmult_le_compat_r _ _ _ _ i)).
    + linarith.
    + exact (Rlt_le_incl _ _ (Rfact_pos _)).
Qed.

Example fact_geometric_0 : 2 * pow 3 0 ≤ Rfact 2 := fact_geometric 0.

Lemma inv_two_pow3 (i : nat) : / (2 * pow 3 i) = / 2 * pow (/ 3) i.
Proof.
  assert (p3 : (0 : R) < 3) by linarith.
  induction i as [| i IH].
  - cbn. field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
  - rewrite pow_S, pow_S.
    transitivity (/ 3 * / (2 * pow 3 i)); [| rewrite IH; ring_paths].
    assert (q : 0 < pow 3 i) by (apply pow_lt; exact p3).
    field_paths. repeat split; apply Rlt_Req_neq'; first [exact q | exact Rlt_0_2 | exact p3].
Qed.

(** * 2. The tail of the series of [exp] *)

(** The [k + 2]-th term of the series of [e^z] against a geometric
    sequence in [|z| / 3]. *)
Lemma exp_term_tail_le (z : R) (i : nat)
  : exp_term z (S (S i)) ≤ z * z / 2 * pow (Rabs z / 3) i.
Proof.
  refine (Rle_trans _ _ _ (Rle_abs _) _).
  rewrite exp_term_unfold, Rabs_mult, pow_abs,
    (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rinv_pos _ (Rfact_pos _)))).
  rewrite pow_S, pow_S, pow_mult_distrib.
  assert (zz : Rabs z * Rabs z = z * z).
  { rewrite <- Rabs_mult. apply Rabs_pos_eq. exact (Rle_0_sqr z). }
  pose proof (Rinv_le_contravar _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 (pow_lt 3 i ltac:(linarith)))
                (fact_geometric i)) as f.
  rewrite inv_two_pow3 in f.
  pose proof (pow_le (Rabs z) i (Rabs_pos z)) as a.
  assert (e : / Rfact i.+2 * (Rabs z * (Rabs z * pow (Rabs z) i))
              = (z * z * pow (Rabs z) i) * / Rfact i.+2) by (rewrite <- zz; ring_paths).
  assert (e' : z * z / 2 * (pow (Rabs z) i * pow (/ 3) i)
               = (z * z * pow (Rabs z) i) * (/ 2 * pow (/ 3) i)) by ring_paths.
  rewrite e, e'. exact (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rle_0_sqr z) a) f).
Qed.

(** * 3. The bound on [exp] *)

Theorem exp_bernstein_bound (z : R) (hz : Rabs z < 3)
  : exp z ≤ 1 + z + (z * z / 2) / (1 - Rabs z / 3).
Proof.
  assert (r1 : Rabs (Rabs z / 3) < 1).
  { assert (p3 : (0 : R) < 3) by linarith.
    rewrite (Rabs_pos_eq _ (Rmult_le_pos _ _ (Rabs_pos z) (Rlt_le_incl _ _ (Rinv_pos _ p3)))).
    linarith. }
  pose proof (infinite_sum_tail _ _ (exps_sum z) 2) as t.
  pose proof (infinite_sum_scal (z * z / 2) _ _ (GP_infinite _ r1)) as g.
  assert (tl : forall i, exp_term z (i + 2)%nat ≤ z * z / 2 * pow (Rabs z / 3) i)
    by (intros i; rewrite nat_add_comm; exact (exp_term_tail_le z i)).
  pose proof (infinite_sum_le _ _ _ _ tl t g) as l. cbn in l.
  rewrite exp_is_series.
  assert (e0 : exp_term z 0 = 1).
  { rewrite exp_term_unfold, Rfact_O. cbn. field_paths. exact (Rlt_Req_neq' _ Rlt_0_1). }
  assert (e1 : exp_term z 1 = z).
  { rewrite exp_term_unfold, Rfact_S, Rfact_O. cbn. field_paths. exact (Rlt_Req_neq' _ Rlt_0_1). }
  rewrite e0, e1 in l. linarith.
Qed.
