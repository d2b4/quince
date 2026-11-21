(** Young's inequality and the convexity of real powers. The
    exponential lies above each of its tangents, so it is convex; on
    logarithms this is the weighted inequality of arithmetic and
    geometric means, [aᵗ b¹⁻ᵗ ≤ t a + (1 - t) b], and with [t = 1/p]
    Young's inequality [a b ≤ aᵖ/p + b^q/q] for conjugate exponents.
    With [b = 1] it is Bernoulli's inequality [1 + e (r - 1) ≤ rᵉ] for
    [1 ≤ e], which puts [x ↦ xᵉ] above its tangents, so it is convex on
    the non-negative reals. Two consequences bound [(a + b)ᵉ]: by
    [2ᵉ (aᵉ + bᵉ)], which makes [Lᵖ] closed under sums, and by the
    weighted form Minkowski's inequality integrates.

    Re-proved from FormalML utils/RealAdd ([youngs_ineq],
    [power_convex], [power_ineq_convex], [power_minkowski_helper],
    [power_minkowski_subst]; the module names no author; IBM's FormalML
    project).
    Changes: convexity of [exp] and of [x ↦ xᵉ] from tangent lines
    ([1 + x ≤ exp x] and Bernoulli's inequality) rather than from
    derivatives, through Analysis/ConvexTangent's
    [convex_of_supported]; Young's inequality through the weighted mean
    inequality; Minkowski's helper stated with the two norms [α] and
    [β] in place of the parameter [t = α / (α + β)]; [power_convex]
    for [0 ≤ x] and [0 ≤ y], where upstream's holds on all of [R];
    [power_sum_le] with the constant [2ᵉ], where upstream's
    [power_ineq_convex] has [2^(e - 1)].

    Contents:
    1. The exponential is convex
    2. Weighted means and Young's inequality
    3. Bernoulli's inequality and convexity of powers
    4. Powers of sums

    Layer: Analysis.

    Provenance: FormalML; module utils/RealAdd (`power_convex`,
    `power_ineq_convex`, `youngs_ineq`, section `power_minkowski`, lines
    2078-2700 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 7114
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module Convex.
From Quince.Analysis Require Import Exp Ln Rpower RealPower ConvexSet ConvexFunction ConvexTangent.
Local Open Scope hierarchy_scope.

(** * 1. The exponential is convex *)

(** [exp] is supported by itself: [exp x + exp x * (y - x) ≤ exp y],
    from [1 + x ≤ exp x]. *)
Theorem convex_exp `{lem : ExcludedMiddle} `{ua : Univalence} : IsConvexOn ⊤ exp.
Proof.
  refine (convex_of_supported ⊤ (convex_top R) exp exp (fun x y _ _ => Rle_rewrite_l _ (exp_tangent x y))).
  cring_paths.
Qed.

(** * 2. Weighted means and Young's inequality *)

Lemma power_amgm `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b t : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ t) (h1 : t ≤ 1)
  : power a t * power b (1 - t) ≤ t * a + (1 - t) * b.
Proof.
  assert (h1' : 0 ≤ 1 - t) by linarith.
  pose proof (Rmult_le_pos t a h0 ha). pose proof (Rmult_le_pos (1 - t) b h1' hb).
  destruct (Rle_lt_dec a 0) as [la | la].
  - rewrite (power_nonpos_base a t la).
    assert (z : 0 * power b (1 - t) = 0) by cring_paths. rewrite z. linarith.
  - destruct (Rle_lt_dec b 0) as [lb | lb].
    + rewrite (power_nonpos_base b _ lb).
      assert (z : power a t * 0 = 0) by cring_paths. rewrite z. linarith.
    + rewrite (power_pos_base a t la), (power_pos_base b _ lb). unfold Rpower.
      refine (Rle_rewrite_l _ (Rle_rewrite_r _ (convex_exp (ln a) (ln b) t tt tt h0 h1))).
      * exact (exp_plus _ _).
      * rewrite (exp_ln a la), (exp_ln b lb). reflexivity.
Qed.

Example power_amgm_half `{lem : ExcludedMiddle} `{ua : Univalence}
  : power 1 (/ 2) * power 1 (1 - / 2) ≤ / 2 * 1 + (1 - / 2) * 1.
Proof.
  pose proof Rlt_0_1. pose proof Rlt_0_2.
  refine (power_amgm 1 1 (/ 2) _ _ _ _); linarith.
Qed.

(** Young's inequality for conjugate exponents [1/p + 1/q = 1]. *)
Theorem young `{lem : ExcludedMiddle} `{ua : Univalence}
  (p q a b : R) (hp : 0 < p) (hq : 0 < q) (hpq : / p + / q = 1)
  (ha : 0 ≤ a) (hb : 0 ≤ b)
  : a * b ≤ power a p / p + power b q / q.
Proof.
  pose proof (Rinv_pos p hp). pose proof (Rinv_pos q hq).
  assert (ht0 : 0 ≤ / p) by linarith.
  assert (ht1 : / p ≤ 1).
  { assert (e0 : / p = 1 - / q) by (rewrite <- hpq; cring_paths). rewrite e0. linarith. }
  pose proof (power_amgm (power a p) (power b q) (/ p) (power_nonneg _ _) (power_nonneg _ _)
                ht0 ht1) as H.
  assert (e1 : 1 - / p = / q) by (rewrite <- hpq; cring_paths).
  rewrite e1, (power_inv_cancel a p ha hp), (power_inv_cancel b q hb hq) in H.
  refine (Rle_rewrite_r _ H). cring_paths.
Qed.

(** * 3. Bernoulli's inequality and convexity of powers *)

Lemma power_bernoulli `{lem : ExcludedMiddle} `{ua : Univalence}
  (r e : R) (hr : 0 ≤ r) (he : 1 ≤ e) : 1 + e * (r - 1) ≤ power r e.
Proof.
  assert (he0 : 0 < e) by (pose proof Rlt_0_1; linarith).
  pose proof (Rinv_pos e he0).
  assert (ht0 : 0 ≤ / e) by linarith.
  assert (ht1 : / e ≤ 1).
  { pose proof (Rmult_le_compat_l (/ e) 1 e ht0 he) as H.
    assert (q1 : / e * 1 = / e) by cring_paths. assert (q2 : / e * e = 1) by cfield_lra.
    rewrite q1, q2 in H. exact H. }
  pose proof (power_amgm (power r e) 1 (/ e) (power_nonneg _ _) (Rlt_le_incl _ _ Rlt_0_1)
                ht0 ht1) as H.
  rewrite (power_inv_cancel r e hr he0), power_base_one in H.
  pose proof (Rmult_le_compat_l e _ _ (Rlt_le_incl _ _ he0) H) as H'.
  assert (q1 : e * (r * 1) = e * r) by cring_paths.
  assert (q2 : e * (/ e * power r e + (1 - / e) * 1) = power r e + e - 1) by cfield_lra.
  rewrite q1, q2 in H'.
  assert (q3 : 1 + e * (r - 1) = 1 + e * r - e) by cring_paths.
  rewrite q3. linarith.
Qed.

Example power_bernoulli_one `{lem : ExcludedMiddle} `{ua : Univalence}
  (e : R) (he : 1 ≤ e) : 1 + e * (1 - 1) ≤ power 1 e.
Proof. exact (power_bernoulli 1 e (Rlt_le_incl _ _ Rlt_0_1) he). Qed.

(** [x ↦ xᵉ] lies above its tangent at a positive point. *)
Lemma power_tangent `{lem : ExcludedMiddle} `{ua : Univalence}
  (m x e : R) (hm : 0 < m) (hx : 0 ≤ x) (he : 1 ≤ e)
  : power m e * (1 + e * (x / m - 1)) ≤ power x e.
Proof.
  pose proof (Rinv_pos m hm) as hm'.
  assert (hxm : 0 ≤ x / m) by exact (Rmult_le_pos _ _ hx (Rlt_le_incl _ _ hm')).
  pose proof (Rmult_le_compat_l (power m e) _ _ (power_nonneg m e)
                (power_bernoulli (x / m) e hxm he)) as H.
  refine (Rle_rewrite_r _ H).
  rewrite (power_mult_distr x (/ m) e hx (Rlt_le_incl _ _ hm')), (power_inv_base m e hm).
  pose proof (power_pos m e hm). cfield_lra.
Qed.

(** On [[0, ∞)], [x ↦ xᵉ] is supported by the slope [e xᵉ / x], which
    is [0] at [0], where [0ᵉ = 0]. *)
Lemma power_supported `{lem : ExcludedMiddle} `{ua : Univalence} (e : R) (he : 1 ≤ e)
  : IsSupportedOn (fun x => Build_HProp (0 ≤ x)) (fun x => power x e) (fun m => e * power m e / m).
Proof.
  intros m x hm hx. cbn in hm, hx |- *.
  destruct (Rle_lt_dec m 0) as [l | l].
  - rewrite (power_nonpos_base m e l).
    assert (z : 0 + e * 0 / m * (x - m) = 0) by cring_paths.
    rewrite z. exact (power_nonneg x e).
  - refine (Rle_rewrite_l _ (power_tangent m x e l hx he)).
    pose proof (power_pos m e l). cfield_lra.
Qed.

Theorem power_convex `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y t e : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : 0 ≤ t) (h1 : t ≤ 1)
  (he : 1 ≤ e)
  : power (t * x + (1 - t) * y) e ≤ t * power x e + (1 - t) * power y e.
Proof. exact (convex_of_supported _ convex_nonneg _ _ (power_supported e he) x y t hx hy h0 h1). Qed.

(** * 4. Powers of sums *)

Lemma power_sum_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b e : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 1 ≤ e)
  : power (a + b) e ≤ power 2 e * (power a e + power b e).
Proof.
  pose proof Rlt_0_2 as two. pose proof (Rinv_pos 2 two).
  assert (q : a + b = 2 * (/ 2 * a + (1 - / 2) * b)) by cfield_lra.
  assert (hm : 0 ≤ / 2 * a + (1 - / 2) * b).
  { pose proof (Rmult_le_pos (/ 2) a ltac:(linarith) ha).
    pose proof (Rmult_le_pos (1 - / 2) b ltac:(linarith) hb). linarith. }
  rewrite q, (power_mult_distr 2 _ e (Rlt_le_incl _ _ two) hm).
  apply Rmult_le_compat_l; [exact (power_nonneg 2 e) |].
  pose proof (power_convex a b (/ 2) e ha hb ltac:(linarith) ltac:(linarith) he).
  pose proof (power_nonneg a e). pose proof (power_nonneg b e). linarith.
Qed.

(** Minkowski's pointwise bound: for positive [α] and [β], at [a = α]
    and [b = β] it is an equality. *)
Theorem power_minkowski `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b α β e : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 < β)
  (he : 1 ≤ e)
  : power (a + b) e
    ≤ power (α + β) (e - 1) * (α * (power a e / power α e) + β * (power b e / power β e)).
Proof.
  assert (hs : 0 < α + β) by linarith.
  pose proof (Rinv_pos α hα) as hα'. pose proof (Rinv_pos β hβ) as hβ'.
  pose proof (Rinv_pos _ hs).
  assert (hx : 0 ≤ a * ((α + β) / α)).
  { refine (Rmult_le_pos _ _ ha (Rlt_le_incl _ _ (Rdiv_pos _ _ hs hα))). }
  assert (hy : 0 ≤ b * ((α + β) / β)).
  { refine (Rmult_le_pos _ _ hb (Rlt_le_incl _ _ (Rdiv_pos _ _ hs hβ))). }
  assert (ht0 : 0 ≤ α / (α + β)) by exact (Rlt_le_incl _ _ (Rdiv_pos _ _ hα hs)).
  assert (ht1 : α / (α + β) ≤ 1).
  { pose proof (Rdiv_pos _ _ hβ hs). assert (q : α / (α + β) = 1 - β / (α + β)) by cfield_lra.
    rewrite q. linarith. }
  pose proof (power_convex _ _ (α / (α + β)) e hx hy ht0 ht1 he) as C.
  assert (qa : α / (α + β) * (a * ((α + β) / α)) + (1 - α / (α + β)) * (b * ((α + β) / β))
               = a + b) by cfield_lra.
  rewrite qa in C.
  rewrite (power_mult_distr a _ e ha (Rlt_le_incl _ _ (Rdiv_pos _ _ hs hα))),
    (power_mult_distr b _ e hb (Rlt_le_incl _ _ (Rdiv_pos _ _ hs hβ))),
    (power_mult_distr (α + β) (/ α) e (Rlt_le_incl _ _ hs) (Rlt_le_incl _ _ hα')),
    (power_mult_distr (α + β) (/ β) e (Rlt_le_incl _ _ hs) (Rlt_le_incl _ _ hβ')),
    (power_inv_base α e hα), (power_inv_base β e hβ), (power_pred (α + β) e hs) in C.
  refine (Rle_rewrite_r _ C).
  pose proof (power_pos α e hα). pose proof (power_pos β e hβ). cfield_lra.
Qed.
