(** The number [π] as [4 ∫₀¹ 1 / (1 + x²)]. The integrand is
    Lipschitz on [0, 1] with constant [2], since
    [1 / (1 + y²) - 1 / (1 + z²) = (z - y) (z + y) / ((1 + y²) (1 + z²))],
    so it is integrable there without excluded middle and [π] is a
    plain constant. On [0, 1] the integrand lies between [1 / 2] and
    [1], so [2 ≤ π ≤ 4].

    Original; the definition of [π] through the integral of the
    derivative of the arctangent is the one used by K. Conrad, "The
    Gaussian integral", for the proof by differentiation under the
    integral sign. The integrand is continuous everywhere, since
    [|1 / u - 1 / v| ≤ |u - v|] for [u, v ≥ 1].

    Contents:
    1. The integrand
    2. The definition
    3. Bounds
    4. Continuity of the integrand

    Layer: Analysis.
    Dependencies: LipschitzIntegrable, Integral, IntegralLinear,
    FunctionLimits, Continuity; Reals Axioms, Ring, Order, Inequalities,
    Archimedean, Abs, AbsTriangle, Dist; Hierarchy Operations,
    Notations; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities Archimedean Abs AbsTriangle Dist.
From Quince.Analysis Require Import FunctionLimits Continuity Integral IntegralLinear
  LipschitzIntegrable.
Local Open Scope hierarchy_scope.

(** * 1. The integrand *)

Definition atan_density (x : R) : R := / (1 + x * x).

Example atan_density_unfold (x : R) : atan_density x = / (1 + x * x) := idpath.

Lemma one_plus_sqr_ge_1 (x : R) : 1 ≤ 1 + x * x.
Proof. exact (Rle_plus_nonneg 1 _ (Rle_0_sqr x)). Qed.

Lemma one_plus_sqr_pos (x : R) : 0 < 1 + x * x.
Proof. exact (Rlt_le_trans _ _ _ Rlt_0_1 (one_plus_sqr_ge_1 x)). Qed.

Lemma atan_density_pos (x : R) : 0 < atan_density x.
Proof. exact (Rinv_pos _ (one_plus_sqr_pos x)). Qed.

Lemma atan_density_le_1 (x : R) : atan_density x ≤ 1.
Proof.
  refine (Rle_rewrite_r _ (Rinv_le_contravar _ _ Rlt_0_1 (one_plus_sqr_ge_1 x))).
  field_paths. exact (Rlt_Req_neq' _ Rlt_0_1).
Qed.

Lemma Rmult_le_both (a b c d : R) (ha : 0 ≤ a) (hc : 0 ≤ c) (ab : a ≤ b) (cd : c ≤ d)
  : a * c ≤ b * d.
Proof.
  exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ hc ab)
           (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ ha ab) cd)).
Qed.

Lemma atan_density_diff (y z : R)
  : atan_density y - atan_density z = (z - y) * (z + y) * (atan_density y * atan_density z).
Proof.
  unfold atan_density. pose proof (one_plus_sqr_pos y) as py. pose proof (one_plus_sqr_pos z) as pz.
  field_paths; repeat split; apply Rlt_Req_neq'; assumption.
Qed.

Lemma atan_density_lipschitz : lipschitz_on atan_density 0 1 2.
Proof.
  intros y z h1 h2 h3 h4. unfold Rdist.
  rewrite atan_density_diff, (Rabs_mult ((z - y) * (z + y))), (Rabs_mult (z - y)).
  pose proof (Rmult_lt_0_compat _ _ (atan_density_pos y) (atan_density_pos z)) as p.
  rewrite (Rabs_pos_eq (atan_density y * atan_density z) (Rlt_le_incl _ _ p)).
  assert (s0' : 0 ≤ z + y).
  { exact (Rle_rewrite_l (Rplus_0_l 0) (Rplus_le_compat _ _ _ _ h3 h1)). }
  assert (s2 : z + y ≤ 2).
  { refine (Rle_rewrite_r _ (Rplus_le_compat _ _ _ _ h4 h2)). ring_paths. }
  rewrite (Rabs_pos_eq (z + y) s0'), (Rabs_minus_sym z y).
  refine (Rle_rewrite_r (y := Rabs (y - z) * 2 * 1) _ _); [ring_paths |].
  refine (Rmult_le_both _ _ _ _ (Rmult_le_pos _ _ (Rabs_pos _) s0') (Rlt_le_incl _ _ p) _ _).
  - exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) s2).
  - exact (Rle_rewrite_r (Rmult_1_l 1) (Rmult_le_both _ _ _ _ (Rlt_le_incl _ _ (atan_density_pos y))
             (Rlt_le_incl _ _ (atan_density_pos z)) (atan_density_le_1 y) (atan_density_le_1 z))).
Qed.

(** * 2. The definition *)

Definition atan_density_integrable : Riemann_integrable atan_density 0 1
  := lipschitz_integrable _ 0 1 2 (Rlt_le_incl _ _ Rlt_0_1) (Rlt_le_incl _ _ Rlt_0_2)
       atan_density_lipschitz.

Lemma Rlt_0_4 : 0 < (4 : R).
Proof.
  refine (transport (fun w => 0 < w) _ (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2)). ring_paths.
Qed.

Definition pi : R := 4 * RiemannInt atan_density 0 1 atan_density_integrable.

Example pi_unfold : pi = 4 * RiemannInt atan_density 0 1 atan_density_integrable := idpath.

Lemma RiemannInt_atan_density (pr : Riemann_integrable atan_density 0 1)
  : RiemannInt atan_density 0 1 pr = pi / 4.
Proof.
  unfold pi. rewrite (RiemannInt_P_indep _ 0 1 pr atan_density_integrable).
  pose proof (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2) as p4.
  field_paths. exact (Rlt_Req_neq' _ p4).
Qed.

(** * 3. Bounds *)

Lemma atan_density_ge_half (x : R) (h1 : 0 ≤ x) (h2 : x ≤ 1) : / 2 ≤ atan_density x.
Proof.
  refine (Rinv_le_contravar _ _ (one_plus_sqr_pos x) _).
  refine (Rle_rewrite_r _ (Rplus_le_compat_l 1 _ _ (Rmult_le_both _ _ _ _ h1 h1 h2 h2))).
  ring_paths.
Qed.

Theorem pi_bounds : prod (2 ≤ pi) (pi ≤ 4).
Proof.
  destruct (RiemannInt_bounds atan_density 0 1 (/ 2) 1 atan_density_integrable
              atan_density_ge_half (fun y _ _ => atan_density_le_1 y)) as [l u].
  unfold pi. split.
  - refine (Rle_rewrite_l _ (Rmult_le_compat_l 4 _ _ _ l)).
    + field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
    + exact (Rlt_le_incl _ _ Rlt_0_4).
  - refine (Rle_rewrite_r _ (Rmult_le_compat_l 4 _ _ _ u)).
    + ring_paths.
    + exact (Rlt_le_incl _ _ Rlt_0_4).
Qed.

Corollary pi_pos : 0 < pi.
Proof. exact (Rlt_le_trans _ _ _ Rlt_0_2 (fst pi_bounds)). Qed.

(** * 4. Continuity of the integrand *)

Lemma inv_dist_le (u v : R) (hu : 1 ≤ u) (hv : 1 ≤ v) : Rdist (/ u) (/ v) ≤ Rdist u v.
Proof.
  pose proof (Rlt_le_trans _ _ _ Rlt_0_1 hu) as pu. pose proof (Rlt_le_trans _ _ _ Rlt_0_1 hv) as pv.
  assert (e : / u - / v = (v - u) * (/ u * / v)).
  { field_paths; repeat split; apply Rlt_Req_neq'; assumption. }
  pose proof (Rmult_lt_0_compat _ _ (Rinv_pos _ pu) (Rinv_pos _ pv)) as p.
  unfold Rdist. rewrite e, Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ p)), (Rabs_minus_sym v u).
  refine (Rle_rewrite_r (Rmult_1_r _) (Rmult_le_compat_l _ _ _ (Rabs_pos _) _)).
  refine (Rle_rewrite_r (Rmult_1_l 1) (Rmult_le_both _ _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ pu))
            (Rlt_le_incl _ _ (Rinv_pos _ pv)) _ _)).
  - refine (Rle_rewrite_r _ (Rinv_le_contravar _ _ Rlt_0_1 hu)). field_paths.
    exact (Rlt_Req_neq' _ Rlt_0_1).
  - refine (Rle_rewrite_r _ (Rinv_le_contravar _ _ Rlt_0_1 hv)). field_paths.
    exact (Rlt_Req_neq' _ Rlt_0_1).
Qed.

Lemma continuity_atan_density (x0 : R) : continuity_pt atan_density x0.
Proof.
  apply continuity_pt_of_full. intros eps he.
  pose proof (continuity_pt_plus _ _ x0 (continuity_pt_const 1 x0)
                (continuity_pt_mult _ _ x0 (continuity_pt_id x0) (continuity_pt_id x0))) as hc.
  refine (Trunc_functor (-1) _ (continuity_pt_full _ x0 hc eps he)). intros [d [pd hd]].
  exists d. refine (pd, fun x hx => Rle_lt_trans _ _ _ _ (hd x hx)).
  exact (inv_dist_le _ _ (one_plus_sqr_ge_1 x) (one_plus_sqr_ge_1 x0)).
Qed.
