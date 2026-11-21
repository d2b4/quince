(** The indefinite integral on [L²(0, 1)]: for a class [g] in [L²] of
    [Measure/IntervalMeasure]'s measure on [[0, 1)], [lint g x] is the
    inner product of [g] with the class of the indicator of [[0, x)],
    that is [∫₀ˣ g]. It is linear in [g], [0] for [x ≤ 0], [⟨g, 1⟩] for
    [1 ≤ x], Hölder of exponent ½, [|lint g x - lint g y| ≤ ‖g‖ √|x - y|]
    ([lint_holder]), bounded by [‖g‖] ([lint_bound]), and continuous at
    every point; no representative of [g] is chosen.

    Written here, following J. K. Hunter, Notes on Partial Differential
    Equations (UC Davis, revised 2014-06-18): Example 3.59, p. 79, makes
    [∫ₐˣ g] for [g ∈ L¹(a, b)] absolutely continuous; this file takes [g]
    in [L²(0, 1)] and proves continuity, not absolute continuity, which
    it does not define. Example 4.8, p. 97, bounds [|f(x) - f(y)|] by
    [(∫₀¹ |f'|²)^(1/2) |x - y|^(1/2)] through the Cauchy–Schwarz
    inequality, which is [lint_holder] for [g = f'].

    Contents:
    1. The classes of [1] and of [[0, x)]
    2. The indefinite integral
    3. The Hölder bound and continuity
    4. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Colimits.Quotient.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Sqrt.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.LinearAlgebra Require Import InnerProductNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import MeasurableReal.
From Quince.Measure Require Import ExtendedSeries.
From Quince.Measure Require Import Integrable.
From Quince.Measure Require Import IntegralScaling.
From Quince.Measure Require Import IndicatorReal.
From Quince.Measure Require Import LebesgueIntervals.
From Quince.Measure Require Import LebesgueRiemann.
From Quince.Measure Require Import LpIntegrable.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Inner.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section IndefiniteIntegral.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).

  (** * 1. The classes of [1] and of [[0, x)] *)

  Definition l2i_one `{lem : ExcludedMiddle} `{ua : Univalence} : Lp mu 2
    := lp_class mu 2 (Build_LpFun mu 2 (fun _ => 1)
         (islp_interval_continuous 0 1 (fun _ => 1) (continuity_pt_const 1))).

  Lemma l2i_one_inner `{lem : ExcludedMiddle} `{ua : Univalence}
    : l2_qinner mu l2i_one l2i_one = 1.
  Proof.
    change (l2_inner mu (fun _ => 1) (fun _ => 1) = 1).
    rewrite l2_inner_at.
    pose proof (measurable_of_continuity_pt (fun _ : R => 1 * 1) (continuity_pt_const _)).
    rewrite (integral_interval 0 1 (fun _ => 1 * 1)).
    refine (integral_ext _ (fun x => (1 * 1) * rind (ico 0 1) x) _ @ _).
    - intros x. unfold piece. exact (Rmult_comm _ _).
    - rewrite (integral_const_piece (1 * 1) 0 1 (Rlt_le_incl _ _ Rlt_0_1)). cring_paths.
  Qed.

  Lemma inner_norm_l2i_one `{lem : ExcludedMiddle} `{ua : Univalence}
    : inner_norm (l2_qinner mu) l2i_one = 1.
  Proof.
    unfold inner_norm, ip_norm. rewrite l2i_one_inner. exact sqrt_1.
  Qed.

  (** [‖c · 1‖ = |c|]. *)
  Lemma inner_norm_scalar_one `{lem : ExcludedMiddle} `{ua : Univalence} (c : R)
    : inner_norm (l2_qinner mu) (scalar c l2i_one) = Rabs c.
  Proof.
    rewrite (inner_norm_scalar (l2_qinner mu)), inner_norm_l2i_one. exact (Rmult_1_r _).
  Qed.

  Definition l2i_ind `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : Lp mu 2
    := lp_class mu 2 (Build_LpFun mu 2 (rind (ico 0 x))
         (islp_rind mu (ico 0 x) (measurable_ico 0 x) (interval_measure_finite 0 1 _))).

  Local Lemma rind_ico_max `{lem : ExcludedMiddle} `{ua : Univalence} (x t : R)
    : rind (ico 0 x) t = rind (ico 0 (Rmax 0 x)) t.
  Proof.
    apply rind_ext.
    - intros [l u]. exact (l, Rlt_le_trans _ _ _ u (Rmax_r 0 x)).
    - intros [l u]. refine (l, _). destruct (Rle_lt_dec 0 x) as [c | c].
      + rewrite (Rmax_right 0 x c) in u. exact u.
      + rewrite (Rmax_left 0 x (Rlt_le_incl _ _ c)) in u. elim (Rlt_not_le _ _ u l).
  Qed.

  Local Lemma max_sub_le `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) (p : y ≤ x)
    : Rmax 0 x - Rmax 0 y ≤ x - y.
  Proof.
    destruct (Rle_lt_dec 0 y) as [c | c].
    - rewrite (Rmax_right 0 y c), (Rmax_right 0 x (Rle_trans _ _ _ c p)). linarith.
    - rewrite (Rmax_left 0 y (Rlt_le_incl _ _ c)). destruct (Rle_lt_dec 0 x) as [d | d].
      + rewrite (Rmax_right 0 x d). linarith.
      + rewrite (Rmax_left 0 x (Rlt_le_incl _ _ d)). linarith.
  Qed.

  (** [‖χ_[0, x) - χ_[0, y)‖² ≤ x - y] for [y ≤ x]. *)
  Lemma l2i_ind_dist_le `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) (p : y ≤ x)
    : l2_qinner mu (l2i_ind x - l2i_ind y) (l2i_ind x - l2i_ind y) ≤ x - y.
  Proof.
    change (l2_inner mu (fun t => rind (ico 0 x) t + - rind (ico 0 y) t)
              (fun t => rind (ico 0 x) t + - rind (ico 0 y) t) ≤ x - y).
    pose (x' := Rmax 0 x). pose (y' := Rmax 0 y).
    assert (hy : 0 ≤ y') by exact (Rmax_l 0 y).
    assert (hxy : y' ≤ x').
    { unfold x', y'. destruct (Rle_lt_dec 0 y) as [c | c].
      - rewrite (Rmax_right 0 y c), (Rmax_right 0 x (Rle_trans _ _ _ c p)). exact p.
      - rewrite (Rmax_left 0 y (Rlt_le_incl _ _ c)). exact (Rmax_l 0 x). }
    assert (e : forall t, (rind (ico 0 x) t + - rind (ico 0 y) t)
                          * (rind (ico 0 x) t + - rind (ico 0 y) t) = rind (ico y' x') t).
    { intros t. rewrite (rind_ico_max x t), (rind_ico_max y t), (rind_ico_split 0 y' x' t hy hxy).
      refine (_ @ rind_square _ t). unfold x', y'. cring_paths. }
    rewrite l2_inner_at, (ap (integral mu) (path_forall _ _ e)).
    rewrite (integral_rind mu (ico y' x') (measurable_ico _ _)).
    assert (hd : 0 ≤ x' - y') by linarith.
    refine (Rle_trans _ _ _ (to_real_mono _ _ (interval_measure_le 0 1 y' x' hxy) _) _).
    - intros q. unfold of_real in q. destruct (Rle_lt_dec (x' - y') 0); exact (inl_ne_inr _ _ q).
    - rewrite (to_real_of_real _ hd). exact (max_sub_le x y p).
  Qed.

  Lemma l2i_ind_norm_le `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R)
    : inner_norm (l2_qinner mu) (l2i_ind x - l2i_ind y) ≤ sqrt (Rabs (x - y)).
  Proof.
    destruct (Rle_lt_dec y x) as [p | p].
    - unfold inner_norm, ip_norm.
      refine (sqrt_le_mono _ _ (inner_self_nonneg (l2_qinner mu) _) _).
      rewrite (Rabs_right (x - y)); [exact (l2i_ind_dist_le x y p) | linarith].
    - rewrite <- (minus_sym (l2_qinner mu) (l2i_ind x) (l2i_ind y)), (inner_norm_neg (l2_qinner mu)).
      unfold inner_norm, ip_norm.
      refine (sqrt_le_mono _ _ (inner_self_nonneg (l2_qinner mu) _) _).
      rewrite (Rabs_left (x - y)); [| linarith].
      refine (Rle_trans _ _ _ (l2i_ind_dist_le y x (Rlt_le_incl _ _ p)) _). linarith.
  Qed.

  (** * 2. The indefinite integral *)

  Definition lint `{lem : ExcludedMiddle} `{ua : Univalence} (g : Lp mu 2) (x : R) : R
    := l2_qinner mu g (l2i_ind x).

  Lemma lint_plus `{lem : ExcludedMiddle} `{ua : Univalence} (g h : Lp mu 2) (x : R)
    : lint (g + h) x = lint g x + lint h x.
  Proof. exact (inner_plus_l (l2_qinner mu) g h (l2i_ind x)). Qed.

  Lemma lint_scalar `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) (g : Lp mu 2) (x : R)
    : lint (scalar c g) x = c * lint g x.
  Proof. exact (inner_scalar_l (l2_qinner mu) c g (l2i_ind x)). Qed.

  Lemma lint_left `{lem : ExcludedMiddle} `{ua : Univalence} (g : Lp mu 2) (x : R) (p : x ≤ 0)
    : lint g x = 0.
  Proof.
    revert g. srapply Quotient_ind_hprop. intros f.
    change (l2_inner mu f (rind (ico 0 x)) = 0). rewrite l2_inner_at.
    refine (_ @ integral_zero mu).
    apply ap, path_forall. intros t.
    rewrite (rind_out (ico 0 x) t); [cring_paths |].
    intros [l u]. exact (Rlt_not_le _ _ (Rle_lt_trans _ _ _ l u) p).
  Qed.

  Lemma lint_right `{lem : ExcludedMiddle} `{ua : Univalence} (g : Lp mu 2) (x : R) (p : 1 ≤ x)
    : lint g x = l2_qinner mu g l2i_one.
  Proof.
    revert g. srapply Quotient_ind_hprop. intros f.
    change (l2_inner mu f (rind (ico 0 x)) = l2_inner mu f (fun _ => 1)). rewrite !l2_inner_at.
    pose proof (@lp_measurable _ _ mu _ _ 2 f _) as mf.
    pose proof (measurable_rind (ico 0 x) (measurable_ico 0 x)).
    pose proof (measurable_real_mult f (rind (ico 0 x))).
    pose proof (measurable_of_continuity_pt (fun _ : R => 1) (continuity_pt_const _)).
    pose proof (measurable_real_mult f (fun _ => 1)).
    rewrite (integral_interval 0 1 (fun t => f t * rind (ico 0 x) t)),
      (integral_interval 0 1 (fun t => f t * 1)).
    apply integral_ext. intros t. unfold piece.
    destruct (LEM (ico 0 1 t) _) as [[l u] | n].
    - rewrite (rind_in (ico 0 x) t (l, Rlt_le_trans _ _ _ u p)). reflexivity.
    - rewrite (rind_out (ico 0 1) t n). cring_paths.
  Qed.

  (** * 3. The Hölder bound and continuity *)

  Theorem lint_holder `{lem : ExcludedMiddle} `{ua : Univalence} (g : Lp mu 2) (x y : R)
    : Rabs (lint g x - lint g y) ≤ inner_norm (l2_qinner mu) g * sqrt (Rabs (x - y)).
  Proof.
    assert (e : lint g x - lint g y = l2_qinner mu g (l2i_ind x - l2i_ind y)).
    { unfold lint. rewrite (inner_plus_r (l2_qinner mu)), (inner_neg_r (l2_qinner mu)).
      reflexivity. }
    rewrite e.
    refine (Rle_trans _ _ _ (inner_abs_le_norm (l2_qinner mu) _ _) _).
    exact (Rmult_le_compat_l _ _ _ (inner_norm_nonneg (l2_qinner mu) g) (l2i_ind_norm_le x y)).
  Qed.

  Corollary lint_bound `{lem : ExcludedMiddle} `{ua : Univalence} (g : Lp mu 2) (x : R)
    : Rabs (lint g x) ≤ inner_norm (l2_qinner mu) g.
  Proof.
    pose proof (inner_norm_nonneg (l2_qinner mu) g) as hg.
    assert (mid : forall z, 0 ≤ z -> z ≤ 1 -> Rabs (lint g z) ≤ inner_norm (l2_qinner mu) g).
    { intros z l u.
      pose proof (lint_holder g z 0) as h.
      rewrite (lint_left g 0 (Rle_refl _)) in h.
      assert (e : lint g z - 0 = lint g z) by cring_paths.
      assert (ez : z - 0 = z) by cring_paths.
      rewrite e, ez, (Rabs_right z l) in h.
      refine (Rle_trans _ _ _ h _).
      pose proof (sqrt_le_mono z 1 l u) as s. rewrite sqrt_1 in s.
      pose proof (Rmult_le_compat_l _ _ _ hg s) as m. rewrite (Rmult_1_r _) in m. exact m. }
    destruct (Rle_lt_dec x 0) as [c | c].
    - rewrite (lint_left g x c), Rabs_R0. exact hg.
    - destruct (Rle_lt_dec 1 x) as [d | d].
      + rewrite (lint_right g x d), <- (lint_right g 1 (Rle_refl _)).
        exact (mid 1 (Rlt_le_incl _ _ Rlt_0_1) (Rle_refl _)).
      + exact (mid x (Rlt_le_incl _ _ c) (Rlt_le_incl _ _ d)).
  Qed.

  Lemma continuity_pt_lint `{lem : ExcludedMiddle} `{ua : Univalence} (g : Lp mu 2) (x0 : R)
    : continuity_pt (lint g) x0.
  Proof.
    pose (K := inner_norm (l2_qinner mu) g).
    assert (hK : 0 ≤ K) by exact (inner_norm_nonneg (l2_qinner mu) g).
    apply continuity_pt_of_full. intros eps he.
    assert (K1 : 0 < K + 1) by linarith.
    pose (r := eps / (K + 1)).
    assert (hr : 0 < r) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ K1)).
    apply tr. exists (r * r). refine (Rmult_lt_0_compat _ _ hr hr, _).
    intros x hx. unfold Rdist in hx |- *.
    refine (Rle_lt_trans _ _ _ (lint_holder g x x0) _).
    assert (s : sqrt (Rabs (x - x0)) ≤ r).
    { refine (Rle_trans _ _ _ (sqrt_le_mono _ _ (Rabs_pos _) (Rlt_le_incl _ _ hx)) _).
      rewrite (sqrt_square r (Rlt_le_incl _ _ hr)). exact (Rle_refl _). }
    refine (Rle_lt_trans _ (K * r) _ (Rmult_le_compat_l _ _ _ hK s) _).
    assert (e : K * r + r = eps) by (unfold r; cfield_lra).
    linarith.
  Qed.

End IndefiniteIntegral.

(** * 4. Examples *)

Example lint_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (g : Lp (interval_measure 0 1) 2) (x : R)
  : lint g x = l2_qinner (interval_measure 0 1) g (l2i_ind x)
  := idpath.

(** The indefinite integral of [1] at [1] is [1]. *)
Example lint_one_one `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
  : lint l2i_one 1 = 1.
Proof. rewrite (lint_right l2i_one 1 (Rle_refl _)). exact l2i_one_inner. Qed.

Example l2i_ind_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat} (x : R)
  : l2_qinner (interval_measure 0 1) (l2i_ind x) l2i_one
    = l2_inner (interval_measure 0 1) (rind (ico 0 x)) (fun _ => 1)
  := idpath.
