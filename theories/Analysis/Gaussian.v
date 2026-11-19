(** The Gaussian integral, under [ExcludedMiddle]:
    [∫ exp (- x²)] over the line is [sqrt π]. By GaussianDerivative,
    [G² + B] has derivative zero, so it is constant, equal to its value
    [B 0 = ∫₀¹ 1 / (1 + x²) = π / 4] at zero. Since
    [0 ≤ B t ≤ exp (- t²)], [G t²] tends to [π / 4]; as [G t ≥ 0] for
    [t ≥ 0], [|G t - s| s ≤ |G t² - s²|] with [s = sqrt π / 2], so
    [G t] tends to [s] and the improper integral over [[0, ∞)] is [s].
    The substitution [x ↦ - x] turns the integral over [[A, 0]] into
    [G (- A)], so the integral over [(-∞, 0]] is [s] too, and over the
    line [2 s = sqrt π].

    Original; K. Conrad, "The Gaussian integral" (the author's note,
    PDF of 2024-11-23), section 3, "Third proof", p. 2, for the proof by
    differentiation under the integral sign.

    Contents:
    1. [G² + B] is constant
    2. Bounds on [B] and [G]
    3. The limit of [G]
    4. The integral over the half-lines and the line

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax Abs AbsTriangle Dist.
From Quince.Analysis Require Import Continuity ExtremeValue Derivatives Exp Sqrt Integral IntegralLinear
  IntegralContinuous Primitive IntegrationRules MeanValue Improper ImproperLine ImproperExp Pi
  GaussianDerivative.
Local Open Scope hierarchy_scope.

Section Gaussian.

  (** * 1. [G² + B] is constant *)

  Lemma gauss_sum_0 `{lem : ExcludedMiddle} `{ua : Univalence} : gauss_sum 0 = pi / 4.
  Proof.
    assert (e : forall x, gauss_param 0 x = atan_density x).
    { intro x. unfold gauss_param. refine (ap (fun w => w * _) (ap exp _ @ exp_0) @ Rmult_1_l _).
      cring_paths. }
    unfold gauss_sum, gauss_B. rewrite gauss_G_0.
    rewrite (RiemannInt_ext _ atan_density 0 1 _ atan_density_integrable e).
    rewrite RiemannInt_atan_density. cring_paths.
  Qed.

  Theorem gauss_sum_const `{lem : ExcludedMiddle} `{ua : Univalence} (T : R) : gauss_sum T = pi / 4.
  Proof.
    refine (_ @ gauss_sum_0).
    assert (hc : forall a b, continuous_on gauss_sum a b).
    { intros a b x _ _. exact (derivable_continuous_pt _ x _ (derivable_gauss_sum x)). }
    destruct (Rle_lt_dec 0 T) as [h | h].
    - exact (null_derivative_loc gauss_sum 0 T (hc 0 T) (fun x _ _ => derivable_gauss_sum x)
               0 T (Rle_refl 0) (Rle_refl T) h)^.
    - exact (null_derivative_loc gauss_sum T 0 (hc T 0) (fun x _ _ => derivable_gauss_sum x)
               T 0 (Rle_refl T) (Rle_refl 0) (Rlt_le_incl _ _ h)).
  Qed.

  (** * 2. Bounds on [B] and [G] *)

  Lemma gauss_param_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
    (T y : R) (h1 : 0 ≤ y) (h2 : y ≤ 1)
    : prod (0 ≤ gauss_param T y) (gauss_param T y ≤ exp (- (T * T))).
  Proof.
    pose proof (Rlt_le_incl _ _ (exp_pos (- (T * T * (1 + y * y))))) as e0.
    pose proof (Rlt_le_incl _ _ (atan_density_pos y)) as a0.
    refine (Rmult_le_pos _ _ e0 a0, Rle_rewrite_r (Rmult_1_r _) (mult_le_both _ _ _ _ e0 a0 _
              (atan_density_le_1 y))).
    apply exp_le, Ropp_le_contravar.
    exact (Rle_rewrite_l (Rmult_1_r _) (Rmult_le_compat_l _ _ _ (Rle_0_sqr T) (one_plus_sqr_ge_1 y))).
  Qed.

  Lemma gauss_B_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
    (T : R) : prod (0 ≤ gauss_B T) (gauss_B T ≤ exp (- (T * T))).
  Proof.
    destruct (RiemannInt_bounds (gauss_param T) 0 1 0 (exp (- (T * T))) (gauss_param_integrable T)
                (fun y h1 h2 => fst (gauss_param_bounds T y h1 h2))
                (fun y h1 h2 => snd (gauss_param_bounds T y h1 h2))) as [l u].
    split.
    - refine (Rle_rewrite_l _ l). cring_paths.
    - refine (Rle_rewrite_r _ u). cring_paths.
  Qed.

  Lemma gauss_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : R) (ab : a ≤ b) : Riemann_integrable gauss a b.
  Proof. exact (continuity_implies_RiemannInt gauss a b ab (fun x _ _ => continuity_gauss x)). Qed.

  Lemma gauss_G_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    (T : R) (hT : 0 ≤ T) : 0 ≤ gauss_G T.
  Proof.
    unfold gauss_G. rewrite (primitive_le gauss continuity_gauss 0 T hT (gauss_integrable 0 T hT)).
    refine (Rle_rewrite_l _ (fst (RiemannInt_bounds gauss 0 T 0 1 (gauss_integrable 0 T hT)
              (fun y _ _ => Rlt_le_incl _ _ (exp_pos _)) (fun y _ _ => _)))).
    - cring_paths.
    - refine (Rle_rewrite_r exp_0 (exp_le _ _ _)).
      exact (Rle_rewrite_r Ropp_0 (Ropp_le_contravar _ _ (Rle_0_sqr y))).
  Qed.

  (** * 3. The limit of [G] *)

  Definition gauss_half `{lem : ExcludedMiddle} `{ua : Univalence} : R := sqrt pi / 2.

  Example gauss_half_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
    : gauss_half = sqrt pi / 2 := idpath.

  Lemma gauss_half_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < gauss_half.
  Proof. exact (Rdiv_pos _ _ (sqrt_lt_pos _ pi_pos) Rlt_0_2). Qed.

  Lemma gauss_half_sq `{lem : ExcludedMiddle} `{ua : Univalence} : gauss_half * gauss_half = pi / 4.
  Proof.
    refine (_ @ ap (fun w => w / 4) (sqrt_sqrt pi (Rlt_le_incl _ _ pi_pos))).
    unfold gauss_half. pose proof Rlt_0_2 as p2. pose proof (Rplus_lt_0_compat _ _ Rlt_0_1 (Rplus_lt_0_compat _ _ Rlt_0_1 p2)) as p4.
    cfield_paths; repeat split; apply Rlt_neq; assumption.
  Qed.

  Lemma dist_sq_bound `{lem : ExcludedMiddle} `{ua : Univalence} (g s : R) (hg : 0 ≤ g) (hs : 0 < s)
    : s * Rdist g s ≤ Rdist (g * g) (s * s).
  Proof.
    assert (e : g * g - s * s = (g + s) * (g - s)) by cring_paths.
    unfold Rdist. rewrite e.
    rewrite Rabs_mult, (Rabs_pos_eq (g + s) (Rle_trans _ _ _ (Rlt_le_incl _ _ hs)
                                                (Rle_rewrite_r (Rplus_comm _ _) (Rle_plus_nonneg s g hg)))).
    exact (Rmult_le_compat_r _ _ _ (Rabs_pos _) (Rle_rewrite_r (Rplus_comm _ _) (Rle_plus_nonneg s g hg))).
  Qed.

  Lemma exp_sqr_small `{lem : ExcludedMiddle} `{ua : Univalence}
    (d T : R) (hd : 0 < d) (hT : Rmax 1 (/ d) ≤ T) : exp (- (T * T)) < d.
  Proof.
    pose proof (Rle_trans _ _ _ (Rmax_l _ _) hT) as T1.
    refine (Rle_lt_trans _ _ _ (exp_le _ _ (Ropp_le_contravar _ _ _)) (exp_decay_small 1 d T Rlt_0_1 hd _)).
    - refine (Rle_rewrite_l (Rmult_comm T 1) (Rmult_le_compat_l _ _ _ _ T1)).
      exact (Rle_trans _ _ _ (Rlt_le_incl _ _ Rlt_0_1) T1).
    - refine (Rle_rewrite_l _ (Rle_trans _ _ _ (Rmax_r _ _) hT)).
      pose proof Rlt_0_1 as p1. cfield_paths; repeat split; apply Rlt_neq; assumption.
  Qed.

  Lemma gauss_G_limit `{lem : ExcludedMiddle} `{ua : Univalence} (eps : R) (he : 0 < eps)
    : {B : R & forall T, B ≤ T -> Rdist (gauss_G T) gauss_half < eps}.
  Proof.
    pose proof gauss_half_pos as hs. pose proof (Rmult_lt_0_compat _ _ hs he) as hd.
    exists (Rmax 1 (/ (gauss_half * eps))). intros T hT.
    pose proof (Rle_trans _ _ _ (Rlt_le_incl _ _ Rlt_0_1) (Rle_trans _ _ _ (Rmax_l _ _) hT)) as T0.
    apply (Rmult_lt_reg_l _ _ _ hs).
    refine (Rle_lt_trans _ _ _ (dist_sq_bound _ _ (gauss_G_nonneg T T0) hs) _).
    assert (e : gauss_G T * gauss_G T = pi / 4 - gauss_B T).
    { refine (_ @ ap (fun w => w - gauss_B T) (gauss_sum_const T)). unfold gauss_sum. cring_paths. }
    destruct (gauss_B_bounds T) as [b0 b1].
    unfold Rdist. rewrite e, gauss_half_sq.
    assert (e' : pi / 4 - gauss_B T - pi / 4 = - gauss_B T) by cring_paths.
    rewrite e'.
    rewrite Rabs_Ropp, (Rabs_pos_eq _ b0).
    exact (Rle_lt_trans _ _ _ b1 (exp_sqr_small _ T hd hT)).
  Qed.

  (** * 4. The integral over the half-lines and the line *)

  Theorem improper_gauss_from `{lem : ExcludedMiddle} `{ua : Univalence}
    : is_improper_from gauss 0 gauss_half.
  Proof.
    refine (fun b hb => gauss_integrable 0 b hb, fun eps he => tr _).
    destruct (gauss_G_limit eps he) as [B hB]. exists B. intros b pr hb.
    pose proof (integrable_le _ _ _ pr) as b0.
    rewrite <- (primitive_le gauss continuity_gauss 0 b b0 pr). exact (hB b hb).
  Qed.

  Lemma RiemannInt_gauss_neg `{lem : ExcludedMiddle} `{ua : Univalence}
    (A : R) (hA : A ≤ 0) (pr : Riemann_integrable gauss A 0)
    : RiemannInt gauss A 0 pr = gauss_G (- A).
  Proof.
    pose proof (Ropp_0_le A hA) as hA'.
    pose (q := continuity_implies_RiemannInt (fun x => gauss (- x) * neg 1) 0 (- A) hA'
                 (fun x _ _ => continuity_pt_mult _ _ x
                    (continuity_pt_comp _ gauss x (continuity_pt_opp _ x (continuity_pt_id x))
                       (continuity_gauss _))
                    (continuity_pt_const _ x))).
    pose proof (RiemannInt_substitution gauss continuity_gauss (fun x => - x) (fun _ => neg 1) 0 _
                  (fun s _ _ => derivable_pt_lim_opp _ s _ (derivable_pt_lim_id s)) q) as e1.
    pose (q2 := Riemann_integrable_scal (neg 1) gauss 0 (- A) (gauss_integrable 0 (- A) hA')).
    assert (ev : forall x, gauss (- x) * neg 1 = neg 1 * gauss x).
    { intro x. unfold gauss. refine (ap (fun w => exp w * _) _ @ Rmult_comm _ _). cring_paths. }
    rewrite (RiemannInt_ext _ _ 0 (- A) q q2 ev) in e1.
    rewrite (RiemannInt_scal _ _ 0 (- A) (gauss_integrable 0 (- A) hA') q2) in e1.
    rewrite <- (primitive_le gauss continuity_gauss 0 (- A) hA') in e1.
    rewrite (ap011 (primitive gauss continuity_gauss) (Ropp_0 : - 0 = 0) (Ropp_involutive A)) in e1.
    rewrite <- (primitive_increment gauss continuity_gauss 0 A 0 hA pr), primitive_a.
    rewrite <- e1. unfold gauss_G. cring_paths.
  Qed.

  Theorem improper_gauss_to `{lem : ExcludedMiddle} `{ua : Univalence}
    : is_improper_to gauss 0 gauss_half.
  Proof.
    refine (fun A hA => gauss_integrable A 0 hA, fun eps he => tr _).
    destruct (gauss_G_limit eps he) as [B hB]. exists (- B). intros A pr hA.
    rewrite (RiemannInt_gauss_neg A (integrable_le _ _ _ pr) pr).
    exact (hB (- A) (Rle_rewrite_l (Ropp_involutive B) (Ropp_le_contravar _ _ hA))).
  Qed.

  Theorem gaussian_integral `{lem : ExcludedMiddle} `{ua : Univalence}
    : is_improper gauss (sqrt pi).
  Proof.
    refine (transport (is_improper gauss) _ (improper_of_halves gauss 0 _ _ improper_gauss_to
                                              improper_gauss_from)).
    unfold gauss_half. cfield_paths. exact (Rlt_neq _ Rlt_0_2).
  Qed.

End Gaussian.
