(** Plancherel's theorem on [L¹ ∩ L²] ([plancherel]): if [f] is integrable and its two parts are in
    [L²], then so are the two parts of [f̂] ([plancherel_re], [plancherel_im]), and
    [∫ |f̂|² = ∫ |f|²].

    With [G] the Gaussian and [K_e] its dilation, [fourier_multiplication] at
    [φ(t) = G(e t) conj f̂(t)], together with [fourier_gauss_damped], gives
    [∫ |f̂(t)|² G(e t) dt = ∫ f(x) conj (f ∗ K_e)(x) dx] (Fourier/PlancherelDamped's
    [plancherel_damped]). As [e → 0] the right side tends to [∫ |f|²] (GaussL2's [pairing_cv]), and
    the left side increases, so [|f̂|²] is integrable with that integral
    ([fourier_norm_integrable]).

    Original, following Axler, *Measure, Integration & Real Analysis* (Springer GTM 282, 2020;
    author's PDF dated 12 June 2026), 11.82 (p. 375), for the statement. His proof treats the case
    [f̂ ∈ L¹] by inversion and then smooths by the Poisson kernel; this one smooths by the Gaussian
    at once and needs no case.

    Contents:
    1. The increasing limit
    2. Plancherel's theorem
    3. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra Continuity Exp Pi Complex ComplexModulus.
From Quince.Measure Require Import MeasurableMap Borel ExtendedReal ExtendedArith ExtendedSeries
  Measure MeasurableReal Integral Integrable IntegralLinear IncreasingLimit LpIntegrable L2Inner
  LebesgueBorel IntegralDilate ComplexIntegral ShearedPlane.
From Quince.Fourier Require Import Transform Gaussian GaussKernel GaussApprox GaussL2
  PlancherelDamped PlancherelLimit Inversion.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Plancherel.

  Local Notation en n := (/ INR (S n)).

  Local Notation cl ch := (choice_lift (ch := ch)).
  Local Notation lm i ch := (integrable_measurable lebesgue
    (IsIntegrable := integrable_lift _ i (HasTrChoice0 := cl ch))).

  (** * 1. The increasing limit *)

  (** The damping by [G(t / (n + 1))] increases with [n]. *)
  Local Lemma gaussian_damp_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (t : R)
    : gaussian (en n * t) ≤ gaussian (en (S n) * t).
  Proof.
    pose proof (Rinv_pos _ (INR_S_pos (S n))) as p1.
    pose proof (Rinv_le_contravar _ _ (INR_S_pos n)
                  (INR_le (S n) (S (S n)) (Nat.Core.leq_succ_r (Nat.Core.leq_refl _)))) as l.
    pose proof (Rlt_le_incl _ _ p1) as p2.
    pose proof (Rle_trans _ _ _ p2 l) as p3.
    assert (e1 : en n * en n * (t * t) = en n * t * (en n * t)) by cring_paths.
    assert (e2 : en (S n) * en (S n) * (t * t) = en (S n) * t * (en (S n) * t)) by cring_paths.
    apply exp_le, Ropp_le_contravar, (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pi_pos)).
    rewrite <- e1, <- e2.
    refine (Rmult_le_compat_r _ _ _ (Rle_0_sqr t) _).
    exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ p2 l) (Rmult_le_compat_r _ _ _ p3 l)).
  Qed.

  (** A bounded non-negative function whose damped integrals converge is integrable, with the limit
      as its integral. *)
  Local Lemma damped_increasing_limit `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (N : R -> R) (mN : IsMeasurableMap N)
    (ng : forall t, 0 ≤ N t) (B : R) (hB : forall t, N t ≤ B) (l : R)
    (cl : Un_cv (fun n => integral lebesgue (fun t => N t * gaussian (en n * t))) l)
    : IsIntegrable lebesgue N * (integral lebesgue N = l).
  Proof.
    assert (iu : forall n, IsIntegrable lebesgue (fun t => N t * gaussian (en n * t))).
    { intros n.
      pose proof (integrable_dilate (en n) (Rlt_neq _ (Rinv_pos _ (INR_S_pos n))) gaussian) as i.
      pose proof (integrable_scal lebesgue B _ (IsIntegrable0 := i)) as j.
      pose proof (integrable_measurable lebesgue (f := fun t => gaussian (en n * t))) as mg.
      refine (integrable_dominated lebesgue _ (fun t => B * gaussian (en n * t))
                (IsMeasurableMap0 := measurable_real_mult N _) (fun t => _)).
      pose proof (Rlt_le_incl _ _ (gaussian_pos (en n * t))) as gp.
      rewrite (Rabs_pos_eq _ (Rmult_le_pos _ _ (ng t) gp)),
        (Rabs_pos_eq _ (Rmult_le_pos _ _ (Rle_trans _ _ _ (ng t) (hB t)) gp)).
      exact (Rmult_le_compat_r _ _ _ gp (hB t)). }
    assert (ce : forall t, Un_cv (fun n => N t * gaussian (en n * t)) (N t)).
    { intros t.
      pose proof (CV_mult _ _ _ _ (Un_cv_const (N t)) (gaussian_damp_cv t)) as c.
      assert (q : N t * 1 = N t) by cring_paths.
      rewrite q in c. exact c. }
    pose proof (lintegral_increasing_cv lebesgue _ N l iu
                  (fun n t => Rmult_le_pos _ _ (ng t) (Rlt_le_incl _ _ (gaussian_pos _)))
                  (fun n t => Rmult_le_compat_l _ _ _ (ng t) (gaussian_damp_le n t)) ce cl) as e.
    assert (iN : IsIntegrable lebesgue N).
    { refine (integrable_of_parts lebesgue N _ _).
      - rewrite e. exact (of_real_ne_infty _).
      - assert (z : lintegral lebesgue (fun t => of_real (- N t)) = 0).
        { refine (_ @ lintegral_zero lebesgue).
          apply ap, path_forall. intros t. apply of_real_nonpos.
          pose proof (Ropp_le_contravar _ _ (ng t)) as np.
          rewrite Ropp_0 in np. exact np. }
        rewrite z, <- of_real_zero. exact (of_real_ne_infty _). }
    exact (iN, UL_sequence _ _ _ (damped_cv N) cl).
  Qed.

  (** * 2. Plancherel's theorem *)

  Local Lemma measurable_fourier_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (f : R -> C) `{!IsCIntegrable lebesgue f}
    : IsMeasurableMap (fun t => C_norm_sq (fourier_transform f t)).
  Proof.
    pose proof (measurable_fourier_re f) as mr.
    pose proof (measurable_fourier_im f) as mi.
    pose proof (measurable_real_mult _ _ (IsMeasurableMap0 := mr) (IsMeasurableMap1 := mr)) as a.
    pose proof (measurable_real_mult _ _ (IsMeasurableMap0 := mi) (IsMeasurableMap1 := mi)) as b.
    exact (measurable_real_plus _ _ (IsMeasurableMap0 := a) (IsMeasurableMap1 := b)).
  Qed.

  Local Lemma fourier_norm_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (f : R -> C) `{!IsCIntegrable lebesgue f}
    (t : R)
    : C_norm_sq (fourier_transform f t)
      ≤ integral lebesgue (fun x => Cmod (f x)) * integral lebesgue (fun x => Cmod (f x)).
  Proof.
    pose proof (fourier_transform_bound f t) as b.
    pose proof (Cmod_nonneg (fourier_transform f t)) as p.
    rewrite <- Cmod_sq.
    exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ p b)
             (Rmult_le_compat_r _ _ _ (Rle_trans _ _ _ p b) b)).
  Qed.

  (** [|f̂|²] is integrable, with the integral of [|f|²] split in parts. *)
  Theorem fourier_norm_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (f : R -> C)
    `{I : !IsCIntegrable lebesgue f}
    `{r : !IsLp lebesgue 2 (fun x => Re (f x))} `{i : !IsLp lebesgue 2 (fun x => Im (f x))}
    : IsIntegrable lebesgue (fun t => C_norm_sq (fourier_transform f t))
      * (integral lebesgue (fun t => C_norm_sq (fourier_transform f t))
         = integral lebesgue (fun x => Re (f x) * Re (f x))
           + integral lebesgue (fun x => Im (f x) * Im (f x))).
  Proof.
    exact (damped_increasing_limit (HasTrChoice0 := cl ch) _
             (measurable_fourier_norm (HasTrChoice0 := cl ch) f
                (IsCIntegrable0 := cintegrable_lift f I (HasTrChoice0 := cl ch)))
             (fun t => C_norm_sq_nonneg _) _
             (fourier_norm_bound (HasTrChoice0 := cl ch) f
                (IsCIntegrable0 := cintegrable_lift f I (HasTrChoice0 := cl ch))) _
             (plancherel_damped_cv (ch := ch) f (I := I) (r := r) (i := i))).
  Qed.

  (** The two parts of [f̂] are in [L²]. *)
  Local Lemma islp_part_of_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (N p : R -> R)
    (iN : IsIntegrable lebesgue N) (mp : IsMeasurableMap p) (q : R -> R)
    (e : forall t, N t = p t * p t + q t * q t)
    : IsLp lebesgue 2 p.
  Proof.
    pose proof (measurable_real_mult p p (IsMeasurableMap0 := mp) (IsMeasurableMap1 := mp)) as m.
    refine (islp_two_of_square lebesgue p (IsIntegrable0 := integrable_dominated lebesgue _ N
              (IsMeasurableMap0 := m) (IsIntegrable0 := iN) (fun t => _))).
    pose proof (Rle_plus_nonneg (p t * p t) _ (Rle_0_sqr (q t))) as l.
    rewrite (Rabs_pos_eq _ (Rle_0_sqr (p t))), e,
      (Rabs_pos_eq _ (Rle_trans _ _ _ (Rle_0_sqr (p t)) l)).
    exact l.
  Qed.

  Theorem plancherel_re `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (f : R -> C)
    `{I : !IsCIntegrable lebesgue f}
    `{r : !IsLp lebesgue 2 (fun x => Re (f x))} `{i : !IsLp lebesgue 2 (fun x => Im (f x))}
    : IsLp lebesgue 2 (fun t => Re (fourier_transform f t)).
  Proof.
    exact (islp_part_of_norm (ch := cl ch) _ _
             (fst (fourier_norm_integrable (ch := ch) f (I := I) (r := r) (i := i)))
             (measurable_fourier_re (HasTrChoice0 := cl ch) f
                (IsCIntegrable0 := cintegrable_lift f I (HasTrChoice0 := cl ch)))
             (fun t => Im (fourier_transform f t)) (fun t => idpath)).
  Qed.

  Theorem plancherel_im `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (f : R -> C)
    `{I : !IsCIntegrable lebesgue f}
    `{r : !IsLp lebesgue 2 (fun x => Re (f x))} `{i : !IsLp lebesgue 2 (fun x => Im (f x))}
    : IsLp lebesgue 2 (fun t => Im (fourier_transform f t)).
  Proof.
    exact (islp_part_of_norm (ch := cl ch) _ _
             (fst (fourier_norm_integrable (ch := ch) f (I := I) (r := r) (i := i)))
             (measurable_fourier_im (HasTrChoice0 := cl ch) f
                (IsCIntegrable0 := cintegrable_lift f I (HasTrChoice0 := cl ch)))
             (fun t => Re (fourier_transform f t))
             (fun t => Rplus_comm _ _)).
  Qed.

  (** Plancherel's theorem on [L¹ ∩ L²]. *)
  Theorem plancherel `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (f : R -> C)
    `{I : !IsCIntegrable lebesgue f}
    `{r : !IsLp lebesgue 2 (fun x => Re (f x))} `{i : !IsLp lebesgue 2 (fun x => Im (f x))}
    : integral lebesgue (fun t => C_norm_sq (fourier_transform f t))
      = integral lebesgue (fun x => C_norm_sq (f x)).
  Proof.
    pose proof (cintegrable_re lebesgue (IsCIntegrable := I)) as ir.
    pose proof (cintegrable_im lebesgue (IsCIntegrable := I)) as ii.
    pose proof (integrable_square_l2 lebesgue (fun x => Re (f x)) (IsLp0 := r)) as sr.
    pose proof (integrable_square_l2 lebesgue (fun x => Im (f x)) (IsLp0 := i)) as si.
    pose proof (integrable_lift _ sr (HasTrChoice0 := cl ch)) as sr'.
    pose proof (integrable_lift _ si (HasTrChoice0 := cl ch)) as si'.
    refine (snd (fourier_norm_integrable (ch := ch) f (I := I) (r := r) (i := i)) @ _
            @ (integral_plus lebesgue _ _ (IsIntegrable0 := sr') (IsIntegrable1 := si'))^).
    exact (ap011 (fun a b => a + b)
             (integral_relevel (HasTrChoice0 := cl ch) _ (lm sr ch)
              @ (integral_relevel (HasTrChoice0 := cl ch) _ (lm sr ch))^)
             (integral_relevel (HasTrChoice0 := cl ch) _ (lm si ch)
              @ (integral_relevel (HasTrChoice0 := cl ch) _ (lm si ch))^)).
  Qed.

  (** * 3. Examples *)

  Example gaussian_damp_le_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : gaussian (en 0 * t) ≤ gaussian (en 1 * t)
    := gaussian_damp_le 0 t.

End Plancherel.
