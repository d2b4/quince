(** The Fourier transform of an integrable [f : R -> C] is uniformly continuous and tends to zero
    at infinity. For the first, [|e^{−2πisx} − e^{−2πitx}|] is at most [2], and at most
    [4 π |s − t| |x|], so a window catches all of [|f|] but a small tail
    ([fourier_transform_uniform]). For the second, translating by [1/(2t)] flips the sign of the
    character, so [2 f̂(t)] is the transform of [f − f(· − 1/(2t))], which is small in [L¹] by the
    continuity of translation ([riemann_lebesgue_line]).

    Original. The statements are Axler, *Measure, Integration & Real Analysis* (Springer GTM 282,
    2020; author's PDF dated 12 June 2026), 11.49, read in the extracted text; his decay proof
    goes through step functions, and this one is not his.

    Contents:
    1. Windows
    2. Differences of characters
    3. Uniform continuity
    4. The Riemann–Lebesgue lemma

    Layer: Fourier.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist MinMax
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import CRingTactic.
From Quince.Analysis Require Import Sequences TrigSeries TrigBounds Tan Pi Complex ComplexModulus.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  Integrable IntegralLinear LebesgueBorel LebesgueIntervals IndicatorReal IntegrableSets
  LpIntegrable TranslateContinuous DominatedConvergence ComplexIntegral.
From Quince.Fourier Require Import CircleWindow Transform.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Decay.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** * 1. Windows *)

  Global Instance integrable_window (g : R -> R) `{!IsIntegrable lebesgue g} (a c : R)
    : IsIntegrable lebesgue (fun x => g x * rind (ico a c) x)
    := integrable_mult_rind lebesgue g (ico a c) (measurable_ico a c).

  Lemma integral_window_cv (g : R -> R) `{!IsIntegrable lebesgue g}
    : Un_cv (fun n => integral lebesgue (fun x => g x * rind (ico (- INR n) (INR n)) x))
        (integral lebesgue g).
  Proof.
    pose proof (integrable_abs lebesgue g) as ia.
    refine (dominated_convergence lebesgue
              (fun n x => g x * rind (ico (- INR n) (INR n)) x)
              (fun n => integrable_measurable lebesgue) g _ (fun x => Rabs (g x)) _).
    - intros x eps he.
      refine (Trunc_functor _ _ (archimedes (Rabs x))). intros [N hN].
      exists N. intros n hn.
      pose proof (INR_le _ _ hn) as l.
      pose proof (Rle_abs x) as a.
      pose proof (Rle_abs (- x)) as b. rewrite Rabs_Ropp in b.
      rewrite rind_ico_in by linarith.
      assert (e : g x * 1 = g x) by ring_paths.
      rewrite e. unfold Rdist.
      assert (z : g x - g x = 0) by ring_paths.
      rewrite z, Rabs_R0. exact he.
    - intros n x.
      rewrite Rabs_mult.
      pose proof (rind_abs (ico (- INR n) (INR n)) x) as r.
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (g x)) r) as q.
      refine (Rle_trans _ _ _ q _).
      rewrite Rmult_1_r. exact (Rle_refl _).
  Qed.

  (** * 2. Differences of characters *)

  Lemma Cmod_char_diff_two (s t x : R)
    : Cmod (fourier_char s x - fourier_char t x) ≤ 2.
  Proof.
    pose proof (Cmod_triangle (fourier_char s x) (- fourier_char t x)) as q.
    rewrite Cmod_neg, !Cmod_fourier_char in q.
    refine (Rle_trans _ _ _ q _).
    pose proof Rlt_0_1. linarith.
  Qed.

  Lemma Cmod_char_diff_scale (s t x : R)
    : Cmod (fourier_char s x - fourier_char t x) ≤ 4 * pi * (Rabs (s - t) * Rabs x).
  Proof.
    pose (a := 2 * pi * (s * x)).
    pose (b := 2 * pi * (t * x)).
    assert (e : Rabs (a - b) = 2 * pi * (Rabs (s - t) * Rabs x)).
    { assert (f : a - b = 2 * pi * ((s - t) * x)) by (unfold a, b; ring_paths).
      rewrite f, Rabs_mult, (Rabs_mult (s - t) x), (Rabs_pos_eq (2 * pi)); [reflexivity |].
      exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 pi_pos)). }
    refine (Rle_trans _ _ _ (Cmod_le_parts _) _).
    rewrite !fourier_char_parts. cbn.
    pose proof (cos_lipschitz a b) as c.
    pose proof (sin_lipschitz b a) as d.
    rewrite (Rabs_minus_sym b a) in d.
    assert (g : - sin (2 * pi * (s * x)) + - - sin (2 * pi * (t * x)) = sin b - sin a).
    { unfold a, b. ring_paths. }
    rewrite g. fold a b.
    rewrite e in c, d.
    assert (h : 4 * pi * (Rabs (s - t) * Rabs x)
                = 2 * pi * (Rabs (s - t) * Rabs x) + 2 * pi * (Rabs (s - t) * Rabs x))
      by ring_paths.
    rewrite h. exact (Rplus_le_compat _ _ _ _ c d).
  Qed.

  (** * 3. Uniform continuity *)

  (** The pointwise bound: inside the window by the scale, outside it by [2]. *)
  Local Lemma char_diff_window (s t M x : R) (hM : 0 ≤ M) (z : C)
    : Cmod (z * (fourier_char s x - fourier_char t x))
      ≤ 2 * (Cmod z - Cmod z * rind (ico (- M) M) x)
        + 4 * pi * (Rabs (s - t) * M) * Cmod z.
  Proof.
    pose proof (Cmod_nonneg z) as nz.
    pose proof pi_pos as pp.
    assert (nc : 0 ≤ 4 * pi * (Rabs (s - t) * M)).
    { refine (Rmult_le_pos _ _ (Rmult_le_pos _ _ _ (Rlt_le_incl _ _ pp))
                (Rmult_le_pos _ _ (Rabs_pos _) hM)).
      pose proof Rlt_0_2. linarith. }
    rewrite Cmod_mult.
    assert (off : forall (r v : R), rind (ico (- M) M) x = 0 -> v ≤ 2 -> 0 ≤ r -> Cmod z * v
                  ≤ 2 * (Cmod z - Cmod z * rind (ico (- M) M) x) + r * Cmod z).
    { intros r v e hv hr. rewrite e.
      pose proof (Rmult_le_compat_l _ _ _ nz hv) as a.
      pose proof (Rmult_le_pos _ _ hr nz) as b.
      assert (w : 2 * (Cmod z - Cmod z * 0) + r * Cmod z = Cmod z * 2 + r * Cmod z)
        by ring_paths.
      rewrite w. linarith. }
    destruct (Rle_lt_dec (- M) x) as [lo | lo]; cycle 1.
    { exact (off _ _ (rind_ico_lt _ _ _ lo) (Cmod_char_diff_two s t x) nc). }
    destruct (Rle_lt_dec M x) as [hi | hi].
    { exact (off _ _ (rind_ico_ge _ _ _ hi) (Cmod_char_diff_two s t x) nc). }
    rewrite (rind_ico_in _ _ _ lo hi).
    assert (w : 2 * (Cmod z - Cmod z * 1) + 4 * pi * (Rabs (s - t) * M) * Cmod z
                = Cmod z * (4 * pi * (Rabs (s - t) * M))) by ring_paths.
    rewrite w.
    refine (Rmult_le_compat_l _ _ _ nz (Rle_trans _ _ _ (Cmod_char_diff_scale s t x) _)).
    refine (Rmult_le_compat_l _ _ _ _ (Rmult_le_compat_l _ _ _ (Rabs_pos _) _)).
    - pose proof Rlt_0_2. refine (Rmult_le_pos _ _ _ (Rlt_le_incl _ _ pp)). linarith.
    - exact (Rabs_le _ _ lo (Rlt_le_incl _ _ hi)).
  Qed.

  Theorem fourier_transform_uniform (f : R -> C) `{!IsCIntegrable lebesgue f} (eps : R)
    (he : 0 < eps)
    : merely {d : R & prod (0 < d) (forall s t, Rabs (s - t) < d
        -> Cmod (fourier_transform f s - fourier_transform f t) < eps)}.
  Proof.
    pose (G := fun x => Cmod (f x)).
    pose proof (integrable_Cmod lebesgue f : IsIntegrable lebesgue G) as iG.
    pose (I := integral lebesgue G).
    assert (nI : 0 ≤ I) by exact (integral_nonneg lebesgue G (fun x => Cmod_nonneg _)).
    assert (he4 : 0 < eps / 4).
    { refine (Rdiv_pos _ _ he _). pose proof Rlt_0_2. linarith. }
    refine (Trunc_functor _ _ (integral_window_cv G (eps / 4) he4)). intros [N hN].
    pose proof (hN N (leq_refl N)) as near. cbn beta in near.
    pose (M := INR N).
    assert (nM : 0 ≤ M) by exact (INR_nonneg N).
    pose (J := integral lebesgue (fun x => G x * rind (ico (- M) M) x)).
    pose (K := 4 * pi * (M * I) + 1).
    assert (pK : 0 < K).
    { pose proof pi_pos as pp. pose proof Rlt_0_2. pose proof Rlt_0_1.
      assert (0 ≤ 4 * pi * (M * I)).
      { refine (Rmult_le_pos _ _ _ (Rmult_le_pos _ _ nM nI)).
        refine (Rmult_le_pos _ _ _ (Rlt_le_incl _ _ pp)). linarith. }
      unfold K. linarith. }
    assert (pd : 0 < eps / (2 * K)).
    { exact (Rdiv_pos _ _ he (Rmult_lt_0_compat _ _ Rlt_0_2 pK)). }
    exists (eps / (2 * K)). split; [exact pd |].
    intros s t hd.
    unfold fourier_transform.
    rewrite <- (Cintegral_minus lebesgue (fun x => f x * fourier_char s x)
                  (fun x => f x * fourier_char t x)).
    pose proof (cintegrable_plus lebesgue (fun x => f x * fourier_char s x)
                  (fun x => - (f x * fourier_char t x))) as id.
    refine (Rle_lt_trans _ _ _ (Cmod_Cintegral_le lebesgue _) _).
    pose (c := 4 * pi * (Rabs (s - t) * M)).
    pose proof (integrable_scal lebesgue 2 (fun x => G x - G x * rind (ico (- M) M) x)) as i1.
    pose proof (integrable_scal lebesgue c G) as i2.
    pose proof (integrable_Cmod lebesgue _ (IsCIntegrable0 := id)) as i3.
    refine (Rle_lt_trans _ _ _ (integral_mono lebesgue _
              (fun x => 2 * (G x - G x * rind (ico (- M) M) x) + c * G x) _
              (IsIntegrable0 := i3)) _).
    - intros x.
      assert (e : f x * fourier_char s x - f x * fourier_char t x
                  = f x * (fourier_char s x - fourier_char t x)) by cring_paths.
      cbn beta. rewrite e.
      exact (char_diff_window s t M x nM (f x)).
    - rewrite (integral_plus lebesgue _ _), (integral_scal lebesgue 2 _),
        (integral_minus lebesgue G _), (integral_scal lebesgue c G).
      change (integral lebesgue G) with I.
      change (integral lebesgue (fun x => G x * rind (ico (- M) M) x)) with J.
      assert (a : c * I ≤ Rabs (s - t) * K).
      { assert (w : Rabs (s - t) * K = c * I + Rabs (s - t)) by (unfold c, K; ring_paths).
        rewrite w. pose proof (Rabs_pos (s - t)). linarith. }
      assert (b : Rabs (s - t) * K < eps / 2).
      { pose proof (Rmult_lt_compat_r _ _ _ pK hd) as q.
        assert (w : eps / (2 * K) * K = eps / 2).
        { clearbody K. field_paths.
          split; [exact (Rlt_Req_neq' _ Rlt_0_2) | exact (Rlt_Req_neq' _ pK)]. }
        rewrite w in q. exact q. }
      assert (n : I - J < eps / 4).
      { unfold Rdist in near.
        pose proof (snd (Rabs_def2 _ _ near)) as q.
        change (- (eps / 4) < J - I) in q.
        linarith. }
      assert (w : eps = 2 * (eps / 4) + eps / 2).
      { field_paths.
        split; [exact (Rlt_Req_neq' _ Rlt_0_2)
               | exact (Rlt_Req_neq' _ (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2))]. }
      linarith.
  Qed.

  (** * 4. The Riemann–Lebesgue lemma *)

  (** With [h = 1/(2t)], the character at [h] is [-1]. *)
  Local Lemma fourier_char_half (t : R) (nt : t <> 0) : fourier_char t (/ (2 * t)) = - 1.
  Proof.
    rewrite fourier_char_parts.
    assert (e : 2 * pi * (t * / (2 * t)) = pi).
    { field_paths.
      split; first [exact (Rlt_Req_neq' _ Rlt_0_2) | intro q; destruct (nt (Req_paths _ _ q))]. }
    rewrite e, cos_pi, sin_pi.
    apply path_C; cbn; ring_paths.
  Qed.

  Local Lemma half_small (d t : R) (pd : 0 < d) (ht : / d ≤ Rabs t) : Rabs (/ (2 * t)) < d.
  Proof.
    pose proof (Rlt_le_trans _ _ _ (Rinv_pos _ pd) ht) as pt.
    assert (nt : t <> 0).
    { intros e. rewrite e, Rabs_R0 in pt. exact (Rlt_irrefl _ pt). }
    assert (e : Rabs (/ (2 * t)) * (2 * Rabs t) = 1).
    { assert (r : Rabs (2 * t) = 2 * Rabs t).
      { rewrite Rabs_mult, (Rabs_pos_eq 2 (Rlt_le_incl _ _ Rlt_0_2)). reflexivity. }
      rewrite <- r, <- Rabs_mult.
      assert (w : / (2 * t) * (2 * t) = 1).
      { field_paths.
        split; first [exact (Rlt_Req_neq' _ Rlt_0_2) | intro q; destruct (nt (Req_paths _ _ q))]. }
      rewrite w. exact Rabs_R1. }
    assert (l : 1 ≤ d * Rabs t).
    { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pd) ht) as q.
      assert (w : d * / d = 1).
      { field_paths. exact (Rlt_Req_neq' _ pd). }
      rewrite w in q. exact q. }
    destruct (Rle_lt_dec d (Rabs (/ (2 * t)))) as [a | a]; [| exact a].
    pose proof (Rmult_le_compat_r _ _ _
                  (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 pt)) a) as q.
    rewrite e in q.
    assert (w : d * (2 * Rabs t) = 2 * (d * Rabs t)) by ring_paths.
    rewrite w in q. pose proof Rlt_0_1. linarith.
  Qed.

  (** The transform at [t] is half that of [f − f(· − 1/(2t))]. *)
  Local Lemma two_transform (f : R -> C) `{!IsCIntegrable lebesgue f} (t : R) (nt : t <> 0)
    : 2 * Cmod (fourier_transform f t)
      = Cmod (fourier_transform (fun x => f x - f (x - / (2 * t))) t).
  Proof.
    rewrite (fourier_transform_minus f (fun x => f (x - / (2 * t))) t),
      (fourier_translate f (/ (2 * t)) t), (fourier_char_half t nt).
    assert (e : fourier_transform f t - - 1 * fourier_transform f t
                = C_of_R 2 * fourier_transform f t).
    { apply path_C; cbn; ring_paths. }
    rewrite e, Cmod_mult, Cmod_C_of_R, (Rabs_pos_eq 2 (Rlt_le_incl _ _ Rlt_0_2)).
    reflexivity.
  Qed.

  Theorem riemann_lebesgue_line (f : R -> C) `{!IsCIntegrable lebesgue f} (eps : R) (he : 0 < eps)
    : merely {M : R & forall t, M ≤ Rabs t -> Cmod (fourier_transform f t) < eps}.
  Proof.
    pose proof (islp_one_of_integrable lebesgue (fun x => Re (f x))) as lr.
    pose proof (islp_one_of_integrable lebesgue (fun x => Im (f x))) as li.
    refine (Trunc_rec _ (lp_translate_small 1 (Rle_refl _) (fun x => Re (f x)) eps he)).
    intros [d1 [p1 h1]].
    refine (Trunc_functor _ _ (lp_translate_small 1 (Rle_refl _) (fun x => Im (f x)) eps he)).
    intros [d2 [p2 h2]].
    pose proof (Rmin_pos _ _ p1 p2) as pd.
    exists (/ Rmin d1 d2). intros t ht.
    pose proof (half_small _ t pd ht) as hh.
    pose proof (Rlt_le_trans _ _ _ (Rinv_pos _ pd) ht) as pt.
    assert (nt : t <> 0).
    { intros e. rewrite e, Rabs_R0 in pt. exact (Rlt_irrefl _ pt). }
    pose (h := / (2 * t)).
    pose proof (h1 h (Rlt_le_trans _ _ _ hh (Rmin_l _ _))) as hr.
    pose proof (h2 h (Rlt_le_trans _ _ _ hh (Rmin_r _ _))) as hi.
    rewrite (lp_norm_one lebesgue _) in hr.
    rewrite (lp_norm_one lebesgue _) in hi.
    pose proof (two_transform f t nt) as tw.
    pose (g := fun x => f x - f (x - h)).
    pose proof (cintegrable_plus lebesgue f (fun x => - f (x - h))) as ig.
    pose proof (fourier_transform_bound (IsCIntegrable0 := ig) g t) as bd.
    pose proof (integrable_abs lebesgue (fun x => Re (g x))) as ia.
    pose proof (integrable_abs lebesgue (fun x => Im (g x))) as ib.
    pose proof (integrable_Cmod lebesgue g (IsCIntegrable0 := ig)) as ic.
    pose proof (integral_mono lebesgue (fun x => Cmod (g x))
                  (fun x => Rabs (Re (g x)) + Rabs (Im (g x)))
                  (fun x => Cmod_le_parts (g x))) as mo.
    rewrite (integral_plus lebesgue (fun x => Rabs (Re (g x))) (fun x => Rabs (Im (g x)))) in mo.
    change (integral lebesgue (fun x => Rabs (Re (g x))) < eps) in hr.
    change (integral lebesgue (fun x => Rabs (Im (g x))) < eps) in hi.
    change (2 * Cmod (fourier_transform f t) = Cmod (fourier_transform g t)) in tw.
    linarith.
  Qed.

End Decay.
