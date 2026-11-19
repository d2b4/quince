(** The difference of sheared products on the plane: for integrable [h] and [g] on [R], with
    [g ≥ 0], the map [(x, u) ↦ |h (x − e u) g (u) − h x g u|] is integrable on [R × R]
    ([integrable_plane_diff]); the [L¹] modulus of translation [translate_mod] is bounded and
    small near [0]; and with [e_n = 1/(n+1)] the iterated integral
    [∫ g(u) ∫ |h(x − e_n u) − h x| dx du] tends to [0] ([plane_iterated_cv]), by dominated
    convergence over [u].

    These are measure-theoretic steps of the smoothing argument in [Fourier/GaussL1], which
    takes [g] to be the Gaussian; nothing here names a kernel. The shear itself, and the lemmas
    that repeat a fact at another universe level, are in [Measure/ShearedPlane] (split from it
    on 2026-11-15).

    Original, following Axler, *Measure, Integration & Real Analysis* (Springer GTM 282, 2020;
    author's PDF dated 12 June 2026), 11.74.

    Contents:
    1. The difference on the plane
    2. Integrating [x] first

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle Dist.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder.
From Quince.Measure Require Import MeasurableMap Borel ExtendedReal ExtendedArith ExtendedSeries
  MeasurableExtended Measure Integral IntegralAdditive IntegralScaling MeasurableReal Integrable
  IntegralLinear LpIntegrable LebesgueBorel IntegralTranslate IntegralDilate DominatedConvergence
  TranslateContinuous ProductSigma ProductMeasure ProductSigmaFinite Tonelli Fubini LebesgueVec
  LinearChange ComplexFubini ShearedPlane.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.
#[local] Existing Instance ShearedPlane.ismeasure_prod_lebesgue.

Section ShearedPlaneLimit.

  Local Notation en n := (/ INR (S n)).

  (** * 1. The difference on the plane *)

  Lemma integrable_plane_diff `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (h g : R -> R) `{!IsIntegrable lebesgue h}
    `{!IsIntegrable lebesgue g} (ng : forall u, 0 ≤ g u) (e : R)
    : IsIntegrable (prod_measure lebesgue lebesgue)
        (fun p : R * R => Rabs (h (fst p - e * snd p) * g (snd p) - h (fst p) * g (snd p))).
  Proof.
    pose proof (integrable_sheared_gen h g ng e  ) as i1.
    pose proof (integrable_prod_mult lebesgue lebesgue exhaustion_lebesgue h g
      (IsIntegrable0 := integrable_lift h IsIntegrable0) ) as i2.
    pose proof (integrable_opp (prod_measure lebesgue lebesgue)
                  (fun p : R * R => h (fst p) * g (snd p))) as i3.
    pose proof (integrable_plus (prod_measure lebesgue lebesgue)
                  (fun p : R * R => h (fst p - e * snd p) * g (snd p))
                  (fun p : R * R => - (h (fst p) * g (snd p)))
                  (IsIntegrable0 := i1) (IsIntegrable1 := i3)) as i4.
    exact (integrable_abs (prod_measure lebesgue lebesgue) _ (IsIntegrable0 := i4)).
  Qed.

  (** The modulus of continuity of translation in [L¹]. *)
  Definition translate_mod `{lem : ExcludedMiddle} `{ua : Univalence} (h : R -> R) (v : R) : R
    := integral lebesgue (fun x => Rabs (h (x - v) - h x)).

  Example translate_mod_at `{lem : ExcludedMiddle} `{ua : Univalence} (h : R -> R) (v : R)
    : translate_mod h v = integral lebesgue (fun x => Rabs (h (x - v) - h x))
    := idpath.

  Lemma translate_mod_small `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (eps : R)
    (he : 0 < eps)
    : merely {d : R & ((0 < d) * (forall v, Rabs v < d -> translate_mod h v < eps))%type}.
  Proof.
    pose proof (islp_one_of_integrable lebesgue h) as il.
    pose proof (lp_translate_small 1 (Rle_refl 1) h eps he) as k.
    strip_truncations. destruct k as [d [pd kd]].
    refine (tr (d; (pd, fun v l => _))).
    pose proof (kd v l) as t.
    rewrite (lp_norm_one lebesgue _) in t.
    unfold translate_mod.
    assert (q : (fun x => Rabs (h (x - v) - h x)) = fun x => Rabs (h x - h (x - v))).
    { apply path_forall. intros x. exact (Rabs_minus_sym _ _). }
    rewrite q. exact t.
  Qed.

  Lemma translate_mod_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (v : R)
    : translate_mod h v ≤ 2 * integral lebesgue (fun x => Rabs (h x)).
  Proof.
    pose proof (integrable_abs lebesgue h) as ia.
    pose proof (integrable_translate v h) as it.
    pose proof (integrable_abs lebesgue (fun x => h (x - v))) as ib.
    pose proof (integrable_opp lebesgue h) as io.
    pose proof (integrable_plus lebesgue (fun x => h (x - v)) (fun x => - h x)) as id.
    pose proof (integrable_abs lebesgue (fun x => h (x - v) + - h x)) as iA.
    pose proof (integrable_plus lebesgue (fun x => Rabs (h (x - v))) (fun x => Rabs (h x))) as iB.
    unfold translate_mod.
    refine (Rle_trans _ _ _ (integral_mono lebesgue _
              (fun x => Rabs (h (x - v)) + Rabs (h x)) _) _).
    - intros x.
      refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
      rewrite Rabs_Ropp. exact (Rle_refl _).
    - rewrite (integral_plus lebesgue (fun x => Rabs (h (x - v))) (fun x => Rabs (h x))).
      pose proof (integrable_measurable lebesgue (f := fun x => Rabs (h x))) as mA.
      rewrite (integral_translate v (fun x => Rabs (h x))).
      generalize (integral lebesgue (fun x => Rabs (h x))); intro q.
      assert (e : q + q = 2 * q) by cring_paths.
      rewrite e. exact (Rle_refl _).
  Qed.

  (** * 2. Integrating [x] first *)

  Lemma plane_section_x `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (h g : R -> R) `{!IsIntegrable lebesgue h}
    (ng : forall u, 0 ≤ g u) (e u : R)
    : integral lebesgue (fun x => Rabs (h (x - e * u) * g u - h x * g u))
      = g u * translate_mod h (e * u).
  Proof.
    pose proof (integrable_measurable lebesgue (f := h)) as mh.
    pose proof (measurable_translate (e * u)) as mt.
    pose proof (measurable_compose (fun x => x - e * u) h) as m1.
    pose proof (measurable_real_opp h) as m2.
    pose proof (measurable_real_plus (fun x => h (x - e * u)) (fun x => - h x)) as m3.
    pose proof (measurable_real_abs (fun x => h (x - e * u) + - h x)) as m4.
    unfold translate_mod.
    rewrite <- (integral_scal lebesgue (g u) (fun x => Rabs (h (x - e * u) - h x))).
    apply ap, path_forall. intros x.
    assert (q : h (x - e * u) * g u - h x * g u = g u * (h (x - e * u) - h x)) by cring_paths.
    rewrite q, Rabs_mult, (Rabs_pos_eq _ (ng u)). reflexivity.
  Qed.

  Lemma translate_mod_cv `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (u : R)
    : Un_cv (fun n => translate_mod h (en n * u)) 0.
  Proof.
    intros eps pe.
    pose proof (translate_mod_small h eps pe) as k. strip_truncations. destruct k as [d [pd kd]].
    pose proof (Un_cv_inv_INR_mult u d pd) as t. strip_truncations. destruct t as [N t].
    refine (tr (N; fun n p => _)).
    pose proof (t n p) as tn. unfold Rdist in *.
    assert (q : forall a : R, a - 0 = a) by (intros a; cring_paths).
    rewrite q in *.
    rewrite (Rabs_pos_eq (translate_mod h _) (integral_nonneg lebesgue _ (fun x => Rabs_pos _))).
    exact (kd _ tn).
  Qed.

  Local Lemma section_cv `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (h g : R -> R) `{!IsIntegrable lebesgue h}
    (ng : forall u, 0 ≤ g u) (u : R)
    : Un_cv (fun n => integral lebesgue
               (fun x => Rabs (h (x - en n * u) * g u - h x * g u))) 0.
  Proof.
    pose proof (CV_mult _ _ _ _ (Un_cv_const (g u)) (translate_mod_cv h u)) as c.
    assert (e0 : g u * 0 = 0) by cring_paths.
    rewrite e0 in c.
    exact (transport (fun w => Un_cv w 0)
             (path_forall _ _ (fun n => (plane_section_x h g ng (en n) u)^)) c).
  Qed.

  Local Lemma section_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (h g : R -> R) `{!IsIntegrable lebesgue h}
    (ng : forall u, 0 ≤ g u) (e u : R)
    : Rabs (integral lebesgue (fun x => Rabs (h (x - e * u) * g u - h x * g u)))
      ≤ 2 * integral lebesgue (fun x => Rabs (h x)) * g u.
  Proof.
    rewrite (plane_section_x h g ng e u).
    rewrite Rabs_mult, (Rabs_pos_eq _ (ng u)).
    rewrite (Rabs_pos_eq _ (integral_nonneg lebesgue _ (fun x => Rabs_pos _))).
    rewrite (Rmult_comm (2 * _)).
    exact (Rmult_le_compat_l _ _ _ (ng u) (translate_mod_bound h _)).
  Qed.

  Local Lemma measurable_section_diff `{lem : ExcludedMiddle} `{ua : Univalence}
    (h g : R -> R) (m : IsMeasurableMap h) (e u : R)
    : IsMeasurableMap (fun x => Rabs (h (x - e * u) * g u - h x * g u)).
  Proof.
    pose proof (measurable_translate (e * u)) as mt.
    pose proof (measurable_compose (fun x => x - e * u) h) as m1.
    pose proof (measurable_real_scal (g u) (fun x => h (x - e * u))) as m2.
    pose proof (measurable_real_scal (g u) h) as m3.
    pose proof (measurable_real_opp (fun x => g u * h x)) as m4.
    pose proof (measurable_real_plus (fun x => g u * h (x - e * u)) (fun x => - (g u * h x))) as m5.
    pose proof (measurable_real_abs (fun x => g u * h (x - e * u) + - (g u * h x))) as m6.
    refine (transport IsMeasurableMap (path_forall _ _ (fun x => _)) m6).
    apply ap. cring_paths.
  Qed.

  (** The iterated integral, [x] first, tends to [0]. *)
  Theorem plane_iterated_cv `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (h g : R -> R) `{!IsIntegrable lebesgue h}
    `{!IsIntegrable lebesgue g} (ng : forall u, 0 ≤ g u)
    : Un_cv (fun n => integral lebesgue (fun u => integral lebesgue
               (fun x => Rabs (h (x - en n * u) * g u - h x * g u)))) 0.
  Proof.
    pose (q := integral lebesgue (fun x => Rabs (h x))).
    pose proof (integrable_scal lebesgue (2 * q) g) as ib.
    pose (w := fun n u => integral lebesgue (fun x => Rabs (h (x - en n * u) * g u - h x * g u))).
    assert (mm : forall n, IsMeasurableMap (w n)).
    { intros n.
      pose proof (integrable_plane_diff h g ng (en n)
                    (HasTrChoice0 := choice_relevel (ch := HasTrChoice0))) as ip.
      pose proof (fubini_integrable_r lebesgue exhaustion_lebesgue lebesgue exhaustion_lebesgue
                    _ (IsIntegrable0 := ip) (HasTrChoice0 := choice_relevel
                      (ch := HasTrChoice0))) as ir.
      exact (integrable_measurable lebesgue (IsIntegrable := ir)). }
    assert (ce : forall u, Un_cv (fun n => w n u) 0).
    { intros u.
      pose proof (section_cv h g ng u (HasTrChoice0 := choice_relevel (ch := HasTrChoice0))
                    (IsIntegrable0 := integrable_relevel h IsIntegrable0
                       (ch1 := HasTrChoice0) (ch2 := choice_lift (ch := HasTrChoice0)))) as sc.
      refine (transport (fun w' => Un_cv w' 0) (path_forall _ _ (fun n => _)) sc).
      exact ((integral_relevel _ (HasTrChoice0 := choice_relevel (ch := HasTrChoice0))
        (measurable_section_diff h g (integrable_measurable lebesgue (f := h)
        (IsIntegrable := integrable_lift h IsIntegrable0 (HasTrChoice0 := choice_relevel
        (ch := HasTrChoice0)))) (en n) u))^). }
    assert (hb : forall n u, Rabs (w n u) ≤ 2 * q * g u).
    { intros n u.
      assert (e1 : w n u = integral lebesgue
                     (fun x => Rabs (h (x - en n * u) * g u - h x * g u)))
        by exact (integral_relevel _ (HasTrChoice0 := choice_relevel (ch := HasTrChoice0))
          (measurable_section_diff h g (integrable_measurable lebesgue (f := h) (IsIntegrable :=
          (integrable_lift h IsIntegrable0 (HasTrChoice0 := choice_relevel
          (ch := HasTrChoice0))))) (en n) u))^.
      assert (sb := section_bound h g ng (en n) u (HasTrChoice0 := choice_relevel
        (ch := HasTrChoice0))
                      (IsIntegrable0 := (integrable_lift h IsIntegrable0
                        (HasTrChoice0 := choice_relevel (ch := HasTrChoice0))))).
      assert (e2 : integral lebesgue (fun x => Rabs (h x)) = q).
      { unfold q.
        exact (integral_relevel _ (HasTrChoice0 := choice_relevel (ch := HasTrChoice0))
                 (measurable_real_abs h (IsMeasurableMap0 := integrable_measurable lebesgue
                    (f := h) (IsIntegrable := (integrable_lift h IsIntegrable0
                      (HasTrChoice0 := choice_relevel (ch := HasTrChoice0)))))))^. }
      rewrite e2 in sb. rewrite e1. exact sb. }
    change (Un_cv (fun n => integral lebesgue (w n)) 0).
    clearbody w.
    pose proof (dominated_convergence lebesgue w mm (fun _ => 0)
                  (fun u => Un_cv_relevel _ _ (ce u)) (fun u => 2 * q * g u) hb) as t.
    rewrite (integral_zero lebesgue) in t.
    exact t.
  Qed.

End ShearedPlaneLimit.
