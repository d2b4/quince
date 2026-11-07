(** The Gaussian kernel as an approximate identity in [L¹]: with [e_n = 1/(n+1)], [h ∗ K_{e_n} → h]
    in [L¹] ([gauss_approx_l1_real]), and the same for complex [f] ([gauss_approx_l1]).

    Tonelli gives [‖h ∗ K_e − h‖₁ ≤ ∫ G(u) ‖h(· − e u) − h‖₁ du], which tends to [0] by continuity
    of translation ([lp_translate_small]) and dominated convergence ([plane_iterated_cv]). This is
    the argument of Axler's 11.74, with the Gaussian in place of the Poisson kernel.

    Most lemmas here take their own [HasTrChoice] binder, and some proofs pass [integrable_lift],
    [choice_relevel] and [integral_relevel] explicitly. These repeat a fact at another universe
    level: the steps through Fubini and through translation want [h], choice and the inner integral
      at
    levels that one binder cannot give (pitfalls.md, Universes).

    Original, following Axler, *Measure, Integration & Real Analysis* (Springer GTM 282, 2020;
    author's PDF dated 12 June 2026), 11.74.

    Contents:
    1. The shear on the plane
    2. The difference on the plane
    3. Integrating [x] first
    4. The limit in [L¹]
    5. Complex functions

    Layer: Fourier.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Inequalities Abs AbsTriangle Dist.
From Quince.Analysis Require Import Sequences LimitAlgebra Complex ComplexModulus.
From Quince.Measure Require Import MeasurableMap Borel ExtendedReal ExtendedArith ExtendedSeries
  MeasurableExtended Measure Integral IntegralAdditive IntegralScaling MeasurableReal Integrable
  IntegralLinear LpIntegrable LebesgueBorel IntegralTranslate IntegralDilate DominatedConvergence
  TranslateContinuous ProductSigma ProductMeasure ProductSigmaFinite Tonelli Fubini LebesgueVec
  LinearChange ChangeOfVariables ComplexIntegral ComplexFubini.
From Quince.Fourier Require Import Gaussian GaussKernel GaussApprox.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

Section GaussL1.

  Context `{Univalence} `{ExcludedMiddle}.

  Local Notation en n := (/ INR (S n)).

  (** * 1. The shear on the plane *)

  Local Instance ismeasure_prod_lebesgue `{HasTrChoice 0 nat} : IsMeasure
    (prod_measure lebesgue lebesgue)
    := ismeasure_prod_measure_sf lebesgue lebesgue exhaustion_lebesgue.

  Local Lemma measurable_shear `{HasTrChoice 0 nat} (e : R)
    : IsMeasurableMap (fun p : R * R => fst p - e * snd p).
  Proof.
    pose proof (@measurable_fst R R _ _ _ _) as a.
    pose proof (@measurable_snd R R _ _ _ _) as b.
    pose proof (measurable_real_scal e (@snd R R)) as c.
    pose proof (measurable_real_opp (fun p : R * R => e * snd p)) as d.
    exact (measurable_real_plus (@fst R R) (fun p : R * R => - (e * snd p))).
  Qed.

  Local Lemma lintegral_translate `{HasTrChoice 0 nat} (t : R) (g : R -> ennreal)
    `{!IsMeasurableMap g}
    : lintegral lebesgue (fun x => g (x - t)) = lintegral lebesgue g.
  Proof.
    refine ((lintegral_pushforward (fun x => x - t) lebesgue g)^ @ _).
    exact (ap (fun mu => lintegral mu g) (epushforward_translate t)).
  Qed.

  Local Lemma measurable_sheared `{HasTrChoice 0 nat} (h g : R -> R) `{!IsMeasurableMap h}
    `{!IsMeasurableMap g} (e : R)
    : IsMeasurableMap (fun p : R * R => h (fst p - e * snd p) * g (snd p)).
  Proof.
    pose proof (@measurable_snd R R _ _ _ _) as b.
    pose proof (measurable_shear e).
    pose proof (measurable_compose (fun p : R * R => fst p - e * snd p) h) as m1.
    pose proof (measurable_compose (@snd R R) g) as m2.
    exact (measurable_real_mult _ (g o snd)).
  Qed.

  Local Lemma sheared_section `{HasTrChoice 0 nat} (A g : R -> R) `{!IsMeasurableMap A}
    (ng : forall u, 0 ≤ g u) (e r u : R)
    (hr : lintegral lebesgue (fun x => of_real (A x)) = of_real r)
    : lintegral lebesgue (fun x => of_real (A (x - e * u) * g u)) = of_real r * of_real (g u).
  Proof.
    assert (ex : forall x, of_real (A (x - e * u) * g u)
                           = of_real (g u) * of_real (A (x - e * u))).
    { intros x. rewrite (Rmult_comm (A _)). exact (of_real_mult_nonneg _ _ (ng u))^. }
    rewrite (lintegral_ext lebesgue _ _ ex).
    pose proof (measurable_of_real A) as oA.
    pose proof (measurable_compose (fun x => x - e * u) (fun x => of_real (A x))) as m1.
    rewrite (lintegral_scale_of_real lebesgue _ (ng u) _).
    rewrite (lintegral_translate (e * u) (fun x => of_real (A x))), hr.
    exact (ennreal_mult_comm _ _).
  Qed.

  Local Lemma plane_finite `{HasTrChoice 0 nat} (F : R * R -> R) `{!IsMeasurableMap F} (g : R -> R)
    `{!IsIntegrable lebesgue g} (ng : forall u, 0 ≤ g u) (r : R) (nr : 0 ≤ r)
    (sec : forall u, lintegral lebesgue (fun x => of_real (F (x, u))) = of_real r * of_real (g u))
    : lintegral (prod_measure lebesgue lebesgue) (fun p => of_real (F p)) <> infty.
  Proof.
    pose proof (measurable_of_real F) as oS.
    rewrite <- (tonelli_r lebesgue exhaustion_lebesgue lebesgue exhaustion_lebesgue _).
    cbv beta.
    rewrite (lintegral_ext lebesgue _ _ sec).
    pose proof (integrable_abs lebesgue g) as iaG.
    pose proof (integrable_measurable lebesgue (f := fun u => Rabs (g u))) as mG.
    pose proof (measurable_of_real (fun u => Rabs (g u))) as oG.
    assert (eS : (fun u => of_real r * of_real (g u))
                 = fun u => of_real r * of_real (Rabs (g u))).
    { apply path_forall. intros u. rewrite (Rabs_pos_eq _ (ng u)). reflexivity. }
    rewrite eS, (lintegral_scale_of_real lebesgue _ nr _).
    rewrite (of_real_to_real _ (integrable_finite lebesgue (f := g)))^.
    rewrite (of_real_mult_nonneg _ _ nr).
    exact (of_real_ne_infty _).
  Qed.

  Local Lemma sheared_plane `{HasTrChoice 0 nat} (A g : R -> R) (mA1 mA2 : IsMeasurableMap A)
    `{!IsIntegrable lebesgue g} (ng : forall u, 0 ≤ g u) (e r : R) (nr : 0 ≤ r)
    (hr : lintegral lebesgue (fun x => of_real (A x)) = of_real r)
    : lintegral (prod_measure lebesgue lebesgue)
        (fun p => of_real (A (fst p - e * snd p) * g (snd p))) <> infty.
  Proof.
    pose proof (integrable_measurable lebesgue (f := g)) as mg.
    pose proof (measurable_sheared A g e (IsMeasurableMap0 := mA1)) as mS.
    pose proof (plane_finite (fun p : R * R => A (fst p - e * snd p) * g (snd p)) g ng r nr) as pf.
    refine (pf _). intros u. clear pf.
    exact (sheared_section A g ng e r u hr (IsMeasurableMap0 := mA2)).
  Qed.

  Local Lemma integrable_sheared_aux `{HasTrChoice 0 nat} (h g : R -> R) (mh : IsMeasurableMap h)
    (mA1 mA2 : IsMeasurableMap (fun x => Rabs (h x))) `{!IsIntegrable lebesgue g}
    (ng : forall u, 0 ≤ g u) (e r : R) (nr : 0 ≤ r)
    (hr : lintegral lebesgue (fun x => of_real (Rabs (h x))) = of_real r)
    : IsIntegrable (prod_measure lebesgue lebesgue)
        (fun p : R * R => h (fst p - e * snd p) * g (snd p)).
  Proof.
    pose proof (integrable_measurable lebesgue (f := g)) as mg.
    pose proof (measurable_sheared h g e) as mF.
    refine (Build_IsIntegrable _ _ mF _).
    assert (eF : (fun p : R * R => of_real (Rabs (h (fst p - e * snd p) * g (snd p))))
                 = fun p => of_real (Rabs (h (fst p - e * snd p)) * g (snd p))).
    { apply path_forall. intros p. apply ap.
      rewrite Rabs_mult, (Rabs_pos_eq (g _) (ng _)). reflexivity. }
    rewrite eF.
    exact (sheared_plane (fun x => Rabs (h x)) g mA1 mA2 ng e r nr hr).
  Qed.

  Lemma integrable_lift `{HasTrChoice 0 nat} (h : R -> R) (I : IsIntegrable lebesgue h)
    : IsIntegrable lebesgue h.
  Proof.
    assert (n1 : (- 1 : R) <> 0).
    { intros q. pose proof Rlt_0_1 as o1. rewrite <- (Ropp_involutive 1), q, Ropp_0 in o1.
      exact (Rlt_irrefl _ o1). }
    pose proof (integrable_dilate (- 1) n1 h) as j1.
    pose proof (integrable_dilate (- 1) n1 (fun x => h (- 1 * x))) as j2.
    assert (q : forall x, h (- 1 * (- 1 * x)) = h x) by (intros x; apply ap; ring_paths).
    exact (integrable_ext lebesgue _ _ q).
  Qed.

  Theorem integrable_sheared_gen `{HasTrChoice 0 nat} (h g : R -> R) `{!IsIntegrable lebesgue h}
    `{!IsIntegrable lebesgue g} (ng : forall u, 0 ≤ g u) (e : R)
    : IsIntegrable (prod_measure lebesgue lebesgue)
        (fun p : R * R => h (fst p - e * snd p) * g (snd p)).
  Proof.
    exact (integrable_sheared_aux h g (integrable_measurable lebesgue (f := h) (IsIntegrable :=
      (integrable_lift h IsIntegrable0)))
             (measurable_real_abs h (IsMeasurableMap0 := (integrable_measurable lebesgue (f := h)
               (IsIntegrable := (integrable_lift h IsIntegrable0)))))
             (measurable_real_abs h (IsMeasurableMap0 := (integrable_measurable lebesgue (f := h)
               (IsIntegrable := (integrable_lift h IsIntegrable0)))))
             ng e _ (to_real_nonneg _)
             (of_real_to_real _ (integrable_finite lebesgue (f := h) (IsIntegrable :=
               (integrable_lift h IsIntegrable0))))^).
  Qed.

  (** * 2. The difference on the plane *)

  Lemma integrable_plane_diff `{HasTrChoice 0 nat} (h g : R -> R) `{!IsIntegrable lebesgue h}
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
  Definition translate_mod (h : R -> R) (v : R) : R
    := integral lebesgue (fun x => Rabs (h (x - v) - h x)).

  Example translate_mod_at (h : R -> R) (v : R)
    : translate_mod h v = integral lebesgue (fun x => Rabs (h (x - v) - h x))
    := idpath.

  Lemma translate_mod_small `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (eps : R)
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

  Lemma translate_mod_bound `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (v : R)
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
      assert (e : q + q = 2 * q) by ring_paths.
      rewrite e. exact (Rle_refl _).
  Qed.

  (** * 3. Integrating [x] first *)

  Lemma plane_section_x `{HasTrChoice 0 nat} (h g : R -> R) `{!IsIntegrable lebesgue h}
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
    assert (q : h (x - e * u) * g u - h x * g u = g u * (h (x - e * u) - h x)) by ring_paths.
    rewrite q, Rabs_mult, (Rabs_pos_eq _ (ng u)). reflexivity.
  Qed.

  Lemma translate_mod_cv `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (u : R)
    : Un_cv (fun n => translate_mod h (en n * u)) 0.
  Proof.
    intros eps pe.
    pose proof (translate_mod_small h eps pe) as k. strip_truncations. destruct k as [d [pd kd]].
    pose proof (en_mult_cv u d pd) as t. strip_truncations. destruct t as [N t].
    refine (tr (N; fun n p => _)).
    pose proof (t n p) as tn. unfold Rdist in *.
    assert (q : forall a : R, a - 0 = a) by (intros a; ring_paths).
    rewrite q in *.
    rewrite (Rabs_pos_eq (translate_mod h _) (integral_nonneg lebesgue _ (fun x => Rabs_pos _))).
    exact (kd _ tn).
  Qed.

  Local Lemma section_cv `{HasTrChoice 0 nat} (h g : R -> R) `{!IsIntegrable lebesgue h}
    (ng : forall u, 0 ≤ g u) (u : R)
    : Un_cv (fun n => integral lebesgue
               (fun x => Rabs (h (x - en n * u) * g u - h x * g u))) 0.
  Proof.
    pose proof (CV_mult _ _ _ _ (Un_cv_const (g u)) (translate_mod_cv h u)) as c.
    assert (e0 : g u * 0 = 0) by ring_paths.
    rewrite e0 in c.
    exact (transport (fun w => Un_cv w 0)
             (path_forall _ _ (fun n => (plane_section_x h g ng (en n) u)^)) c).
  Qed.

  Local Lemma section_bound `{HasTrChoice 0 nat} (h g : R -> R) `{!IsIntegrable lebesgue h}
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

  (** The same limit, at another universe level of [Un_cv]. *)
  Lemma Un_cv_relevel (w : nat -> R) (l : R) (c : Un_cv w l) : Un_cv w l.
  Proof.
    intros eps pe. pose proof (c eps pe) as t. strip_truncations. destruct t as [N t].
    exact (tr (N; t)).
  Qed.

  (** The same choice, at a lower universe level (pitfalls.md, Universes). *)
  Lemma choice_relevel `{ch : HasTrChoice 0 nat} : HasTrChoice 0 nat.
  Proof.
    intros B hB c. exact (ch B hB c).
  Qed.

  (** One integral at two universe levels of [lebesgue] (pitfalls.md, Universes). *)
  Lemma integral_relevel `{HasTrChoice 0 nat} (f : R -> R) (m : IsMeasurableMap f)
    : integral lebesgue f = integral lebesgue f.
  Proof.
    refine (_ @ integral_translate 0 f).
    apply ap, path_forall. intros x. apply ap. ring_paths.
  Qed.

  Local Lemma measurable_section_diff (h g : R -> R) (m : IsMeasurableMap h) (e u : R)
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
    apply ap. ring_paths.
  Qed.

  (** The iterated integral, [x] first, tends to [0]. *)
  Theorem plane_iterated_cv `{HasTrChoice 0 nat} (h g : R -> R) `{!IsIntegrable lebesgue h}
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
                    (IsIntegrable0 := integrable_lift h IsIntegrable0
                       (HasTrChoice0 := choice_relevel (ch := HasTrChoice0)))) as sc.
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

  (** * 4. The limit in [L¹] *)

  Local Lemma gaussian_nonneg (u : R) : 0 ≤ gaussian u.
  Proof. exact (Rlt_le_incl _ _ (gaussian_pos u)). Qed.

  (** [|(h ∗ K_e)(x) − h x| ≤ ∫ |h(x − e u) − h x| G(u) du]. *)
  Lemma smooth_section_le `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (e x : R)
    (he : 0 < e)
    : Rabs (integral lebesgue (fun s => h s * gauss_kernel e (x - s)) - h x)
      ≤ integral lebesgue (fun u => Rabs (h (x - e * u) * gaussian u - h x * gaussian u)).
  Proof.
    pose proof (integrable_measurable lebesgue (f := h)) as mh.
    pose proof (integrable_shift h e x he) as i1.
    pose proof (integrable_scal lebesgue (h x) gaussian) as i2.
    pose proof (integrable_opp lebesgue (fun u => h x * gaussian u)) as i3.
    pose proof (integrable_plus lebesgue (fun u => h (x - e * u) * gaussian u)
                  (fun u => - (h x * gaussian u))) as i4.
    rewrite (integral_kernel_shift h e x he).
    assert (q : h x = integral lebesgue (fun u => h x * gaussian u)).
    { rewrite (integral_scal lebesgue (h x) gaussian), integral_gaussian. ring_paths. }
    assert (E : integral lebesgue (fun u => h (x - e * u) * gaussian u) - h x
                = integral lebesgue (fun u => h (x - e * u) * gaussian u + - (h x * gaussian u))).
    { rewrite (integral_minus lebesgue (fun u => h (x - e * u) * gaussian u)
                 (fun u => h x * gaussian u)), <- q.
      reflexivity. }
    rewrite E.
    exact (integral_abs_le lebesgue _).
  Qed.

  Lemma integrable_smooth_real `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (e : R)
    (he : 0 < e)
    : IsIntegrable lebesgue (fun x => integral lebesgue (fun s => h s * gauss_kernel e (x - s))).
  Proof.
    pose proof (integrable_sheared_gen h gaussian gaussian_nonneg e) as iF.
    pose proof (fubini_integrable_l lebesgue lebesgue exhaustion_lebesgue _
                  (IsIntegrable0 := iF)) as il.
    pose proof (integrable_measurable lebesgue (f := h)) as mh.
    exact (integrable_ext lebesgue _ _ (fun x => (integral_kernel_shift h e x he)^)
             (IsIntegrable0 := il)).
  Qed.

  Lemma integrable_smooth_abs `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (e : R)
    (he : 0 < e)
    : IsIntegrable lebesgue
        (fun x => Rabs (integral lebesgue (fun s => h s * gauss_kernel e (x - s)) - h x)).
  Proof.
    pose proof (integrable_smooth_real h e he  ) as i1.
    pose proof (integrable_opp lebesgue h (IsIntegrable0 := integrable_lift h IsIntegrable0
      (HasTrChoice0 := choice_relevel (ch := HasTrChoice0)))) as i2.
    pose proof (integrable_plus lebesgue
                  (fun x => integral lebesgue (fun s => h s * gauss_kernel e (x - s)))
                  (fun x => - h x) (IsIntegrable0 := i1) (IsIntegrable1 := i2)) as i3.
    exact (integrable_abs lebesgue _ (IsIntegrable0 := i3)).
  Qed.

  (** The pointwise bound, integrated in [x], is the iterated integral with [x] inside. *)
  Local Lemma smooth_l1_le `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (e : R)
    (he : 0 < e)
    : integral lebesgue
        (fun x => Rabs (integral lebesgue (fun s => h s * gauss_kernel e (x - s)) - h x))
      ≤ integral lebesgue (fun x => integral lebesgue
          (fun u => Rabs (h (x - e * u) * gaussian u - h x * gaussian u))).
  Proof.
    pose proof (integrable_smooth_abs h e he) as i4.
    pose proof (integrable_plane_diff h gaussian gaussian_nonneg e ) as ip.
    pose proof (fubini_integrable_l lebesgue lebesgue exhaustion_lebesgue _
                  (IsIntegrable0 := ip)) as il.
    exact (integral_mono lebesgue _ _ (fun x => smooth_section_le h e x he )
             (IsIntegrable0 := i4) (IsIntegrable1 := il)).
  Qed.

  (** The two iterated integrals of the difference agree. *)
  Local Lemma plane_swap `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h} (e : R)
    : integral lebesgue (fun x => integral lebesgue
        (fun u => Rabs (h (x - e * u) * gaussian u - h x * gaussian u)))
      = integral lebesgue (fun u => integral lebesgue
        (fun x => Rabs (h (x - e * u) * gaussian u - h x * gaussian u))).
  Proof.
    pose proof (integrable_plane_diff h gaussian gaussian_nonneg e) as ip.
    exact (fubini_l lebesgue lebesgue exhaustion_lebesgue _ (IsIntegrable0 := ip)
           @ (fubini_r lebesgue exhaustion_lebesgue lebesgue exhaustion_lebesgue _
                (IsIntegrable0 := ip))^).
  Qed.

  (** [h ∗ K_{e_n} → h] in [L¹]. *)
  Theorem gauss_approx_l1_real `{HasTrChoice 0 nat} (h : R -> R) `{!IsIntegrable lebesgue h}
    : Un_cv (fun n => integral lebesgue
               (fun x => Rabs (integral lebesgue (fun s => h s * gauss_kernel (en n)
                 (x - s)) - h x)))
        0.
  Proof.
    refine (cv_abs_le _ _ (fun n => _) (plane_iterated_cv h gaussian gaussian_nonneg )).
    pose proof (Rinv_pos _ (INR_S_pos n)) as pe.
    rewrite (Rabs_pos_eq _ (integral_nonneg lebesgue _ (fun x => Rabs_pos _))).
    rewrite <- (plane_swap h (en n) ).
    exact (smooth_l1_le h (en n) pe ).
  Qed.

  (** * 5. Complex functions *)

  Local Lemma cintegrable_smooth_diff `{HasTrChoice 0 nat} (f : R -> C) `{!IsCIntegrable lebesgue f}
    (e : R) (he : 0 < e)
    : IsCIntegrable lebesgue (fun x => gauss_smooth f e x - f x).
  Proof.
    pose (CH := choice_relevel (ch := HasTrChoice0)).
    split.
    - pose proof (integrable_smooth_real (fun y => Re (f y)) e he) as i1.
      pose proof (integrable_opp lebesgue (fun y => Re (f y))
                    (IsIntegrable0 := integrable_lift _ (cintegrable_re lebesgue)
                       (HasTrChoice0 := CH))) as i2.
      pose proof (integrable_plus lebesgue _ _ (IsIntegrable0 := i1) (IsIntegrable1 := i2)) as i3.
      refine (integrable_ext lebesgue _ _ (fun x => _) (IsIntegrable0 := i3)).
      exact (ap (fun z => z + - Re (f x)) (gauss_smooth_re f e x)^).
    - pose proof (integrable_smooth_real (fun y => Im (f y)) e he) as i1.
      pose proof (integrable_opp lebesgue (fun y => Im (f y))
                    (IsIntegrable0 := integrable_lift _ (cintegrable_im lebesgue)
                       (HasTrChoice0 := CH))) as i2.
      pose proof (integrable_plus lebesgue _ _ (IsIntegrable0 := i1) (IsIntegrable1 := i2)) as i3.
      refine (integrable_ext lebesgue _ _ (fun x => _) (IsIntegrable0 := i3)).
      exact (ap (fun z => z + - Im (f x)) (gauss_smooth_im f e x)^).
  Qed.

  (** [f ∗ K_{e_n} → f] in [L¹]. *)
  Theorem gauss_approx_l1 `{HasTrChoice 0 nat} (f : R -> C) `{!IsCIntegrable lebesgue f}
    : Un_cv (fun n => integral lebesgue (fun x => Cmod (gauss_smooth f (en n) x - f x))) 0.
  Proof.
    pose proof (gauss_approx_l1_real (fun y => Re (f y))) as cr.
    pose proof (gauss_approx_l1_real (fun y => Im (f y))) as ci.
    pose proof (CV_plus _ _ _ _ cr ci) as c.
    assert (q : (0 : R) + 0 = 0) by ring_paths.
    rewrite q in c.
    refine (cv_abs_le _ _ (fun n => _) c).
    pose proof (Rinv_pos _ (INR_S_pos n)) as pe.
    pose proof (cintegrable_smooth_diff f (en n) pe) as iP.
    pose proof (integrable_Cmod lebesgue (fun x => gauss_smooth f (en n) x - f x)) as iM.
    pose proof (integrable_smooth_abs (fun y => Re (f y)) (en n) pe) as ir.
    pose proof (integrable_smooth_abs (fun y => Im (f y)) (en n) pe) as ii.
    rewrite (Rabs_pos_eq _ (integral_nonneg lebesgue _ (fun x => Cmod_nonneg _))).
    rewrite <- (integral_plus lebesgue _ _ (IsIntegrable0 := ir) (IsIntegrable1 := ii)).
    pose proof (integrable_plus lebesgue _ _ (IsIntegrable0 := ir) (IsIntegrable1 := ii)) as isum.
    refine (integral_mono lebesgue _ _ (fun x => _)).
    refine (Rle_trans _ _ _ (Cmod_le_parts _) _).
    change (Rabs (Re (gauss_smooth f (en n) x) + - Re (f x))
            + Rabs (Im (gauss_smooth f (en n) x) + - Im (f x))
            ≤ Rabs (integral lebesgue (fun s => Re (f s) * gauss_kernel (en n) (x - s)) - Re (f x))
              + Rabs (integral lebesgue (fun s => Im (f s) * gauss_kernel (en n) (x - s)) - Im
                (f x))).
    rewrite gauss_smooth_re, gauss_smooth_im. exact (Rle_refl _).
  Qed.

End GaussL1.
