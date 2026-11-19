(** The translate pairing on the plane: for [h] in [L¹ ∩ L²] and an integrable non-negative [G],
    [h(x) h(x − e u) G(u)] is dominated by [(h(x)² + h(x − e u)²) G(u)], so it is integrable on
    the plane ([integrable_plane_corr]), and its sections are measurable ([measurable_section_u]).

    Original, the Fubini step of [Fourier/GaussL2].

    Contents:
    1. On the plane

    Layer: Fourier.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle MinMax.
From Quince.Numbers Require Import Linarith.

From Quince.Measure Require Import MeasurableMap Borel ExtendedReal Measure MeasurableReal
  Integrable IntegralLinear LpIntegrable L2Inner LebesgueBorel IntegralTranslate IntegralDilate
  TranslateContinuous ProductSigma ProductMeasure ProductSigmaFinite LebesgueVec ComplexFubini
  ShearedPlane.
From Quince.Fourier Require Import GaussApprox TranslatePairing.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

Section GaussPlane.

  Local Notation en n := (/ INR (S n)).

  (** * 1. On the plane *)

  Local Instance ismeasure_prod_lebesgue2 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} : IsMeasure
    (prod_measure lebesgue lebesgue)
    := ismeasure_prod_measure_sf lebesgue lebesgue exhaustion_lebesgue.

  Local Lemma measurable_plane_pair `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h g : R -> R)
    (mh1 mh2 : IsMeasurableMap h) `{!IsMeasurableMap g} (e : R)
    : IsMeasurableMap (fun p : R * R => h (fst p) * (h (fst p - e * snd p) * g (snd p))).
  Proof.
    pose proof (measurable_fst (X := R) (Y := R)) as a.
    pose proof (measurable_snd (X := R) (Y := R)) as b.
    pose proof (measurable_real_scal e (@snd R R)) as c.
    pose proof (measurable_real_opp (fun p : R * R => e * snd p)) as d.
    pose proof (measurable_real_plus (@fst R R) (fun p : R * R => - (e * snd p))) as s.
    pose proof (measurable_compose (fun p : R * R => fst p - e * snd p) h
                  (IsMeasurableMap1 := mh1)) as m1.
    pose proof (measurable_compose (@snd R R) g) as m2.
    pose proof (measurable_compose (@fst R R) h (IsMeasurableMap1 := mh2)) as m3.
    pose proof (measurable_real_mult (fun p : R * R => h (fst p - e * snd p)) (g o snd)) as m4.
    exact (measurable_real_mult (h o fst) (fun p : R * R => h (fst p - e * snd p) * g (snd p))).
  Qed.

  Local Lemma integrable_plane_aux `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h G : R -> R)
    (mh1 mh2 : IsMeasurableMap h) (i1 : IsIntegrable lebesgue (fun x => h x * h x))
    (iG : IsIntegrable lebesgue G) (mG : IsMeasurableMap G) (ng : forall u, 0 ≤ G u) (e : R)
    : IsIntegrable (prod_measure lebesgue lebesgue)
        (fun p : R * R => h (fst p) * (h (fst p - e * snd p) * G (snd p))).
  Proof.
    pose proof (integrable_sheared_gen (fun x => h x * h x) G ng e) as a.
    pose proof (integrable_prod_mult lebesgue lebesgue exhaustion_lebesgue
                  (fun x => h x * h x) G (IsIntegrable0 := integrable_lift _ i1)) as b.
    pose proof (integrable_plus (prod_measure lebesgue lebesgue) _ _
                  (IsIntegrable0 := a) (IsIntegrable1 := b)) as c.
    pose proof (measurable_plane_pair h G mh1 mh2 e) as m3.
    refine (integrable_dominated (prod_measure lebesgue lebesgue) _ _ _
              (IsIntegrable0 := c) (IsMeasurableMap0 := m3)).
    intros p. cbv beta.
    refine (Rle_trans _ _ _ _ (Rle_abs _)).
    pose (a1 := h (fst p)). pose (b1 := h (fst p - e * snd p)).
    pose proof (abs_mult_le_squares a1 b1) as q.
    pose proof (ng (snd p)) as gp.
    assert (e1 : a1 * (b1 * G (snd p)) = a1 * b1 * G (snd p)) by cring_paths.
    change (Rabs (a1 * (b1 * G (snd p))) ≤ b1 * b1 * G (snd p) + a1 * a1 * G (snd p)).
    rewrite e1, Rabs_mult, (Rabs_pos_eq _ gp).
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ gp q) _).
    assert (e2 : (a1 * a1 + b1 * b1) * G (snd p)
                 = b1 * b1 * G (snd p) + a1 * a1 * G (snd p)) by cring_paths.
    rewrite e2. exact (Rle_refl _).
  Qed.

  Lemma integrable_plane_corr `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h G : R -> R) `{!IsIntegrable lebesgue h}
    `{!IsLp lebesgue 2 h} (iG : IsIntegrable lebesgue G) (mG : IsMeasurableMap G)
    (ng : forall u, 0 ≤ G u) (e : R)
    : IsIntegrable (prod_measure lebesgue lebesgue)
        (fun p : R * R => h (fst p) * (h (fst p - e * snd p) * G (snd p))).
  Proof.
    exact (integrable_plane_aux h G
             (integrable_measurable lebesgue (f := h) (IsIntegrable := integrable_lift h _))
             (integrable_measurable lebesgue (f := h) (IsIntegrable := integrable_lift h _))
             (integrable_square_l2 lebesgue h) iG mG ng e).
  Qed.

  (** The inner integrals over [u] and over [x]. *)
  Lemma scal_section `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (c : R) (k : R -> R) `{!IsMeasurableMap k}
    : integral lebesgue (fun u => c * k u) = c * integral lebesgue k.
  Proof. exact (integral_scal lebesgue c k). Qed.

  Lemma measurable_section_u `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h G : R -> R) `{!IsMeasurableMap h}
    `{!IsMeasurableMap G} (e x : R)
    : IsMeasurableMap (fun u => h (x - e * u) * G u).
  Proof.
    pose proof (measurable_scale e) as a.
    pose proof (measurable_real_opp (fun u => e * u)) as b.
    pose proof (measurable_real_plus (fun _ => x) (fun u => - (e * u))) as c.
    pose proof (measurable_compose (fun u => x - e * u) h) as d.
    exact (measurable_real_mult (h o (fun u => x - e * u)) G).
  Qed.

  Lemma plane_left `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h G : R -> R) (mh : IsMeasurableMap h)
    (mG : IsMeasurableMap G) (e x : R)
    : integral lebesgue (fun u => h x * (h (x - e * u) * G u))
      = h x * integral lebesgue (fun u => h (x - e * u) * G u).
  Proof.
    pose proof (measurable_section_u h G e x) as m.
    exact (scal_section (h x) (fun u => h (x - e * u) * G u)).
  Qed.

  Lemma plane_right `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h G : R -> R) (mh1 mh2 : IsMeasurableMap h)
    (e u : R)
    : integral lebesgue (fun x => h x * (h (x - e * u) * G u))
      = G u * translate_corr h (e * u).
  Proof.
    pose proof (measurable_translate (e * u)) as mt.
    pose proof (measurable_compose (fun x => x - e * u) h (IsMeasurableMap1 := mh1)) as m1.
    pose proof (measurable_real_mult h (fun x => h (x - e * u)) (IsMeasurableMap0 := mh2)) as m2.
    unfold translate_corr.
    rewrite <- (scal_section (G u) (fun x => h x * h (x - e * u))).
    apply ap, path_forall. intros x. cring_paths.
  Qed.

End GaussPlane.
