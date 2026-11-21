(** The average of the translate pairing: for [h] in [L¹ ∩ L²] and a probability density [G], with
    [S_e(x) = ∫ h(x − e u) G(u) du], [∫ h S_e → ∫ h²] as [e → 0] ([pairing_cv]), and [h S_e] is
    integrable ([integrable_pairing]). The hypothesis [h ∈ L¹] is there for the universe levels.

    Fubini on the plane ([Fourier/GaussPlane]) gives [∫ G(u) C(e u) du] with [C] the translate
    pairing ([Fourier/TranslatePairing]), and dominated convergence finishes. The density stays
    abstract; [Fourier/PlancherelLimit] takes the Gaussian.

    Original, following the role of Axler, *Measure, Integration & Real Analysis* (Springer GTM 282,
    2020; author's PDF dated 12 June 2026), 11.74 at [p = 2] in his 11.82 (p. 375), with the
    Gaussian in place of the Poisson kernel and the pairing in place of the norm of the smoothing.

    Contents:
    1. The limit

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra.
From Quince.Measure Require Import MeasurableMap Borel ExtendedReal Measure MeasurableReal
  Integrable IntegralLinear LpIntegrable L2Inner LebesgueBorel DominatedConvergence
  TranslateContinuous LpTranslate ProductSigma Fubini LebesgueVec ShearedPlane.
From Quince.Fourier Require Import GaussApprox TranslatePairing GaussPlane.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

Section GaussL2.

  Local Notation en n := (/ INR (S n)).

  Local Notation lift_m h I
    := (integrable_measurable lebesgue (f := h) (IsIntegrable := integrable_lift h I)).

  (** * 1. The limit *)

  (** [G] and the average [S] stay abstract, so that each keeps its own universe levels
      (pitfalls.md, Universes). *)
  Theorem integrable_pairing `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h G : R -> R) `{!IsIntegrable lebesgue h}
    `{!IsLp lebesgue 2 h} (iG : IsIntegrable lebesgue G) (mG1 mG2 : IsMeasurableMap G)
    (ng : forall u, 0 ≤ G u) (e : R) (S : R -> R)
    (hS : forall x, S x = integral lebesgue (fun u => h (x - e * u) * G u))
    : IsIntegrable lebesgue (fun x => h x * S x).
  Proof.
    pose proof (integrable_plane_corr h G iG mG1 ng e) as ip.
    pose proof (fubini_integrable_l lebesgue lebesgue exhaustion_lebesgue _
                  (IsIntegrable0 := ip)) as il.
    refine (integrable_ext lebesgue _ _ (fun x => _) (IsIntegrable0 := il)).
    exact (plane_left h G (lift_m h _) mG2 e x @ ap (fun v => h x * v) (hS x)^).
  Qed.

  Local Lemma pairing_fubini `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h G : R -> R) `{!IsIntegrable lebesgue h}
    `{!IsLp lebesgue 2 h} (iG : IsIntegrable lebesgue G) (mG1 mG2 : IsMeasurableMap G)
    (ng : forall u, 0 ≤ G u) (e : R) (S : R -> R)
    (hS : forall x, S x = integral lebesgue (fun u => h (x - e * u) * G u))
    : integral lebesgue (fun x => h x * S x)
      = integral lebesgue (fun u => G u * translate_corr h (e * u)).
  Proof.
    pose proof (integrable_plane_corr h G iG mG1 ng e) as ip.
    pose proof (fubini lebesgue exhaustion_lebesgue lebesgue exhaustion_lebesgue _
                  (IsIntegrable0 := ip)) as f.
    cbv beta in f.
    refine (ap (integral lebesgue) (path_forall _ _ (fun x => _))
            @ f @ ap (integral lebesgue)
              (path_forall _ _ (fun u => plane_right h G (lift_m h _) (lift_m h _) e u))).
    exact (ap (fun v => h x * v) (hS x) @ (plane_left h G (lift_m h _) mG2 e x)^).
  Qed.

  (** The dominated limit of the average. *)
  Local Lemma average_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (G : R -> R) (C : nat -> R -> R) (q : R)
    `{!IsIntegrable lebesgue G} (ng : forall u, 0 ≤ G u)
    (i1 : integral lebesgue G = 1)
    (mm : forall n, IsMeasurableMap (fun u => G u * C n u))
    (ce : forall u, Un_cv (fun n => C n u) q) (hb : forall n u, Rabs (C n u) ≤ q)
    : Un_cv (fun n => integral lebesgue (fun u => G u * C n u)) q.
  Proof.
    pose proof (integrable_scal lebesgue q G) as ib.
    pose proof (fun u => CV_mult _ _ _ _ (ce u) (Un_cv_const (G u))) as c.
    assert (ce2 : forall u, Un_cv (fun n => G u * C n u) (q * G u)).
    { intros u. refine (transport (fun z => Un_cv z _) (path_forall _ _ (fun n => _)) (c u)).
      exact (Rmult_comm _ _). }
    assert (hb2 : forall n u, Rabs (G u * C n u) ≤ q * G u).
    { intros n u.
      rewrite Rabs_mult, (Rabs_pos_eq _ (ng u)), Rmult_comm.
      exact (Rmult_le_compat_r _ _ _ (ng u) (hb n u)). }
    pose proof (dominated_convergence lebesgue (fun n u => G u * C n u) mm
                  (fun u => q * G u) ce2 (fun u => q * G u) hb2) as t.
    rewrite (integral_scal lebesgue q G), i1 in t.
    assert (e1 : q * 1 = q) by cring_paths. rewrite e1 in t. exact t.
  Qed.

  Local Lemma corr_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h G : R -> R) `{!IsIntegrable lebesgue h}
    `{!IsLp lebesgue 2 h} (iG : IsIntegrable lebesgue G) (mG : IsMeasurableMap G)
    (ng : forall u, 0 ≤ G u) (e : R)
    : IsMeasurableMap (fun u => G u * translate_corr h (e * u)).
  Proof.
    pose proof (integrable_plane_corr h G iG mG ng e) as ip.
    pose proof (fubini_integrable_r lebesgue exhaustion_lebesgue lebesgue exhaustion_lebesgue _
                  (IsIntegrable0 := ip)) as ir.
    pose proof (integrable_ext lebesgue _ _
                  (fun u => plane_right h G (lift_m h _) (lift_m h _) e u)
                  (IsIntegrable0 := ir)) as iw.
    exact (integrable_measurable lebesgue (IsIntegrable := iw)).
  Qed.

  Local Lemma average_levels `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (G : R -> R) (C C1 C2 : nat -> R -> R)
    (q q1 q2 : R) `{!IsIntegrable lebesgue G} (ng : forall u, 0 ≤ G u)
    (i1 : integral lebesgue G = 1)
    (e1 : forall n u, C1 n u = C n u) (e2 : forall n u, C2 n u = C n u) (f1 : q1 = q) (f2 : q2 = q)
    (mm : forall n, IsMeasurableMap (fun u => G u * C n u))
    (ce : forall u, Un_cv (fun n => C1 n u) q1) (hb : forall n u, Rabs (C2 n u) ≤ q2)
    : Un_cv (fun n => integral lebesgue (fun u => G u * C n u)) q.
  Proof.
    refine (average_cv G C q ng i1 mm (fun u => _) (fun n u => _)).
    - rewrite <- f1.
      exact (transport (fun w => Un_cv w q1) (path_forall _ _ (fun n => e1 n u)) (ce u)).
    - rewrite <- f2, <- e2. exact (hb n u).
  Qed.

  Local Lemma corr_relevel `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h : R -> R) (I : IsIntegrable lebesgue h)
    (L : IsLp lebesgue 2 h) (v : R)
    : translate_corr h v = translate_corr h v.
  Proof.
    pose proof (islp_translate 2 v h (IsLp0 := L)) as it.
    pose proof (integrable_mult_l2 lebesgue h (fun x => h (x - v)) (IsLp0 := L)) as i3.
    exact (integral_relevel _ (integrable_measurable lebesgue (IsIntegrable := i3))).
  Qed.

  Local Lemma square_relevel `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h : R -> R) (L : IsLp lebesgue 2 h)
    : integral lebesgue (fun x => h x * h x) = integral lebesgue (fun x => h x * h x).
  Proof.
    pose proof (integrable_square_l2 lebesgue h (IsLp0 := L)) as i3.
    exact (integral_relevel _ (integrable_measurable lebesgue (IsIntegrable := i3))).
  Qed.

  Local Lemma pairing_aux `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch1 : HasTrChoice 0 nat} `{ch2 : HasTrChoice 0 nat}
    `{ch3 : HasTrChoice 0 nat} `{ch4 : HasTrChoice 0 nat} `{ch5 : HasTrChoice 0 nat}
    `{ch6 : HasTrChoice 0 nat} `{ch7 : HasTrChoice 0 nat} `{ch8 : HasTrChoice 0 nat}
    (h G : R -> R) (I1 I2 I3 : IsIntegrable lebesgue h) (L1 L2 L3 L4 L5 L6 L7 : IsLp lebesgue 2 h)
    (iG1 iG2 : IsIntegrable lebesgue G) (mG : IsMeasurableMap G) (ng : forall u, 0 ≤ G u)
    (i1 : integral lebesgue G = 1)
    : Un_cv (fun n => integral lebesgue (fun u => G u * translate_corr h (en n * u)))
        (integral lebesgue (fun x => h x * h x)).
  Proof.
    pose proof (fun u => translate_corr_cv h u (HasTrChoice0 := ch1) (IsLp0 := L1)) as ce.
    pose proof (fun n u => translate_corr_bound h (en n * u) (HasTrChoice0 := ch2)
                  (IsLp0 := L2)) as hb.
    pose proof (fun n => corr_measurable h G iG1 mG ng (en n) (HasTrChoice0 := ch3) (IsLp0 := L3)
                  (IsIntegrable0 := I1)) as mm.
    refine (average_levels (HasTrChoice0 := ch4) G (fun n u => translate_corr h (en n * u))
              _ _ _ _ _ ng i1 _ _ _ _ mm (fun u => Un_cv_relevel _ _ (ce u)) hb
              (IsIntegrable0 := iG2)).
    - intros n u. exact (corr_relevel h I2 L4 _ (HasTrChoice0 := ch5)).
    - intros n u. exact (corr_relevel h I3 L5 _ (HasTrChoice0 := ch6)).
    - exact (square_relevel h L6 (HasTrChoice0 := ch7)).
    - exact (square_relevel h L7 (HasTrChoice0 := ch8)).
  Qed.

  (** The same [IsLp], at another universe level (pitfalls.md, Universes). *)
  Lemma islp_lift `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h : R -> R) (I : IsIntegrable lebesgue h)
    (L : IsLp lebesgue 2 h)
    : IsLp lebesgue 2 h.
  Proof.
    pose proof (integrable_lift _ (integrable_square_l2 lebesgue h (IsLp0 := L))) as a.
    pose proof (lift_m h I) as b.
    exact (islp_two_of_square lebesgue h).
  Qed.

  Local Notation cl ch := (choice_lift (ch := ch)).
  Local Notation il h I ch := (integrable_lift h I (HasTrChoice0 := cl ch)).
  Local Notation ll h I L ch := (islp_two_of_square lebesgue h (IsMeasurableMap0 := lift_m h I)
    (IsIntegrable0 := integrable_relevel _ (integrable_square_l2 lebesgue h (IsLp0 := L))
      (ch1 := cl ch) (ch2 := cl ch))).

  Theorem pairing_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (h G : R -> R) `{I : !IsIntegrable lebesgue h}
    `{L : !IsLp lebesgue 2 h} (iG : IsIntegrable lebesgue G) (mG1 mG2 mG3 : IsMeasurableMap G)
    (ng : forall u, 0 ≤ G u)
    (i1 : integral lebesgue G = 1) (S : nat -> R -> R)
    (hS : forall n x, S n x = integral lebesgue (fun u => h (x - en n * u) * G u))
    : Un_cv (fun n => integral lebesgue (fun x => h x * S n x))
        (integral lebesgue (fun x => h x * h x)).
  Proof.
    pose proof (pairing_aux h G (ch1 := cl ch) (ch2 := cl ch) (ch3 := cl ch) (ch4 := cl ch)
                  (ch5 := cl ch) (ch6 := cl ch) (ch7 := cl ch) (ch8 := cl ch)
                  (il h I ch) (il h I ch) (il h I ch) (ll h I L ch) (ll h I L ch) (ll h I L ch)
                  (ll h I L ch) (ll h I L ch) (ll h I L ch) (ll h I L ch)
                  (il G iG ch) (il G iG ch) mG1 ng i1) as t.
    refine (transport (fun z => Un_cv z _) (path_forall _ _ (fun n => _)) t).
    exact (pairing_fubini h G (il G iG ch) mG2 mG3 ng (en n) (S n) (hS n))^.
  Qed.

End GaussL2.
