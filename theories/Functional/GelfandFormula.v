(** Gelfand's spectral radius formula for a complex Banach algebra, as
    two bounds without roots: [r(a)ⁿ⁺¹ ≤ ‖aⁿ⁺¹‖]
    ([SpectralRadius.gelfand_lower]), and, for every [R₀ > r(a)], some
    [M] with [‖aⁿ‖ ≤ M R₀ⁿ] for all [n] ([gelfand_upper]). Under the
    prime filter principle that [spectral_radius] takes.

    For [|w| r(a) < 1], [1 − w a] is invertible ([disc_invertible]), so
    [h = φ ∘ (1 − w a)⁻¹] is holomorphic on the disc [|w| < 1/R₁] for
    [r(a) < R₁ < R₀] and every bounded functional [φ]
    ([DiscInverse.disc_inverse_deriv]). Its power series about [0] has
    coefficients [φ(aⁿ)], by uniqueness against the series near [0]
    ([DiscInverseSeries.disc_inverse_series]), and Cauchy's estimate on
    the circle [|w| = 1/R₀] bounds them by [M R₀ⁿ], with [M] the bound
    of [‖(1 − w a)⁻¹‖] on that circle
    ([DiscInverseSeries.disc_inverse_circle_bound]), the same for every
    [φ]. A functional norming at [aⁿ] gives [‖aⁿ‖ ≤ M R₀ⁿ].

    Original. This follows Shapiro, MAT520 Lecture Notes (Princeton,
    typeset 2025-12-10), the upper half of the proof of Lemma 6.25
    (Gelfand's formula), pp. 53–54 (p. 54 rendered), read for this file.
    The differences: Shapiro writes
    [aⁿ = −(1/2πi) ∮ zⁿ φ(z) dz] as a Banach-valued contour integral of
    the resolvent on [|z| = R > ‖a‖], deforms the contour to any
    [R > r(a)] and takes norms; here no Banach-valued integral is used.
    The variable [w = 1/z] turns the outside of the circle into a disc,
    a bounded functional turns the resolvent into a scalar holomorphic
    function, and the scalar Cauchy estimate replaces the deformed
    contour; a norming functional
    ([NormingFunctional.norming_functional]) returns to norms, so
    Hahn–Banach, and with it [HasPrimeFilters], enters. Shapiro also
    proves, by Fekete's lemma (his 6.24), that [‖aⁿ‖^{1/n}] converges,
    and states the bounds with [n]-th roots; neither is done here.

    Contents:
    1. Invertibility on the disc
    2. Gelfand's upper bound

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import Power.
From Quince.Hierarchy Require Import Field.
From Quince.Hierarchy Require Import DecField.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import LatticeHom.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Archimedean.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Algebra Require Import AlgebraOver.
From Quince.Analysis Require Import Complex.
From Quince.Analysis Require Import ComplexModulus.
From Quince.Analysis Require Import ComplexSeries.
From Quince.Analysis Require Import ComplexPowerSeries.
From Quince.Analysis Require Import Pi.
From Quince.Complex Require Import CDerivative.
From Quince.Complex Require Import CCircle.
From Quince.Complex Require Import CCoefficient.
From Quince.Complex Require Import CAnalytic.
From Quince.Complex Require Import CPsIdentity.
From Quince.Complex Require Import CWinding.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BanachAlgebra.
From Quince.Functional Require Import BanachSpectrum.
From Quince.Functional Require Import Resolvent.
From Quince.Functional Require Import NormingFunctional.
From Quince.Functional Require Import SpectralRadius.
From Quince.Functional Require Import DiscInverse.
From Quince.Functional Require Import DiscInverseSeries.

Local Open Scope hierarchy_scope.

Section Gelfand.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar C A} (nrm : A -> R)
    `{!IsBanachAlgebra A Cmod nrm} `{!HasPrimeFilters ((A -> R) -> HProp)}.

  (** * 1. Invertibility on the disc *)

  (** [1 − w a] is invertible for [|w| r(a) < 1]: for [w ≠ 0] it is
      [−w (a − w⁻¹ 1)], and [|w⁻¹| > r(a)]. *)
  Lemma disc_invertible (a : A) (w : C) (hw : Cmod w * spectral_radius nrm a < 1)
    : balg_invertible (1 - scalar w a).
  Proof.
    destruct (LEM (w = 0) _) as [e | n].
    - rewrite e, scalar_zero_l, (group_inv_unit (op := plus) (unit := zero) (inv := neg)),
        (monoid_unit_r (op := plus) (unit := zero)).
      exact (balg_invertible_one (A := A)).
    - set (z := / w).
      assert (nz : ~ spectrum a z).
      { intros hz. pose proof (spectrum_le_radius nrm a z hz) as k.
        assert (e1 : Cmod w * Cmod z = 1).
        { rewrite <- Cmod_mult. unfold z. rewrite (decfield_mult_inv w n). exact Cmod_1. }
        pose proof (Rmult_le_compat_l _ _ _ (Cmod_nonneg w) k). linarith. }
      assert (hi : balg_invertible (a - scalar z 1)).
      { destruct (LEM (balg_invertible (a - scalar z 1)) (ishprop_balg_invertible nrm _))
          as [i | ni]; [exact i | destruct (nz ni)]. }
      assert (e : 1 - scalar w a = scalar (- w) (a - scalar z 1)).
      { rewrite scalar_plus_r, scalar_neg_r, <- scalar_mult.
        assert (e2 : - w * z = - 1).
        { unfold z. rewrite <- (decfield_mult_inv w n). cring_paths. }
        rewrite e2, !scalar_neg_l, scalar_one, ring_neg_neg.
        exact (abgroup_comm (op := plus) _ _). }
      rewrite e. refine (balg_invertible_scalar nrm (- w) _ _ hi).
      intros e'. apply n. rewrite <- (ring_neg_neg w), e'.
      exact (group_inv_unit (op := plus) (unit := zero) (inv := neg)).
  Qed.

  (** * 2. Gelfand's upper bound *)

  (** If [1 − w a] is invertible on the disc [|w| < ρ₁] and [‖G‖ ≤ M]
      on the circle [|w| = ρ < ρ₁], then [|φ(aⁿ)| ≤ M / ρⁿ] for every
      bounded functional [φ]: [φ(aⁿ)] is the [n]-th coefficient of
      [φ ∘ G] about [0], and Cauchy's estimate bounds it. *)
  Lemma disc_coef_bound (a : A) (rho rho1 : R) (rho0 : 0 < rho) (rr1 : rho < rho1)
    (dinv : forall w, Cdisc 0 rho1 w -> balg_invertible (1 - scalar w a))
    (M : R) (hM : forall t, 0 ≤ t -> t ≤ 2 * pi -> nrm (disc_inverse nrm a (Ccircle 0 rho t)) ≤ M)
    (phi : A -> C) `{!IsModuleHom (R := C) phi} (hb : forall v, Cmod (phi v) ≤ nrm v) (n : nat)
    : Cmod (phi (npow a n)) ≤ M / pow rho n.
  Proof.
    assert (din : forall t, Cdisc 0 rho1 (Ccircle 0 rho t)).
    { intros t. unfold Cdisc. rewrite (Ccircle_dist 0 rho t (Rlt_le_incl _ _ rho0)). exact rr1. }
    set (h := fun w => phi (disc_inverse nrm a w)).
    set (h' := fun w => phi (disc_inverse nrm a w * (a * disc_inverse nrm a w))).
    assert (hol : holomorphic_on (Cdisc 0 rho1) h h')
      by exact (fun w hw => disc_inverse_deriv nrm a phi hb w (dinv w hw)).
    pose (cont := fun t (_ : 0 ≤ t) (_ : t ≤ 2 * pi)
                  => C_derivable_continuous _ _ _ (hol _ (din t))).
    pose (coef := fun k => (Ccircle_coef h 0 rho rho0 cont k).1).
    pose proof (fun k => (Ccircle_coef h 0 rho rho0 cont k).2) as hc.
    pose proof (holomorphic_analytic h h' 0 rho1 rho rho0 rr1 hol coef hc) as S2.
    pose proof (normed_nonneg (abs := Cmod) a) as a0.
    assert (a1 : 0 < nrm a + 1) by (pose proof Rlt_0_1; linarith).
    set (rho2 := Rmin rho (/ (nrm a + 1))).
    assert (rho20 : 0 < rho2) by (apply Rmin_pos; [exact rho0 | exact (Rinv_pos _ a1)]).
    assert (S1 : forall z, Cmod (z - 0) < rho2
                 -> C_infinite_sum (C_ps_term (fun k => phi (npow a k)) (z - 0)) (h z)).
    { intros z hz. apply (disc_inverse_series nrm a phi hb).
      assert (e : z - 0 = z) by cring_paths. rewrite e in hz.
      pose proof (Rlt_le_trans _ _ _ hz (Rmin_r _ _)) as k.
      pose proof (Rmult_lt_compat_r _ _ _ a1 k) as k'.
      assert (i : / (nrm a + 1) * (nrm a + 1) = 1).
      { apply decfield_inv_l. intros e'. rewrite e' in a1. linarith. }
      rewrite i in k'.
      assert (q : Cmod z * (nrm a + 1) = Cmod z * nrm a + Cmod z) by cring_paths.
      pose proof (Cmod_nonneg z). linarith. }
    pose proof (C_ps_unique _ _ rho2 rho20 0 h S1
                  (fun z hz => S2 z (Rlt_le_trans _ _ _ hz (Rmin_l _ _))) n) as U.
    pose proof (cauchy_estimate h 0 rho M rho0 n _ (hc n)
                  (fun t h0 h1 => Rle_trans _ _ _ (hb _) (hM t h0 h1))) as E.
    cbn beta in U. change (Ccircle_coef h 0 rho rho0 cont n).1 with (coef n) in E.
    rewrite <- U in E. exact E.
  Qed.

  (** [‖aⁿ‖ ≤ M R₀ⁿ] for [R₀ > r(a)]: the upper half of Shapiro's
      Lemma 6.25. *)
  Theorem gelfand_upper (a : A) (R0 : R) (hR : spectral_radius nrm a < R0)
    : merely {M : R & prod (0 ≤ M) (forall n, nrm (npow a n) ≤ M * pow R0 n)}.
  Proof.
    pose proof (spectral_radius_nonneg nrm a) as r0.
    set (r := spectral_radius nrm a) in *.
    assert (R00 : 0 < R0) by linarith.
    set (R1 := (r + R0) / 2).
    assert (e2 : 2 * R1 = r + R0)
      by (unfold R1; cfield_paths; pose proof Rlt_0_1; intros e; linarith).
    assert (rR1 : r < R1) by linarith.
    assert (R1R0 : R1 < R0) by linarith.
    assert (R10 : 0 < R1) by linarith.
    set (rho := / R0). set (rho1 := / R1).
    assert (rho0 : 0 < rho) by exact (Rinv_pos _ R00).
    assert (rr1 : rho < rho1) by exact (Rinv_lt_contravar _ _ R10 R1R0).
    assert (eR0 : rho * R0 = 1) by (unfold rho; cfield_lra).
    assert (eR1 : rho1 * R1 = 1) by (unfold rho1; cfield_lra).
    assert (dinv : forall w, Cdisc 0 rho1 w -> balg_invertible (1 - scalar w a)).
    { intros w hw. apply disc_invertible. unfold Cdisc in hw.
      assert (e : w - 0 = w) by cring_paths. rewrite e in hw.
      pose proof (Rmult_le_compat_l _ _ _ (Cmod_nonneg w) (Rlt_le_incl _ _ rR1)).
      pose proof (Rmult_lt_compat_r _ _ _ R10 hw) as m'. rewrite eR1 in m'. linarith. }
    assert (din : forall t, Cdisc 0 rho1 (Ccircle 0 rho t)).
    { intros t. unfold Cdisc. rewrite (Ccircle_dist 0 rho t (Rlt_le_incl _ _ rho0)). exact rr1. }
    pose proof (disc_inverse_circle_bound nrm a rho rho0 (fun t _ _ => dinv _ (din t))) as m.
    strip_truncations. destruct m as [M [M0 hM]].
    apply tr. exists M. split; [exact M0 |]. intros n.
    assert (ep : M / pow rho n = M * pow R0 n).
    { assert (e1 : pow rho n * pow R0 n = 1)
        by (rewrite <- pow_mult_distrib, eR0; exact (pow_1_l n)).
      pose proof (pow_lt rho n rho0) as p.
      transitivity (M / pow rho n * (pow rho n * pow R0 n)).
      - rewrite e1. cring_paths.
      - cfield_paths. intros e. rewrite e in p. linarith. }
    destruct (LEM (nrm (npow a n) = 0) _) as [z | nz].
    { rewrite z. exact (Rmult_le_pos _ _ M0 (pow_le _ _ (Rlt_le_incl _ _ R00))). }
    assert (hx : npow a n <> 0)
      by (intros e; apply nz; rewrite e; exact (normed_norm_zero Cmod nrm)).
    pose proof (norming_functional nrm (npow a n) hx) as m. strip_truncations.
    destruct m as [phi [[hphi hx'] hb]].
    pose proof (disc_coef_bound a rho rho1 rho0 rr1 dinv M hM phi hb n) as E.
    rewrite hx', Cmod_C_of_R, (Rabs_pos_eq _ (normed_nonneg (abs := Cmod) _)), ep in E.
    exact E.
  Qed.

End Gelfand.
