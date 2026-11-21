(** Fourier inversion almost everywhere ([fourier_inversion]): if [f] and [f̂] are integrable, then
    [f x = ∫ f̂(t) e^{2πixt} dt] for almost every [x]. So the transform is injective on [L¹]
    ([fourier_injective]).

    At every [x], the smoothing of each part of [f] tends to that part of the inverse transform
    ([smooth_cv_inverse_re], [smooth_cv_inverse_im]). It also tends to the part of [f] in [L¹]
    ([gauss_approx_l1_real]), so along a subsequence almost everywhere ([ae_subseq_of_l1_cv]).

    Original, following Axler, *Measure, Integration & Real Analysis* (Springer GTM 282, 2020;
    author's PDF dated 12 June 2026), 11.76 and 11.80, with the Gaussian in place of the Poisson
    kernel.

    Contents:
    1. Each part
    2. Inversion and injectivity

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Inequalities.
From Quince.Analysis Require Import Sequences MonotoneSubsequence Complex ComplexModulus.
From Quince.Measure Require Import Borel Integrable AlmostEverywhere LebesgueBorel L1Subsequence
  ComplexIntegral ShearedPlane.
From Quince.Fourier Require Import Transform GaussKernel GaussL1 Inversion.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section InversionAE.

  Local Notation en n := (/ INR (S n)).

  (** * 1. Each part *)

  (** A real [h] whose smoothing tends to [v x] at every [x] agrees with [v] almost everywhere. *)
  Lemma ae_eq_of_smooth_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h v : R -> R) `{!IsIntegrable lebesgue h}
    (hv : forall x, Un_cv (fun n => integral lebesgue (fun s => h s * gauss_kernel (en n) (x - s)))
                      (v x))
    : ae_eq lebesgue h v.
  Proof.
    pose (F := fun n x => integral lebesgue (fun s => h s * gauss_kernel (en n) (x - s))).
    assert (iF : forall n, IsIntegrable lebesgue (F n))
      by exact (fun n => integrable_smooth_real h (en n) (Rinv_pos _ (INR_S_pos n))).
    pose proof (ae_subseq_of_l1_cv lebesgue F h (gauss_approx_l1_real h)
                  (IsIntegrable0 := integrable_lift h IsIntegrable0
                                      (HasTrChoice0 := choice_relevel (ch := HasTrChoice0))))
      as sub.
    destruct sub as [phi [hphi ha]].
    refine (ae_mono lebesgue _ _ (fun x c => _) ha).
    exact (UL_sequence _ _ _ c
             (Un_cv_subseq _ _ phi (increasing_index_ge phi hphi) (hv x))).
  Qed.

  (** * 2. Inversion and injectivity *)

  Local Lemma fourier_inversion_aux `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch1 : HasTrChoice 0 nat} `{ch2 : HasTrChoice 0 nat}
    (f : R -> C) `{!IsCIntegrable lebesgue f} `{!IsCIntegrable lebesgue (fourier_transform f)}
    : ae_eq lebesgue f
        (fun x => Cintegral lebesgue (fun t => fourier_transform f t * Cconj (fourier_char t x))).
  Proof.
    assert (c1 : IsCIntegrable lebesgue f).
    { split; exact (integrable_relevel _ _ (ch1 := ch1) (ch2 := choice_lift (ch := ch1))). }
    assert (c2 : IsCIntegrable lebesgue (fourier_transform f)).
    { split; exact (integrable_relevel _ _ (ch1 := ch1) (ch2 := choice_lift (ch := ch1))). }
    pose proof (ae_eq_of_smooth_cv (fun y => Re (f y)) _
                  (IsIntegrable0 := integrable_relevel _ _ (ch1 := ch1)
                     (ch2 := choice_lift (ch := ch1)))
                  (smooth_cv_inverse_re f (IsCIntegrable0 := c1) (IsCIntegrable1 := c2))) as ar.
    pose proof (ae_eq_of_smooth_cv (fun y => Im (f y)) _
                  (IsIntegrable0 := integrable_relevel _ _ (ch1 := ch1)
                     (ch2 := choice_lift (ch := ch1)))
                  (smooth_cv_inverse_im f (IsCIntegrable0 := c1) (IsCIntegrable1 := c2))) as ai.
    refine (ae_mono lebesgue _ _ (fun x e => _) (ae_and lebesgue _ _ ar ai)).
    exact (path_C _ _ (fst e) (snd e)).
  Qed.

  Theorem fourier_inversion `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (f : R -> C) `{!IsCIntegrable lebesgue f}
    `{!IsCIntegrable lebesgue (fourier_transform f)}
    : ae_eq lebesgue f
        (fun x => Cintegral lebesgue (fun t => fourier_transform f t * Cconj (fourier_char t x))).
  Proof.
    exact (fourier_inversion_aux f (ch1 := choice_relevel (ch := HasTrChoice0))
             (ch2 := choice_relevel (ch := HasTrChoice0))).
  Qed.

  Corollary fourier_injective `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (f : R -> C) `{!IsCIntegrable lebesgue f}
    (h0 : forall t, fourier_transform f t = 0)
    : ae_eq lebesgue f (fun _ => 0).
  Proof.
    assert (e0 : fourier_transform f = fun _ => 0) by exact (path_forall _ _ h0).
    assert (ih : IsCIntegrable lebesgue (fourier_transform f)).
    { rewrite e0. pose proof (cintegrable_of_R lebesgue (fun _ : R => 0)) as i.
      exact i. }
    refine (ae_mono lebesgue _ _ (fun x e => e @ _) (fourier_inversion f)).
    rewrite e0.
    apply path_C.
    - refine (ap (integral lebesgue) (path_forall _ (fun _ => 0) (fun t => _))
              @ integral_zero lebesgue).
      cbn. cring_paths.
    - refine (ap (integral lebesgue) (path_forall _ (fun _ => 0) (fun t => _))
              @ integral_zero lebesgue).
      cbn. cring_paths.
  Qed.

End InversionAE.
