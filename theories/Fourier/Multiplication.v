(** The multiplication formula for the Fourier transform: for integrable [f] and [g],
    [∫ f̂(t) g(t) dt = ∫ f(t) ĝ(t) dt] ([fourier_multiplication]). Both sides are the iterated
    integrals of [f(x) g(t) e^{−2πitx}], which is integrable on [R × R] as an integrable product
    times a bounded measurable function, so Fubini applies.

    Original, following Axler, *Measure, Integration & Real Analysis* (Springer GTM 282, 2020;
    author's PDF dated 12 June 2026), 11.59, read in the extracted text.

    Contents:
    1. The character on the plane
    2. The formula

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Complex ComplexModulus.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal LebesgueBorel ProductSigma ProductMeasure ProductSigmaFinite LebesgueVec
  ComplexIntegral ComplexFubini.
From Quince.Fourier Require Import Transform.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

Section Multiplication.

  Context `{HasTrChoice 0 nat}.

  (** * 1. The character on the plane *)

  Lemma fourier_char_comm `{lem : ExcludedMiddle} `{ua : Univalence}
      (t x : R) : fourier_char t x = fourier_char x t.
  Proof.
    unfold fourier_char.
    assert (e : t * x = x * t) by cring_paths.
    rewrite e. reflexivity.
  Qed.

  Local Lemma fourier_char_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (t x : R) : fourier_char t x = fourier_char 1 (t * x).
  Proof.
    unfold fourier_char.
    assert (e : 1 * (t * x) = t * x) by cring_paths.
    rewrite e. reflexivity.
  Qed.

  Local Lemma measurable_plane_mult `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsMeasurableMap (fun p : R * R => snd p * fst p).
  Proof.
    pose proof (measurable_fst (X := R) (Y := R)) as a.
    pose proof (measurable_snd (X := R) (Y := R)) as b.
    exact (measurable_real_mult (@snd R R) (@fst R R)).
  Qed.

  Local Instance measurable_plane_char_re `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsMeasurableMap (fun p : R * R => Re (fourier_char (snd p) (fst p))).
  Proof.
    pose proof measurable_plane_mult.
    pose proof (measurable_compose (fun p : R * R => snd p * fst p)
                  (fun u => Re (fourier_char 1 u))) as c.
    refine (transport IsMeasurableMap (path_forall _ _ _) c).
    intros p. exact (ap Re (fourier_char_one _ _))^.
  Qed.

  Local Instance measurable_plane_char_im `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsMeasurableMap (fun p : R * R => Im (fourier_char (snd p) (fst p))).
  Proof.
    pose proof measurable_plane_mult.
    pose proof (measurable_compose (fun p : R * R => snd p * fst p)
                  (fun u => Im (fourier_char 1 u))) as c.
    refine (transport IsMeasurableMap (path_forall _ _ _) c).
    intros p. exact (ap Im (fourier_char_one _ _))^.
  Qed.

  (** * 2. The formula *)

  Theorem fourier_multiplication `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : R -> C) `{!IsCIntegrable lebesgue f}
    `{!IsCIntegrable lebesgue g}
    : Cintegral lebesgue (fun t => fourier_transform f t * g t)
      = Cintegral lebesgue (fun t => f t * fourier_transform g t).
  Proof.
    pose proof (ismeasure_prod_measure_sf lebesgue lebesgue exhaustion_lebesgue) as ip.
    pose proof (cintegrable_prod_mult lebesgue lebesgue exhaustion_lebesgue f g) as i0.
    pose (F := fun p : R * R => f (fst p) * g (snd p) * fourier_char (snd p) (fst p)).
    assert (iF : IsCIntegrable (prod_measure lebesgue lebesgue) F).
    { refine (cintegrable_mult_bounded (prod_measure lebesgue lebesgue) _
                (fun p => fourier_char (snd p) (fst p)) 1 _).
      intros p. rewrite Cmod_fourier_char. exact (Rle_refl _). }
    assert (l : forall t, fourier_transform f t * g t = Cintegral lebesgue (fun x => F (x, t))).
    { intros t. unfold fourier_transform.
      assert (e : (fun x => F (x, t)) = fun x => g t * (f x * fourier_char t x)).
      { apply path_forall. intros x. unfold F. cbn [fst snd]. cring_paths. }
      rewrite e, (Cintegral_scal lebesgue (g t) (fun x => f x * fourier_char t x)).
      cring_paths. }
    assert (r : forall x, f x * fourier_transform g x = Cintegral lebesgue (fun t => F (x, t))).
    { intros x. unfold fourier_transform.
      assert (e : (fun t => F (x, t)) = fun t => f x * (g t * fourier_char x t)).
      { apply path_forall. intros t. unfold F. cbn [fst snd].
        rewrite (fourier_char_comm t x). cring_paths. }
      rewrite e, (Cintegral_scal lebesgue (f x) (fun t => g t * fourier_char x t)).
      reflexivity. }
    refine (ap _ (path_forall _ _ l) @ _ @ (ap _ (path_forall _ _ r))^).
    exact (Cintegral_fubini lebesgue lebesgue exhaustion_lebesgue exhaustion_lebesgue F)^.
  Qed.

End Multiplication.
