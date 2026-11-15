(** The Fourier transform of an integrable [f : R -> C] on the line:
    [fourier_transform f t = ∫ f(x) e^{−2πitx} dx]. The character has modulus one and turns sums
    into products, so the transform is bounded by [∫ |f|] ([fourier_transform_bound]). Translation,
    modulation and dilation follow from the invariance of Lebesgue measure ([fourier_translate],
    [fourier_modulate], [fourier_dilate]). Uniform continuity is in Fourier/TransformUniform,
    and the decay at infinity in Fourier/RiemannLebesgueLine.

    Original, following Axler, *Measure, Integration & Real Analysis* (Springer GTM 282, 2020;
    author's PDF dated 12 June 2026), 11.47, 11.49 and 11.55, read in the extracted text.

    Contents:
    1. The character
    2. The transform and its bound
    3. Integrals under translation and dilation
    4. Translation, modulation, dilation
    5. Examples

    Layer: Fourier.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import CRingTactic.
From Quince.Analysis Require Import Continuity TrigSeries TrigIdentities TrigBounds Pi Sqrt
  Complex ComplexModulus ComplexExp.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear LebesgueBorel IntegralTranslate IntegralDilate
  ComplexIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The character *)

Definition fourier_char (t x : R) : C := Cexp (Ci * C_of_R (- (2 * pi * (t * x)))).

Section Character.

  Context `{ExcludedMiddle}.

  Lemma fourier_char_parts (t x : R)
    : fourier_char t x = Build_C (cos (2 * pi * (t * x))) (- sin (2 * pi * (t * x))).
  Proof.
    unfold fourier_char.
    rewrite Cexp_Ci, (fst (sin_cos_neg _)), (snd (sin_cos_neg _)).
    reflexivity.
  Qed.

  Lemma Cmod_fourier_char (t x : R) : Cmod (fourier_char t x) = 1.
  Proof.
    rewrite fourier_char_parts.
    apply Cmod_unit.
    refine (_ @ sin2_cos2 (2 * pi * (t * x))).
    ring_paths.
  Qed.

  (** [e^{−ia} e^{−ib} = e^{−i(a + b)}], at angles [a] and [b]. *)
  Local Lemma angle_mult (a b : R)
    : Build_C (cos (a + b)) (- sin (a + b))
      = Build_C (cos a) (- sin a) * Build_C (cos b) (- sin b).
  Proof.
    rewrite (fst (sin_cos_plus a b)), (snd (sin_cos_plus a b)).
    apply path_C; cbn; ring_paths.
  Qed.

  Lemma fourier_char_plus_r (t x y : R)
    : fourier_char t (x + y) = fourier_char t x * fourier_char t y.
  Proof.
    rewrite !fourier_char_parts, <- angle_mult.
    assert (e : 2 * pi * (t * (x + y)) = 2 * pi * (t * x) + 2 * pi * (t * y)) by ring_paths.
    rewrite e. reflexivity.
  Qed.

  Lemma fourier_char_plus_l (s t x : R)
    : fourier_char (s + t) x = fourier_char s x * fourier_char t x.
  Proof.
    rewrite !fourier_char_parts, <- angle_mult.
    assert (e : 2 * pi * ((s + t) * x) = 2 * pi * (s * x) + 2 * pi * (t * x)) by ring_paths.
    rewrite e. reflexivity.
  Qed.

  Lemma Cconj_fourier_char (t x : R) : Cconj (fourier_char t x) = fourier_char (- t) x.
  Proof.
    rewrite !fourier_char_parts.
    assert (e : 2 * pi * (- t * x) = - (2 * pi * (t * x))) by ring_paths.
    rewrite e, (fst (sin_cos_neg _)), (snd (sin_cos_neg _)).
    reflexivity.
  Qed.

End Character.

Section Transform.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Lemma continuity_pt_fourier_char_re (t x : R)
    : continuity_pt (fun y => Re (fourier_char t y)) x.
  Proof.
    refine (transport (fun g => continuity_pt g x) (path_forall _ _ _)
              (continuity_pt_cos_freq (2 * pi * t) x)).
    intros y. rewrite fourier_char_parts. cbn.
    assert (e : 2 * pi * t * y = 2 * pi * (t * y)) by ring_paths.
    rewrite e. reflexivity.
  Qed.

  Lemma continuity_pt_fourier_char_im (t x : R)
    : continuity_pt (fun y => Im (fourier_char t y)) x.
  Proof.
    refine (transport (fun g => continuity_pt g x) (path_forall _ _ _)
              (continuity_pt_sin_freq (- (2 * pi * t)) x)).
    intros y. rewrite fourier_char_parts. cbn.
    assert (e : - (2 * pi * t) * y = - (2 * pi * (t * y))) by ring_paths.
    rewrite e. exact (fst (sin_cos_neg _)).
  Qed.

  Global Instance measurable_fourier_char_re (t : R)
    : IsMeasurableMap (fun x => Re (fourier_char t x))
    := measurable_of_continuity_pt _ (continuity_pt_fourier_char_re t).

  Global Instance measurable_fourier_char_im (t : R)
    : IsMeasurableMap (fun x => Im (fourier_char t x))
    := measurable_of_continuity_pt _ (continuity_pt_fourier_char_im t).

  (** * 2. The transform and its bound *)

  Definition fourier_transform (f : R -> C) (t : R) : C
    := Cintegral lebesgue (fun x => f x * fourier_char t x).

  Global Instance cintegrable_fourier (f : R -> C) `{!IsCIntegrable lebesgue f} (t : R)
    : IsCIntegrable lebesgue (fun x => f x * fourier_char t x).
  Proof.
    refine (cintegrable_mult_bounded lebesgue f (fourier_char t) 1 _).
    intros x. rewrite Cmod_fourier_char. exact (Rle_refl _).
  Qed.

  Lemma Cmod_mult_fourier_char (z : C) (t x : R) : Cmod (z * fourier_char t x) = Cmod z.
  Proof.
    rewrite Cmod_mult, Cmod_fourier_char. ring_paths.
  Qed.

  Theorem fourier_transform_bound (f : R -> C) `{!IsCIntegrable lebesgue f} (t : R)
    : Cmod (fourier_transform f t) ≤ integral lebesgue (fun x => Cmod (f x)).
  Proof.
    refine (transport (fun u => Cmod (fourier_transform f t) ≤ integral lebesgue u)
              (path_forall _ _ _) (Cmod_Cintegral_le lebesgue _)).
    intros x. exact (Cmod_mult_fourier_char _ _ _).
  Qed.

  Lemma fourier_transform_minus (f g : R -> C) `{!IsCIntegrable lebesgue f}
    `{!IsCIntegrable lebesgue g} (t : R)
    : fourier_transform (fun x => f x - g x) t = fourier_transform f t - fourier_transform g t.
  Proof.
    unfold fourier_transform.
    rewrite <- (Cintegral_minus lebesgue (fun x => f x * fourier_char t x)
                  (fun x => g x * fourier_char t x)).
    apply ap, path_forall. intros x. cring_paths.
  Qed.

  (** * 3. Integrals under translation and dilation *)

  Global Instance cintegrable_translate (b : R) (g : R -> C) `{!IsCIntegrable lebesgue g}
    : IsCIntegrable lebesgue (fun x => g (x - b)).
  Proof.
    split.
    - exact (integrable_translate b (fun x => Re (g x))).
    - exact (integrable_translate b (fun x => Im (g x))).
  Qed.

  Lemma Cintegral_translate (b : R) (g : R -> C) `{!IsCIntegrable lebesgue g}
    : Cintegral lebesgue (fun x => g (x - b)) = Cintegral lebesgue g.
  Proof.
    apply path_C.
    - exact (integral_translate b (fun x => Re (g x))).
    - exact (integral_translate b (fun x => Im (g x))).
  Qed.

  Lemma cintegrable_dilate (c : R) (hc : c <> 0) (g : R -> C) `{!IsCIntegrable lebesgue g}
    : IsCIntegrable lebesgue (fun x => g (c * x)).
  Proof.
    split.
    - exact (integrable_dilate c hc (fun x => Re (g x))).
    - exact (integrable_dilate c hc (fun x => Im (g x))).
  Qed.

  Lemma Cintegral_dilate (c : R) (hc : c <> 0) (g : R -> C) `{!IsCIntegrable lebesgue g}
    : Cintegral lebesgue (fun x => g (c * x)) = C_of_R (/ Rabs c) * Cintegral lebesgue g.
  Proof.
    apply path_C; cbn.
    - rewrite (integral_dilate c hc (fun x => Re (g x))). ring_paths.
    - rewrite (integral_dilate c hc (fun x => Im (g x))). ring_paths.
  Qed.

  (** * 4. Translation, modulation, dilation *)

  Theorem fourier_translate (f : R -> C) `{!IsCIntegrable lebesgue f} (b t : R)
    : fourier_transform (fun x => f (x - b)) t = fourier_char t b * fourier_transform f t.
  Proof.
    unfold fourier_transform.
    rewrite <- (Cintegral_scal lebesgue (fourier_char t b) (fun x => f x * fourier_char t x)).
    pose (G := fun y => fourier_char t b * (f y * fourier_char t y)).
    refine (_ @ Cintegral_translate b G).
    apply ap, path_forall. intros x. unfold G.
    assert (e : fourier_char t x = fourier_char t b * fourier_char t (x - b)).
    { rewrite <- fourier_char_plus_r.
      assert (e : b + (x - b) = x) by ring_paths.
      rewrite e. reflexivity. }
    rewrite e. cring_paths.
  Qed.

  Theorem fourier_modulate (f : R -> C) (b t : R)
    : fourier_transform (fun x => Cconj (fourier_char b x) * f x) t = fourier_transform f (t - b).
  Proof.
    unfold fourier_transform.
    apply ap, path_forall. intros x.
    rewrite Cconj_fourier_char.
    assert (e : t - b = - b + t) by ring_paths.
    rewrite e, fourier_char_plus_l. cring_paths.
  Qed.

  Theorem fourier_dilate (f : R -> C) `{!IsCIntegrable lebesgue f} (b t : R) (hb : b <> 0)
    : fourier_transform (fun x => f (b * x)) t
      = C_of_R (/ Rabs b) * fourier_transform f (t / b).
  Proof.
    unfold fourier_transform.
    refine (_ @ Cintegral_dilate b hb (fun x => f x * fourier_char (t / b) x)).
    apply ap, path_forall. intros x.
    rewrite !fourier_char_parts.
    assert (e : t / b * (b * x) = t * x) by (field_paths; intro q; destruct (hb (Req_paths _ _ q))).
    rewrite e. reflexivity.
  Qed.

End Transform.

(** * 5. Examples *)

Example fourier_char_at_zero `{ExcludedMiddle} (t : R) : fourier_char t 0 = 1.
Proof.
  rewrite fourier_char_parts.
  assert (e : 2 * pi * (t * 0) = 0) by ring_paths.
  rewrite e, cos_0, sin_0.
  apply path_C; cbn; ring_paths.
Qed.

Example fourier_transform_of_zero `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (t : R)
  : fourier_transform (fun _ => 0) t = 0.
Proof.
  unfold fourier_transform.
  assert (e : (fun x => (0 : C) * fourier_char t x) = fun x => C_of_R 0).
  { apply path_forall. intros x. apply path_C; cbn; ring_paths. }
  rewrite e, (Cintegral_of_R lebesgue (fun _ => 0)), (integral_zero lebesgue).
  reflexivity.
Qed.
