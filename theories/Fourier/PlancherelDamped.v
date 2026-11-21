(** The damped Plancherel identity: with [G] the Gaussian and [K_e] its dilation,
    [fourier_multiplication] at [φ(t) = G(e t) conj f̂(t)], together with [fourier_gauss_damped],
    gives [∫ |f̂(t)|² G(e t) dt = ∫ f(x) conj (f ∗ K_e)(x) dx] in real parts ([plancherel_damped]).
    The parts of [f̂] are measurable ([measurable_fourier_re], [measurable_fourier_im]).

    Original, the first step of [Fourier/Plancherel].

    Contents:
    1. The transform is measurable
    2. The damped identity
    3. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Complex ComplexModulus.
From Quince.Measure Require Import MeasurableMap Borel ExtendedReal ExtendedArith ExtendedSeries
  Measure MeasurableReal Integral Integrable IntegralLinear LebesgueBorel ComplexIntegral.
From Quince.Fourier Require Import Transform Multiplication Gaussian GaussKernel GaussApprox
  GaussL2 Inversion TransformUniform.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section PlancherelDamped.

  Local Notation en n := (/ INR (S n)).

  (** * 1. The transform is measurable *)

  Local Lemma continuity_part `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> C) `{!IsCIntegrable lebesgue f} `{HasTrChoice 0 nat}
    (p : C -> R) (hp : forall z w, Rdist (p z) (p w) ≤ Cmod (z - w)) (t : R)
    : continuity_pt (fun s => p (fourier_transform f s)) t.
  Proof.
    intros eps pe.
    pose proof (fourier_transform_uniform f eps pe) as k. strip_truncations.
    destruct k as [d [pd kd]].
    refine (tr (d; (pd, fun s _ hs => _))).
    exact (Rle_lt_trans _ _ _ (hp _ _) (kd s t hs)).
  Qed.

  Lemma measurable_fourier_re `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (f : R -> C) `{!IsCIntegrable lebesgue f}
    : IsMeasurableMap (fun t => Re (fourier_transform f t)).
  Proof.
    refine (measurable_of_continuity_pt _ (continuity_part f Re _)).
    intros z w. exact (Rabs_Re_le (z - w)).
  Qed.

  Lemma measurable_fourier_im `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (f : R -> C) `{!IsCIntegrable lebesgue f}
    : IsMeasurableMap (fun t => Im (fourier_transform f t)).
  Proof.
    refine (measurable_of_continuity_pt _ (continuity_part f Im _)).
    intros z w. exact (Rabs_Im_le (z - w)).
  Qed.

  (** * 2. The damped identity *)

  (** The conjugate of a complex integral. *)
  Local Lemma Cconj_Cintegral `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> C)
    : Cconj (Cintegral lebesgue g) = Cintegral lebesgue (fun t => Cconj (g t)).
  Proof.
    apply path_C.
    - reflexivity.
    - cbn. exact (integral_opp lebesgue _)^.
  Qed.

  Local Lemma damped_conj `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : C) (r : R)
    : Cconj (a * C_of_R r * Cconj b) = C_of_R r * Cconj a * b.
  Proof. apply path_C; cbn; cring_paths. Qed.

  Local Lemma damped_re `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : C) (r : R)
    : Re (a * (C_of_R r * Cconj a)) = C_norm_sq a * r.
  Proof. unfold C_norm_sq. cbn. cring_paths. Qed.

  Local Lemma pair_re `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : C) : Re (a * Cconj b) = Re a * Re b + Im a * Im b.
  Proof. cbn. cring_paths. Qed.

  (** The function that [fourier_multiplication] pairs with [f̂]. *)
  Local Definition damp `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> C) (e t : R) : C
    := C_of_R (gaussian (e * t)) * Cconj (fourier_transform f t).

  Local Lemma cintegrable_damp `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (f : R -> C) `{!IsCIntegrable lebesgue f}
    (e : R) (he : 0 < e)
    : IsCIntegrable lebesgue (damp f e).
  Proof.
    pose proof (cintegrable_of_R lebesgue gaussian) as iG.
    pose proof (cintegrable_dilate e (Rlt_neq _ he) (fun y => C_of_R (gaussian y))) as iD.
    pose proof (measurable_fourier_re f) as mr.
    pose proof (measurable_fourier_im f) as mi.
    pose proof (measurable_real_opp (fun t => Im (fourier_transform f t))) as mo.
    refine (cintegrable_mult_bounded lebesgue (fun t => C_of_R (gaussian (e * t)))
              (fun t => Cconj (fourier_transform f t))
              (integral lebesgue (fun x => Cmod (f x))) (fun t => _)
              (IsMeasurableMap0 := mr) (IsMeasurableMap1 := mo)).
    rewrite Cmod_conj. exact (fourier_transform_bound f t).
  Qed.

  Local Lemma fourier_damp `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (f : R -> C) `{!IsCIntegrable lebesgue f}
    (e x : R) (he : 0 < e)
    : fourier_transform (damp f e) x = Cconj (gauss_smooth f e x).
  Proof.
    rewrite <- (fourier_gauss_damped f e x he), Cconj_Cintegral.
    unfold fourier_transform, damp. apply ap, path_forall. intros t.
    rewrite damped_conj, (fourier_char_comm t x). reflexivity.
  Qed.

  Theorem plancherel_damped `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (f : R -> C) `{!IsCIntegrable lebesgue f}
    (e : R) (he : 0 < e)
    : integral lebesgue (fun t => C_norm_sq (fourier_transform f t) * gaussian (e * t))
      = integral lebesgue
          (fun x => Re (f x) * Re (gauss_smooth f e x) + Im (f x) * Im (gauss_smooth f e x)).
  Proof.
    pose proof (cintegrable_damp f e he) as ic.
    pose proof (ap Re (fourier_multiplication f (damp f e))) as t.
    unfold Cintegral in t. cbn [Re] in t.
    refine (_ @ t @ _).
    - apply ap, path_forall. intros s. exact (damped_re _ _)^.
    - apply ap, path_forall. intros x.
      rewrite (fourier_damp f e x he). exact (pair_re _ _).
  Qed.

  (** * 3. Examples *)

  Example damp_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> C) (e t : R)
    : damp f e t = C_of_R (gaussian (e * t)) * Cconj (fourier_transform f t)
    := idpath.

End PlancherelDamped.
