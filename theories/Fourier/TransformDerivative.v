(** If [f] and [x f(x)] are integrable, the Fourier transform of [f] is differentiable, with
    [(f̂)′(t) = −2πi ĝ(t)] for [g(x) = x f(x)] ([fourier_deriv]). The character's derivative in
    [t] has modulus [2π |x|] ([derivable_char_parts]), so [2π |x f(x)|] dominates the difference
    quotients and Measure/DerivableIntegral applies to each part.

    Original, following Axler, *Measure, Integration & Real Analysis* (Springer GTM 282, 2020;
    author's PDF dated 12 June 2026), 11.50, for the statement; continuity of the derivative,
    which he also states, is Fourier/TransformUniform's [fourier_transform_uniform] for [g].

    Contents:
    1. The character's derivative
    2. The transform's derivative
    3. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import Derivatives TrigSeries TrigDerivative Pi Complex ComplexModulus.
From Quince.Measure Require Import SigmaAlgebra Borel ExtendedReal Measure MeasurableReal
  Integrable IntegralLinear LebesgueBorel ComplexIntegral DerivableIntegral.
From Quince.Probability Require Import NormalTrig.
From Quince.Fourier Require Import Transform.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section TransformDerivative.

  Context `{HasTrChoice 0 nat}.

  (** * 1. The character's derivative *)

  Lemma derivable_char_parts `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) (s x : R)
    : prod (derivable_pt_lim (fun u => Re (z * fourier_char u x)) s
              (2 * pi * Im (C_of_R x * z * fourier_char s x)))
           (derivable_pt_lim (fun u => Im (z * fourier_char u x)) s
              (- (2 * pi) * Re (C_of_R x * z * fourier_char s x))).
  Proof.
    pose (w := 2 * pi * x).
    assert (ang : forall u, 2 * pi * (u * x) = u * w) by (intro u; unfold w; cring_paths).
    pose proof (derivable_trig_scale cos (fun y => - sin y) derivable_pt_lim_cos s w) as dc.
    pose proof (derivable_trig_scale sin cos derivable_pt_lim_sin s w) as ds.
    assert (pr : forall u, Re (z * fourier_char u x) = Re z * cos (u * w) + Im z * sin (u * w)).
    { intro u. rewrite fourier_char_parts, ang. cbn. cring_paths. }
    assert (qr : forall u,
               Im (z * fourier_char u x) = Im z * cos (u * w) + - Re z * sin (u * w)).
    { intro u. rewrite fourier_char_parts, ang. cbn. cring_paths. }
    rewrite (path_forall _ _ pr), (path_forall _ _ qr).
    split.
    - refine (transport (derivable_pt_lim _ s) _
                (derivable_pt_lim_plus _ _ s _ _ (derivable_pt_lim_scal (Re z) _ s _ dc)
                   (derivable_pt_lim_scal (Im z) _ s _ ds))).
      rewrite fourier_char_parts, ang. cbn. unfold w. cring_paths.
    - refine (transport (derivable_pt_lim _ s) _
                (derivable_pt_lim_plus _ _ s _ _ (derivable_pt_lim_scal (Im z) _ s _ dc)
                   (derivable_pt_lim_scal (- Re z) _ s _ ds))).
      rewrite fourier_char_parts, ang. cbn. unfold w. cring_paths.
  Qed.

  (** * 2. The transform's derivative *)

  Theorem fourier_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> C) `{!IsCIntegrable lebesgue f}
    `{!IsCIntegrable lebesgue (fun x => C_of_R x * f x)} (t : R)
    : prod (derivable_pt_lim (fun s => Re (fourier_transform f s)) t
              (Re (- (C_of_R (2 * pi) * Ci) * fourier_transform (fun x => C_of_R x * f x) t)))
           (derivable_pt_lim (fun s => Im (fourier_transform f s)) t
              (Im (- (C_of_R (2 * pi) * Ci) * fourier_transform (fun x => C_of_R x * f x) t))).
  Proof.
    pose proof (cintegrable_fourier (fun x => C_of_R x * f x) t) as ig.
    pose proof (cintegrable_re lebesgue (g := fun x => C_of_R x * f x * fourier_char t x)) as ire.
    pose proof (cintegrable_im lebesgue (g := fun x => C_of_R x * f x * fourier_char t x)) as iim.
    pose proof (integrable_scal lebesgue (2 * pi) (fun x => Cmod (C_of_R x * f x))) as ib.
    assert (two_pi : 0 ≤ 2 * pi)
      by exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 pi_pos)).
    assert (bd : forall c p s x, Rabs c = 2 * pi
                 -> Rabs p ≤ Cmod (C_of_R x * f x * fourier_char s x)
                 -> Rabs (c * p) ≤ 2 * pi * Cmod (C_of_R x * f x)).
    { intros c p s x hc hp. rewrite Rabs_mult, hc.
      rewrite Cmod_mult_fourier_char in hp. exact (Rmult_le_compat_l _ _ _ two_pi hp). }
    assert (a1 : Rabs (2 * pi) = 2 * pi) by exact (Rabs_pos_eq _ two_pi).
    assert (a2 : Rabs (- (2 * pi)) = 2 * pi) by (rewrite Rabs_Ropp; exact a1).
    split.
    - pose proof (derivable_integral lebesgue (fun s x => Re (f x * fourier_char s x))
                    (fun s x => 2 * pi * Im (C_of_R x * f x * fourier_char s x)) t
                    (fun s => cintegrable_re lebesgue (g := fun x => f x * fourier_char s x))
                    (fun s x => fst (derivable_char_parts (f x) s x))
                    (fun x => 2 * pi * Cmod (C_of_R x * f x)) 1 Rlt_0_1
                    (fun s x _ => bd _ _ s x a1 (Rabs_Im_le _))) as [_ d].
      refine (transport (derivable_pt_lim _ t) _ d).
      rewrite (integral_scal lebesgue (2 * pi)
                 (fun x => Im (C_of_R x * f x * fourier_char t x))).
      unfold fourier_transform, Cintegral. cbn. cring_paths.
    - pose proof (derivable_integral lebesgue (fun s x => Im (f x * fourier_char s x))
                    (fun s x => - (2 * pi) * Re (C_of_R x * f x * fourier_char s x)) t
                    (fun s => cintegrable_im lebesgue (g := fun x => f x * fourier_char s x))
                    (fun s x => snd (derivable_char_parts (f x) s x))
                    (fun x => 2 * pi * Cmod (C_of_R x * f x)) 1 Rlt_0_1
                    (fun s x _ => bd _ _ s x a2 (Rabs_Re_le _))) as [_ d].
      refine (transport (derivable_pt_lim _ t) _ d).
      rewrite (integral_scal lebesgue (- (2 * pi))
                 (fun x => Re (C_of_R x * f x * fourier_char t x))).
      unfold fourier_transform, Cintegral. cbn. cring_paths.
  Qed.

  (** * 3. Examples *)

  (** At [t = 0] the character's real part [cos 0] has derivative [0] when [z = 1]: the
      derivative is [2π Im (x · 1)], and [Im x] is [0]. *)
  Example derivable_char_re_0 `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
    : derivable_pt_lim (fun u => Re (1 * fourier_char u x)) 0
        (2 * pi * Im (C_of_R x * 1 * fourier_char 0 x))
    := fst (derivable_char_parts 1 0 x).

End TransformDerivative.
