(** [L∞] of complex-valued functions. A function [g : X -> C] is in
    [L∞ (μ)] when its real and imaginary parts are in real [L∞ (μ)]
    ([IsCLinf]), the shape of [LpComplex.IsCLp], and its essential
    supremum is [‖g‖∞ = ‖ |g| ‖∞] with [|g|] the modulus
    ([clinf_norm]). Since [|g| ≤ |Re g| + |Im g|], [|g|] is in real
    [L∞] ([islinf_cmod]); conversely measurable parts with [|g|] in
    [L∞] give [IsCLinf] ([isclinf_of_cmod]), since
    [|Re g|, |Im g| ≤ |g|]. So each part's norm is at most [‖g‖∞]
    ([linf_norm_re_le], [linf_norm_im_le]), [‖g‖∞] is at most the sum
    of the parts' norms ([clinf_norm_le_parts]), and [‖g‖∞ < ε] once
    both parts' norms are below [ε/2] ([clinf_norm_lt_of_parts]).
    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026),
    Definitions 7.1 and 7.3 (p. 194), read on the rendered page, for
    [F = C] and [p = ∞]. Differences: Axler's [ℒ∞(μ)] asks for [g]
    measurable and [‖g‖∞ < ∞]; here the parts are asked to be in
    [L∞], which [isclinf_of_cmod] shows the same; Axler's infimum is
    over [t > 0], EssentialSup's over [t ≥ 0], which agree.
    Contents:
    1. Complex [L∞] functions
    2. The norm
    3. Examples
    Layer: Measure.
    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Derived Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Complex ComplexModulus.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  AlmostEverywhere EssentialSup LinfIntegrable ComplexIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section ComplexLinf.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  (** * 1. Complex [L∞] functions *)

  Class IsCLinf `{lem : ExcludedMiddle} `{ua : Univalence} (g : X -> C) : Type := {
    clinf_re :: IsLinf mu (fun x => Re (g x)) ;
    clinf_im :: IsLinf mu (fun x => Im (g x)) }.

  Global Instance ishprop_isclinf `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : X -> C) : IsHProp (IsCLinf g).
  Proof. exact (istrunc_equiv_istrunc _ (ltac:(issig) : _ <~> IsCLinf g)). Qed.

  (** [|g| ≤ |Re g| + |Im g|], so a bound for each part bounds [|g|]. *)
  Global Instance islinf_cmod `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      (g : X -> C) `{!IsCLinf g} : IsLinf mu (fun x => Cmod (g x)).
  Proof.
    pose proof (measurable_Cmod_of_parts g) as mc. split; [exact mc |].
    pose proof (linf_bounded mu (f := fun x => Re (g x))) as bf.
    pose proof (linf_bounded mu (f := fun x => Im (g x))) as bg.
    strip_truncations. destruct bf as [s bs], bg as [t bt]. apply tr. exists (s + t).
    pose proof (fst bs). pose proof (fst bt). assert (hst : 0 ≤ s + t) by linarith.
    refine (ess_bound_of_ae mu _ _ hst
              (ae_mono mu _ _ _ (ae_and mu _ _ (ae_of_ess_bound mu _ s bs)
                                    (ae_of_ess_bound mu _ t bt)))).
    intros x [l1 l2]. rewrite (Rabs_right _ (Cmod_nonneg (g x))).
    pose proof (Cmod_le_parts (g x)). linarith.
  Qed.

  (** The converse: measurable parts with [|g|] in [L∞], as in Axler's
      definition, give [IsCLinf]. *)
  Lemma isclinf_of_cmod `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (g : X -> C) `{!IsMeasurableMap (fun x => Re (g x))}
    `{!IsMeasurableMap (fun x => Im (g x))} `{!IsLinf mu (fun x => Cmod (g x))}
    : IsCLinf g.
  Proof.
    pose proof (linf_norm_nonneg mu (fun x => Cmod (g x))) as hM.
    pose proof (linf_ae mu (fun x => Cmod (g x))) as a.
    split.
    - refine (islinf_of_bound mu _ _ hM (ae_mono mu _ _ _ a)).
      intros x l. exact (Rle_trans _ _ _ (Rle_trans _ _ _ (Rabs_Re_le (g x)) (Rle_abs _)) l).
    - refine (islinf_of_bound mu _ _ hM (ae_mono mu _ _ _ a)).
      intros x l. exact (Rle_trans _ _ _ (Rle_trans _ _ _ (Rabs_Im_le (g x)) (Rle_abs _)) l).
  Qed.

  (** * 2. The norm *)

  (** Axler's [‖g‖∞], the essential supremum of [|g|]. *)
  Definition clinf_norm `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (g : X -> C) `{!IsCLinf g} : R := linf_norm mu (fun x => Cmod (g x)).

  Lemma clinf_norm_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (g : X -> C) `{!IsCLinf g} : 0 ≤ clinf_norm g.
  Proof. exact (linf_norm_nonneg mu _). Qed.

  Lemma clinf_ae `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (g : X -> C) `{!IsCLinf g} : ae mu (fun x => Cmod (g x) ≤ clinf_norm g).
  Proof.
    refine (ae_mono mu _ _ _ (linf_ae mu (fun x => Cmod (g x)))).
    intros x l. rewrite (Rabs_right _ (Cmod_nonneg (g x))) in l. exact l.
  Qed.

  Lemma clinf_norm_le_of_ae `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (g : X -> C) `{!IsCLinf g} (t : R) (ht : 0 ≤ t)
    (a : ae mu (fun x => Cmod (g x) ≤ t))
    : clinf_norm g ≤ t.
  Proof.
    refine (linf_norm_le_of_ae mu _ t ht (ae_mono mu _ _ _ a)).
    intros x l. rewrite (Rabs_right _ (Cmod_nonneg (g x))). exact l.
  Qed.

  Lemma linf_norm_re_le `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (g : X -> C) `{!IsCLinf g}
    : linf_norm mu (fun x => Re (g x)) ≤ clinf_norm g.
  Proof.
    refine (linf_norm_le_of_ae mu _ _ (clinf_norm_nonneg g) (ae_mono mu _ _ _ (clinf_ae g))).
    intros x l. exact (Rle_trans _ _ _ (Rabs_Re_le (g x)) l).
  Qed.

  Lemma linf_norm_im_le `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (g : X -> C) `{!IsCLinf g}
    : linf_norm mu (fun x => Im (g x)) ≤ clinf_norm g.
  Proof.
    refine (linf_norm_le_of_ae mu _ _ (clinf_norm_nonneg g) (ae_mono mu _ _ _ (clinf_ae g))).
    intros x l. exact (Rle_trans _ _ _ (Rabs_Im_le (g x)) l).
  Qed.

  Theorem clinf_norm_le_parts `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      (g : X -> C) `{!IsCLinf g}
    : clinf_norm g ≤ linf_norm mu (fun x => Re (g x)) + linf_norm mu (fun x => Im (g x)).
  Proof.
    pose proof (linf_norm_nonneg mu (fun x => Re (g x))).
    pose proof (linf_norm_nonneg mu (fun x => Im (g x))).
    assert (hst : 0 ≤ linf_norm mu (fun x => Re (g x)) + linf_norm mu (fun x => Im (g x)))
      by linarith.
    refine (clinf_norm_le_of_ae g _ hst
              (ae_mono mu _ _ _ (ae_and mu _ _ (linf_ae mu (fun x => Re (g x)))
                                    (linf_ae mu (fun x => Im (g x)))))).
    intros x [l1 l2]. pose proof (Cmod_le_parts (g x)). linarith.
  Qed.

  (** [‖g‖∞ < ε] once both parts' norms are below [ε/2]. *)
  Theorem clinf_norm_lt_of_parts `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      (eps : R) (g : X -> C) `{!IsCLinf g}
    (hr : linf_norm mu (fun x => Re (g x)) < eps / 2)
    (hi : linf_norm mu (fun x => Im (g x)) < eps / 2)
    : clinf_norm g < eps.
  Proof.
    pose proof (clinf_norm_le_parts g).
    pose proof (Rhalf_sum eps).
    linarith.
  Qed.

End ComplexLinf.

(** * 3. Examples *)

Section Examples.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  Example isclinf_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      : IsCLinf mu (fun _ : X => 0).
  Proof. split; exact _. Qed.

  Example clinf_norm_at `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
      (g : X -> C) `{!IsCLinf mu g}
    : clinf_norm mu g = linf_norm mu (fun x => Cmod (g x)) := idpath.

End Examples.
