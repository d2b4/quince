(** [L∞] is closed under the vector operations, and its norm is a
    seminorm. Each operation turns essential bounds of its arguments
    into one of its result: [0] for zero, the same bound for negation and
    absolute value, [|c| t] for [c f], [s + t] for [f + g]. Since the
    essential supremum is attained almost everywhere, the same
    pointwise bounds give [‖- f‖∞ = ‖f‖∞], [‖c f‖∞ = |c| ‖f‖∞] and
    [‖f + g‖∞ ≤ ‖f‖∞ + ‖g‖∞].

    Re-proved from FormalML ProbTheory/RandomVariableLinf
    ([IsLinfty_const], [IsLinfty_scale], [IsLinfty_abs], [IsLinfty_plus],
    [Linfty_norm_scale], [Linfty_norm_abs], [Linfty_norm_opp],
    [Linfty_norm_minkowski]; the module names no author; IBM's FormalML
    project).
    Changes: over any [[0, ∞]]-valued measure; the bounds carried by
    [ae] in place of FormalML's [almostR2]; the scaling law proved by
    dividing by [|c|] rather than through [Glb_Rbar]; of the constants
    only [0], where [IsLinfty_const] takes any ([islinf_of_bound] gives
    one at the bound [|c|]).

    Contents:
    1. Closure
    2. The norm

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/RandomVariableLinf
    (`IsLinfty_scale`, `IsLinfty_plus`, `Linfty_norm_scale`,
    `Linfty_norm_minkowski`, lines 650-1000 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 2634 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable AlmostEverywhere EssentialSup.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section LinfIntegrable.

  (** * 1. Closure *)

  Lemma islinf_of_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f : X -> R) `{!IsMeasurableMap f} (t : R) (ht : 0 ≤ t)
    (a : ae mu (fun x => Rabs (f x) ≤ t))
    : IsLinf mu f.
  Proof. split; [exact _ |]. exact (tr (t; ess_bound_of_ae mu f t ht a)). Qed.

  Global Instance islinf_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} : IsLinf mu (fun _ : X => 0).
  Proof.
    refine (islinf_of_bound mu _ 0 (Rle_refl 0) (ae_of_all mu _ _)). intros x.
    rewrite Rabs_R0. exact (Rle_refl 0).
  Qed.

  Example islinf_zero_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      : linf_norm mu (fun _ : X => 0) = 0.
  Proof. exact (linf_norm_of_ae_zero mu _ (ae_eq_refl mu _)). Qed.

  Global Instance islinf_opp `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f : X -> R) `{!IsLinf mu f} : IsLinf mu (fun x => - f x).
  Proof.
    split; [exact _ |]. refine (Trunc_functor _ _ (linf_bounded mu (f := f))).
    intros [t b]. exists t. refine (ess_bound_of_ae mu _ t (fst b) (ae_mono mu _ _ _ (ae_of_ess_bound mu f t b))).
    intros x l. rewrite Rabs_Ropp. exact l.
  Qed.

  Global Instance islinf_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f : X -> R) `{!IsLinf mu f} : IsLinf mu (fun x => Rabs (f x)).
  Proof.
    split; [exact _ |]. refine (Trunc_functor _ _ (linf_bounded mu (f := f))).
    intros [t b]. exists t. refine (ess_bound_of_ae mu _ t (fst b) (ae_mono mu _ _ _ (ae_of_ess_bound mu f t b))).
    intros x l. rewrite Rabs_Rabsolu. exact l.
  Qed.

  Global Instance islinf_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (c : R) (f : X -> R) `{!IsLinf mu f} : IsLinf mu (fun x => c * f x).
  Proof.
    split; [exact _ |]. refine (Trunc_functor _ _ (linf_bounded mu (f := f))).
    intros [t b]. exists (Rabs c * t).
    refine (ess_bound_of_ae mu _ _ (Rmult_le_pos _ _ (Rabs_pos c) (fst b))
              (ae_mono mu _ _ _ (ae_of_ess_bound mu f t b))).
    intros x l. rewrite Rabs_mult. exact (Rmult_le_compat_l _ _ _ (Rabs_pos c) l).
  Qed.

  Global Instance islinf_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f g : X -> R) `{!IsLinf mu f} `{!IsLinf mu g}
    : IsLinf mu (fun x => f x + g x).
  Proof.
    split; [exact _ |].
    pose proof (linf_bounded mu (f := f)) as bf.
    pose proof (linf_bounded mu (f := g)) as bg.
    strip_truncations. destruct bf as [s bs], bg as [t bt]. apply tr. exists (s + t).
    pose proof (fst bs). pose proof (fst bt). assert (hst : 0 ≤ s + t) by linarith.
    refine (ess_bound_of_ae mu _ _ hst
              (ae_mono mu _ _ _ (ae_and mu _ _ (ae_of_ess_bound mu f s bs)
                                    (ae_of_ess_bound mu g t bt)))).
    intros x [l1 l2]. pose proof (Rabs_triang (f x) (g x)). linarith.
  Qed.

  Global Instance islinf_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f g : X -> R) `{!IsLinf mu f} `{!IsLinf mu g}
    : IsLinf mu (fun x => f x - g x)
    := islinf_plus mu f (fun x => - g x).

  (** * 2. The norm *)

  Lemma linf_norm_opp `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (f : X -> R) `{!IsLinf mu f}
    : linf_norm mu (fun x => - f x) = linf_norm mu f.
  Proof.
    apply Rle_antisym.
    - refine (linf_norm_le_of_ae mu _ _ (linf_norm_nonneg mu f) (ae_mono mu _ _ _ (linf_ae mu f))).
      intros x l. rewrite Rabs_Ropp. exact l.
    - refine (linf_norm_le_of_ae mu _ _ (linf_norm_nonneg mu _)
                (ae_mono mu _ _ _ (linf_ae mu (fun x => - f x)))).
      intros x l. rewrite Rabs_Ropp in l. exact l.
  Qed.

  Lemma linf_norm_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (f : X -> R) `{!IsLinf mu f}
    : linf_norm mu (fun x => Rabs (f x)) = linf_norm mu f.
  Proof.
    apply Rle_antisym.
    - refine (linf_norm_le_of_ae mu _ _ (linf_norm_nonneg mu f) (ae_mono mu _ _ _ (linf_ae mu f))).
      intros x l. rewrite Rabs_Rabsolu. exact l.
    - refine (linf_norm_le_of_ae mu _ _ (linf_norm_nonneg mu _)
                (ae_mono mu _ _ _ (linf_ae mu (fun x => Rabs (f x))))).
      intros x l. rewrite Rabs_Rabsolu in l. exact l.
  Qed.

  Theorem linf_norm_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f g : X -> R) `{!IsLinf mu f} `{!IsLinf mu g}
    : linf_norm mu (fun x => f x + g x) ≤ linf_norm mu f + linf_norm mu g.
  Proof.
    pose proof (linf_norm_nonneg mu f). pose proof (linf_norm_nonneg mu g).
    assert (hst : 0 ≤ linf_norm mu f + linf_norm mu g) by linarith.
    refine (linf_norm_le_of_ae mu _ _ hst
              (ae_mono mu _ _ _ (ae_and mu _ _ (linf_ae mu f) (linf_ae mu g)))).
    intros x [l1 l2]. pose proof (Rabs_triang (f x) (g x)). linarith.
  Qed.

  Theorem linf_norm_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (c : R) (f : X -> R) `{!IsLinf mu f}
    : linf_norm mu (fun x => c * f x) = Rabs c * linf_norm mu f.
  Proof.
    pose proof (linf_norm_nonneg mu f) as hf. pose proof (Rabs_pos c) as hc.
    apply Rle_antisym.
    - refine (linf_norm_le_of_ae mu _ _ (Rmult_le_pos _ _ hc hf) (ae_mono mu _ _ _ (linf_ae mu f))).
      intros x l. rewrite Rabs_mult. exact (Rmult_le_compat_l _ _ _ hc l).
    - pose proof (linf_norm_nonneg mu (fun x => c * f x)) as hcf.
      destruct (Rle_lt_dec (Rabs c) 0) as [l | l].
      + assert (z : Rabs c = 0) by exact (Rle_antisym _ _ l hc). rewrite z.
        assert (q : 0 * linf_norm mu f = 0) by cring_paths. rewrite q. exact hcf.
      + pose proof (Rinv_pos _ l) as hi.
        assert (K : linf_norm mu f ≤ / Rabs c * linf_norm mu (fun x => c * f x)).
        { refine (linf_norm_le_of_ae mu _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ hi) hcf)
                    (ae_mono mu _ _ _ (linf_ae mu (fun x => c * f x)))).
          intros x lx. rewrite Rabs_mult in lx.
          pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hi) lx) as K.
          assert (q : / Rabs c * (Rabs c * Rabs (f x)) = Rabs (f x)) by cfield_lra.
          rewrite q in K. exact K. }
        pose proof (Rmult_le_compat_l _ _ _ hc K) as K'.
        assert (q : Rabs c * (/ Rabs c * linf_norm mu (fun x => c * f x))
                    = linf_norm mu (fun x => c * f x)) by cfield_lra.
        rewrite q in K'. exact K'.
  Qed.

End LinfIntegrable.
