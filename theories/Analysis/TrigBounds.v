(** Bounds on [cos] and [sin]: [|cos y| ≤ 1] and [|sin y| ≤ 1]
    ([cos_abs_le], [sin_abs_le]), from [sin² y + cos² y = 1], and both
    are 1-Lipschitz ([cos_lipschitz], [sin_lipschitz]), as their
    derivatives are bounded by [1] ([abs_increment_le]). With them,
    [x ↦ g (t x)] is continuous wherever [g] is
    ([continuity_pt_scale]), the form in which [cos (t ·)] and
    [sin (t ·)] enter characteristic functions.

    Original; textbook statements. Moved here from
    Statistics/CharacteristicFunction and Statistics/CharFnContinuity
    on 2026-11-01 (S22-2).

    Contents:
    1. Bounds
    2. Lipschitz bounds
    3. Examples

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Sqrt TrigSeries TrigIdentities TrigDerivative
  DerivativeBound.

Local Open Scope hierarchy_scope.

Section TrigBounds.

  (** * 1. Bounds *)

  Lemma cos_abs_le `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : Rabs (cos y) ≤ 1.
  Proof.
    rewrite <- sqrt_1. apply abs_le_sqrt.
    pose proof (sin2_cos2 y). pose proof (Rle_0_sqr (sin y)). linarith.
  Qed.

  Lemma sin_abs_le `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : Rabs (sin y) ≤ 1.
  Proof.
    rewrite <- sqrt_1. apply abs_le_sqrt.
    pose proof (sin2_cos2 y). pose proof (Rle_0_sqr (cos y)). linarith.
  Qed.

  (** [x ↦ g (t x)] is continuous where [g] is. *)
  Lemma continuity_pt_scale `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R -> R) (cg : forall y, continuity_pt g y) (t x : R)
    : continuity_pt (fun x => g (t * x)) x.
  Proof.
    refine (continuity_pt_comp (fun x => t * x) g x _ (cg _)).
    exact (continuity_pt_mult (fun _ => t) idmap x (continuity_pt_const t x)
             (continuity_pt_id x)).
  Qed.

  Lemma continuity_pt_cos_freq `{lem : ExcludedMiddle} `{ua : Univalence}
    (t x : R) : continuity_pt (fun y => cos (t * y)) x.
  Proof. exact (continuity_pt_scale cos continuity_pt_cos t x). Qed.

  Lemma continuity_pt_sin_freq `{lem : ExcludedMiddle} `{ua : Univalence}
    (t x : R) : continuity_pt (fun y => sin (t * y)) x.
  Proof. exact (continuity_pt_scale sin continuity_pt_sin t x). Qed.

  (** * 2. Lipschitz bounds *)

  (** [cos] and [sin] are 1-Lipschitz, as their derivatives are bounded
      by [1] ([abs_increment_le]). *)
  Lemma cos_lipschitz `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : R) : Rabs (cos a - cos b) ≤ Rabs (a - b).
  Proof.
    rewrite <- (Rmult_1_l (Rabs (a - b))).
    refine (abs_increment_le cos (fun y => - sin y) 1 derivable_pt_lim_cos _ b a).
    intro x. rewrite Rabs_Ropp. exact (sin_abs_le x).
  Qed.

  Lemma sin_lipschitz `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : R) : Rabs (sin a - sin b) ≤ Rabs (a - b).
  Proof.
    rewrite <- (Rmult_1_l (Rabs (a - b))).
    exact (abs_increment_le sin cos 1 derivable_pt_lim_sin cos_abs_le b a).
  Qed.

End TrigBounds.

(** * 3. Examples *)

Section Examples.

  (** [|sin t| ≤ |t|], as [sin 0 = 0]. *)
  Example sin_abs_le_abs `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : Rabs (sin t) ≤ Rabs t.
  Proof.
    pose proof (sin_lipschitz t 0) as k. rewrite sin_0 in k.
    assert (e : forall u : R, u - 0 = u) by (intro u; cring_paths).
    rewrite !e in k. exact k.
  Qed.

End Examples.
