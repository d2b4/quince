(** [cos] on [[0, π]]: [cos (π - x) = - cos x] ([cos_pi_minus]), so
    [cos] is strictly decreasing there ([cos_decreasing_pi]), from [1]
    to [cos π = - 1], and takes there every value it takes
    ([cos_value_pi], by the intermediate value theorem).

    Original, from the addition formula of [Analysis/TrigIdentities] and
    [π / 2] as the first zero of [cos] ([Analysis/Tan]).

    Contents:
    1. [cos] on [[0, π]]
    2. Examples

    Layer: Analysis.
    Dependencies: Analysis Tan, Pi, CosZero, IntermediateValue,
    ExtremeValue, TrigIdentities, TrigDerivative, TrigSeries, Continuity;
    Numbers Linarith; Reals Axioms, Derived, Ring, Order, Inequalities;
    Hierarchy Operations, Notations; HoTT Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity TrigSeries TrigIdentities TrigDerivative CosZero
  ExtremeValue IntermediateValue Pi Tan.

Local Open Scope hierarchy_scope.

(** * 1. [cos] on [[0, π]] *)

Section CosPi.

  Context `{ExcludedMiddle}.

  Lemma cos_pi_minus (x : R) : cos (pi - x) = - cos x.
  Proof.
    change (pi - x) with (pi + - x).
    rewrite (snd (sin_cos_plus pi (- x))), (fst (sin_cos_neg x)), (snd (sin_cos_neg x)),
      cos_pi, sin_pi.
    ring_paths.
  Qed.

  Lemma cos_decreasing_pi (x y : R) : 0 ≤ x -> x < y -> y ≤ pi -> cos y < cos x.
  Proof.
    intros p q r. destruct pi_half_bounds as [h0 h2]. pose proof pi_half_double as hd.
    (* On [[π / 2, π]] by [cos (π - x) = - cos x]. *)
    assert (upper : forall a b, pi / 2 ≤ a -> a < b -> b ≤ pi -> cos b < cos a).
    { intros a b pa ab rb.
      pose proof (cos_decreasing_02 (pi - b) (pi - a) ltac:(linarith) ltac:(linarith)
                    ltac:(linarith)) as k.
      rewrite !cos_pi_minus in k. linarith. }
    destruct (Rle_lt_dec y (pi / 2)) as [l | l].
    - exact (cos_decreasing_02 x y p q ltac:(linarith)).
    - destruct (Rle_lt_dec (pi / 2) x) as [m | m].
      + exact (upper x y m q r).
      + pose proof (cos_decreasing_02 x (pi / 2) p m ltac:(linarith)).
        pose proof (upper (pi / 2) y (Rle_refl _) l r). linarith.
  Qed.

  (** Every value of [cos] is taken on [[0, π]]. *)
  Lemma cos_value_pi (t : R) : {s : R & ((0 ≤ s) * (s ≤ pi) * (cos s = cos t))%type}.
  Proof.
    pose proof pi_pos.
    (* [- 1 ≤ cos t], as [- cos t = cos (π - t) ≤ 1]. *)
    pose proof (cos_le_1 t) as hi. pose proof (cos_le_1 (pi - t)) as lo.
    rewrite cos_pi_minus in lo.
    refine (ivt_value_rev cos 0 pi (cos t) (Rlt_le_incl _ _ pi_pos)
              (fun x _ _ => continuity_pt_cos x) _ _).
    - rewrite cos_0. exact hi.
    - rewrite cos_pi. linarith.
  Qed.

End CosPi.

(** * 2. Examples *)

Section Examples.

  Context `{ExcludedMiddle}.

  (** [cos (π - π / 2) = - cos (π / 2)], both [0]. *)
  Example cos_pi_minus_half : cos (pi - pi / 2) = - cos (pi / 2) := cos_pi_minus (pi / 2).

  Example cos_pi_below_0 : cos pi < cos 0
    := cos_decreasing_pi 0 pi (Rle_refl _) pi_pos (Rle_refl _).

End Examples.
