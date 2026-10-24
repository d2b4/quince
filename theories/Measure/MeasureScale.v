(** A measure scaled by a finite constant is a measure: [c ⬝ μ] takes
    [∅] to [0], and the partial sums of [c ⬝ μ] over a disjoint sequence
    are [c] times those of [μ], whose supremum [c] times that of [μ] is,
    by [sup_seq_mult_l]. The constant is any finite [c : ennreal], not
    only [inl] of a non-negative real, so that the statement shares the
    universes of the measure's values; stated with [inl], its universes
    are minimised to those of [R] and it applies to fewer measures. With
    [of_real 1 = 1] and [of_real (/ k) ⬝ (of_real k ⬝ x) = x] for [k > 0].
    Examples: [of_real 1] and the scaled measure of [∅].

    Original.

    Contents:
    1. Arithmetic in [[0, ∞]]
    2. Scaled measures
    3. Examples

    Layer: Measure.
    Dependencies: Measure, ExtendedScaling, ExtendedSup, ExtendedSeries,
    ExtendedToReal, ExtendedReal, SigmaAlgebra; Reals Axioms, Derived,
    Ring, Order, Inequalities; Hierarchy Operations, Notations, Subsets,
    RangeSum; HoTT Basics, Types, ExcludedMiddle; Stdlib Setoid,
    Morphisms, Ring, Field (for [field_paths]).

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal ExtendedSeries ExtendedSup
  ExtendedScaling ExtendedToReal Measure.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

(** * 1. Arithmetic in [[0, ∞]] *)

Lemma of_real_one : of_real 1 = 1.
Proof. rewrite (of_real_fin 1 (Rlt_le_incl _ _ Rlt_0_1)). reflexivity. Qed.

Lemma of_real_inv_cancel (k : R) (hk : 0 < k) (x : ennreal)
  : of_real (/ k) * (of_real k * x) = x.
Proof.
  rewrite ennreal_mult_assoc, (of_real_mult_nonneg _ _ (Rlt_le_incl _ _ (Rinv_pos _ hk))).
  assert (p : / k * k = 1) by (field_paths; exact (neq_not_Req _ _ (Rlt_neq _ hk))).
  rewrite p, of_real_one. exact (ennreal_mult_one_l x).
Qed.

Lemma sum_range_ennreal_mult_l (c : ennreal) (u : nat -> ennreal) (k : nat)
  : sum_range (fun n => c * u n) k = c * sum_range u k.
Proof.
  induction k as [|k IH].
  - exact ((ennreal_mult_comm _ _) @ ennreal_mult_zero_l c)^.
  - change (sum_range (fun n => c * u n) k + c * u k = c * (sum_range u k + u k)).
    rewrite IH. exact (ennreal_mult_plus_distr_l _ _ _)^.
Qed.

(** * 2. Scaled measures *)

Lemma ismeasure_scale `{Funext} `{ExcludedMiddle} {X : Type} `{Measurable X}
  (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (c : ennreal) (hc : c <> infty)
  : IsMeasure (fun A => c * mu A).
Proof.
  destruct c as [c | []]; [| destruct (hc idpath)].
  snapply Build_IsMeasure.
  - cbn beta. rewrite emeasure_bot. exact (ennreal_mult_comm _ _ @ ennreal_mult_zero_l _).
  - intros U mU dU. cbn beta.
    pose proof (emeasure_sigma_additive U mU dU) as h.
    rewrite <- (sup_seq_of_is_sup _ _ h), <- sup_seq_mult_l.
    refine (transport (fun u => is_sup u _) (path_forall _ _ (fun k => (sum_range_ennreal_mult_l _ _ k)^)) _).
    exact (sup_exists _).2.
Qed.

(** * 3. Examples *)

Example of_real_one_at : of_real 1 = 1 := of_real_one.

Example scale_bot `{Funext} `{ExcludedMiddle} {X : Type} `{Measurable X}
  (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (c : ennreal) (hc : c <> infty)
  : (fun A => c * mu A) ⊥ = 0
  := @emeasure_bot _ _ _ (ismeasure_scale mu c hc).
