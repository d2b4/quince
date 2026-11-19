(** A measure scaled by a finite constant is a measure: [c ⬝ μ] takes
    [∅] to [0], and the partial sums of [c ⬝ μ] over a disjoint sequence
    are [c] times those of [μ], whose supremum [c] times that of [μ] is,
    by [sup_seq_mult_l]. The constant is any finite [c : ennreal], not
    only [inl] of a non-negative real, so that the statement shares the
    universes of the measure's values; stated with [inl], its universes
    are minimised to those of [R] and it applies to fewer measures.
    Examples: [of_real 1] and the scaled measure of [∅].

    Original.

    Contents:
    1. Scaled measures
    2. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets RangeSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra ExtendedReal ExtendedSeries
  ExtendedSup ExtendedScaling Measure.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Scaled measures *)

Lemma ismeasure_scale `{Funext} {X : Type} `{Measurable X}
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

(** * 2. Examples *)

Example of_real_one_at : of_real 1 = 1 := of_real_one.

Example scale_bot `{Funext} {X : Type} `{Measurable X}
  (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (c : ennreal) (hc : c <> infty)
  : (fun A => c * mu A) ⊥ = 0
  := emeasure_bot (IsMeasure := ismeasure_scale mu c hc).

End Classical.
