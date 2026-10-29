(** The supremum of the simple approximants, and sums of measurable
    functions into [[0, ∞]]. The approximants [approx a n] of
    SimpleFunction have [a] as their supremum: a grid point between the
    supremum and [a], or above the supremum when [a] is [∞], would give
    an approximant above the supremum. Sums of [[0, ∞]]-valued
    measurable functions are measurable, as suprema of the sums of their
    approximants.

    Original; Folland, *Real Analysis*, section 2.1 (Theorem 2.10, the
    simple approximation, and Proposition 2.6 for [[0, ∞]]), for the
    statements.

    Contents:
    1. The supremum of the approximants
    2. Sums of [[0, ∞]]-valued functions

    Layer: Measure.
    Dependencies: ExtendedArith, SimpleFunction, MeasurableExtended,
    MeasurableReal, RealDense, SigmaAlgebra, Borel, MeasurableMap,
    ExtendedReal, ExtendedSup, ExtendedSeries; Reals Axioms, Derived, Order,
    Inequalities, MinMax; Hierarchy Operations, Notations, Orders; HoTT
    Basics, Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra Borel MeasurableMap
  ExtendedReal ExtendedSup ExtendedSeries RealDense MeasurableReal MeasurableExtended
  SimpleFunction.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

Section Supremum.

  Context `{Univalence} `{ExcludedMiddle}.

  (** * 1. The supremum of the approximants *)

  Lemma approx_above (a : ennreal) (z : nonneg_real)
    (hs : forall n, of_real (approx a n) ≤ inl z) (i : nat) (pz : z.1 < grid_point i)
    (pa : of_real (grid_point i) ≤ a) : Empty.
  Proof.
    assert (e : grid_level i = grid_point i).
    { apply Rmax_right. exact (Rlt_le_incl _ _ (Rle_lt_trans _ _ _ z.2 pz)). }
    pose proof (step_le_approx a i) as sa.
    rewrite (step_ge (grid_level i) a (transport (fun q => of_real q ≤ a) e^ pa)), e in sa.
    pose proof (fst (of_real_le_iff _ z) (hs i)) as az.
    exact (Rlt_not_le _ _ pz (Rle_trans _ _ _ sa az)).
  Qed.

  Theorem sup_seq_approx (a : ennreal) : sup_seq (fun n => of_real (approx a n)) = a.
  Proof.
    apply (antisymmetry (≤)); [exact (sup_seq_le _ _ (approx_le a)) |].
    pose proof (le_sup_seq (fun n => of_real (approx a n))) as hs.
    destruct (sup_seq (fun n => of_real (approx a n))) as [z | []]; [| exact (le_infty _)].
    destruct a as [y | []].
    - change (y.1 ≤ z.1). destruct (Rle_lt_dec y.1 z.1) as [l | l]; [exact l |].
      pose proof (grid_point_between _ _ l) as g. strip_truncations. destruct g as [i [pz py]].
      apply Empty_rec. refine (approx_above (inl y) z hs i pz _).
      exact (snd (of_real_le_iff _ y) (Rlt_le_incl _ _ py)).
    - pose proof (grid_point_above z.1) as g. strip_truncations. destruct g as [i pz].
      exact (Empty_rec (approx_above infty z hs i pz (le_infty _))).
  Qed.

  (** * 2. Sums of [[0, ∞]]-valued functions *)

  Theorem measurable_ennreal_plus {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (f g : X -> ennreal) `{!IsMeasurableMap f} `{!IsMeasurableMap g}
    : IsMeasurableMap (fun x => f x + g x).
  Proof.
    assert (e : (fun x => sup_seq (fun n => of_real (approx (f x) n + approx (g x) n)))
                = (fun x => f x + g x)).
    { apply path_forall. intros x.
      refine (_ @ ap011 plus (sup_seq_approx (f x)) (sup_seq_approx (g x))).
      refine (_ @ sup_seq_plus _ _ (approx_succ_e (f x)) (approx_succ_e (g x))).
      apply ap. apply path_forall. intros n.
      exact (of_real_plus _ _ (approx_nonneg _ _) (approx_nonneg _ _)). }
    rewrite <- e. apply measurable_sup_seq. intros n. exact _.
  Qed.


End Supremum.
