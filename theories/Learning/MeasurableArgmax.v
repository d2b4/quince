(** The arm [fin_argmax] picks among measurable real functions is a
    measurable function ([measurable_fin_argmax]): by induction on the
    number of arms, the last arm wins exactly when it is at least every
    other ([fin_argmax_succ]), and otherwise the argmax of the others
    wins and is strictly larger than the last. Explore-then-commit
    commits by it (ExploreCommitRegret), and UCB plays by it
    (UCBCounts).

    Original.

    Contents:
    1. One step of [fin_argmax]
    2. Measurability

    Layer: Learning.
    Dependencies: Probability MarkovIntegral, ProbabilityMeasure; Measure
    IndicatorReal, MeasureMonotone, MeasurableReal, Integrable, Borel,
    MeasurableMap, SigmaAlgebra; Analysis Exp, FiniteArgmax; Reals Axioms,
    Derived, Ring, Order, Inequalities, Archimedean; Numbers Linarith;
    Hierarchy FinSets, RangeSum, Operations, Notations, HPropLattice,
    Subsets; HoTT Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets RangeSum Operations Notations HPropLattice
  Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp FiniteArgmax.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  MeasureMonotone IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure MarkovIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. One step of [fin_argmax] *)

(** One step of [fin_argmax]: the last arm wins unless the argmax of the
    others is strictly larger. *)
Lemma fin_argmax_succ (n : nat) (h : Fin (S (S n)) -> R)
  : (fin_argmax (S n) h).1
    = match Rle_lt_dec (h (inl (fin_argmax n (fun j => h (inl j))).1)) (h (inr tt)) with
      | inl _ => inr tt
      | inr _ => inl (fin_argmax n (fun j => h (inl j))).1
      end.
Proof.
  unfold fin_argmax at 1. cbn [FinArgmax.fin_argmax_by nat_rect]. unfold FiniteArgmax.Rle_dich.
  destruct (Rle_lt_dec _ _); reflexivity.
Qed.

(** * 2. Measurability *)

Section FinArgmax.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}.

  (** The arm [fin_argmax] picks is a measurable function of measurable values. *)
  Lemma measurable_fin_argmax (n : nat) (g : Fin (S n) -> X -> R)
    (mg : forall j, IsMeasurableMap (g j)) (i : Fin (S n))
    : is_measurable (fun x => Build_HProp ((fin_argmax n (fun j => g j x)).1 = i)).
  Proof.
    revert g mg i. induction n as [| n IH]; intros g mg i.
    - (* One arm: the event is everything. *)
      refine (measurable_complement_of _ _ measurable_bot _). intro x. split.
      + intros _ b. exact b.
      + intros _. destruct i as [[] | []]. reflexivity.
    - set (k0 := fun x => (fin_argmax n (fun j => g (inl j) x)).1).
      assert (hk0 : forall x j, g (inl j) x ≤ g (inl (k0 x)) x)
        by (intros x j; exact ((fin_argmax n (fun j => g (inl j) x)).2 j)).
      assert (md : forall a b, is_measurable (ge_event (fun x => g b x - g a x) 0)).
      { intros a b. apply measurable_ge_event. apply measurable_real_plus;
          [exact (mg b) | apply measurable_real_opp; exact (mg a)]. }
      destruct i as [j | []].
      + (* The last arm loses: [k0 = j] and [g (inl j)] is strictly larger. *)
        pose proof (measurable_compl _ (md (inl j) (inr tt))) as mlt.
        pose proof (measurable_meet _ _ (IH (fun j => g (inl j)) (fun j => mg (inl j)) j) mlt)
          as hm.
        refine (measurable_iff _ _ hm _). intro x.
        change ((k0 x = j) * ~ (0 ≤ g (inr tt) x - g (inl j) x)
                <-> (fin_argmax n.+1 (fun j0 => g j0 x)).1 = inl j).
        rewrite fin_argmax_succ.
        change ((k0 x = j) * ~ (0 ≤ g (inr tt) x - g (inl j) x)
                <-> match Rle_lt_dec (g (inl (k0 x)) x) (g (inr tt) x) with
                    | inl _ => inr tt
                    | inr _ => inl (k0 x)
                    end = inl j).
        split.
        * intros [e l]. destruct (Rle_lt_dec (g (inl (k0 x)) x) (g (inr tt) x)) as [l' | l'].
          -- elim l. rewrite e in l'. linarith.
          -- exact (ap inl e).
        * destruct (Rle_lt_dec (g (inl (k0 x)) x) (g (inr tt) x)) as [l' | l']; intro e.
          -- elim (inr_ne_inl _ _ e).
          -- pose proof (path_sum_inl _ e) as e'. refine (e', _). intro u.
             rewrite e' in l'. linarith.
      + (* The last arm wins: it is at least every other. *)
        pose proof (measurable_fin_meet (S n) _ (fun j => md (inl j) (inr tt))) as hm.
        refine (measurable_iff _ _ hm _). intro x.
        change ((forall j, 0 ≤ g (inr tt) x - g (inl j) x)
                <-> (fin_argmax n.+1 (fun j0 => g j0 x)).1 = inr tt).
        rewrite fin_argmax_succ.
        change ((forall j, 0 ≤ g (inr tt) x - g (inl j) x)
                <-> match Rle_lt_dec (g (inl (k0 x)) x) (g (inr tt) x) with
                    | inl _ => inr tt
                    | inr _ => inl (k0 x)
                    end = inr tt).
        destruct (Rle_lt_dec (g (inl (k0 x)) x) (g (inr tt) x)) as [l | l]; split.
        * intros _. reflexivity.
        * intros _ j. pose proof (hk0 x j). linarith.
        * intro a. pose proof (a (k0 x)). elim (Rlt_irrefl (g (inr tt) x)). linarith.
        * intro e. elim (inl_ne_inr _ _ e).
  Qed.

End FinArgmax.
