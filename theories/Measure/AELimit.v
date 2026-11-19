(** Countable families of almost-everywhere statements, and limits
    almost everywhere. Countably many statements that each hold almost
    everywhere hold together almost everywhere, off the union of their
    null sets, which is null by countable subadditivity. A measurable
    function into [[0, ∞]] with a finite integral is finite almost
    everywhere: [t] times the measure of the set where it is infinite is
    at most the integral, for every [t]. A sequence of measurable real
    functions that is Cauchy almost everywhere has a measurable limit
    almost everywhere: off the null set the limit of [R]'s completeness,
    on it [0]; the sequence cut down to the complement converges to it
    everywhere, so it is measurable.

    Original; Folland, *Real Analysis*, sections 2.1 and 2.2
    (Proposition 2.7 and the remarks after Proposition 2.11), for the
    statements.

    Contents:
    1. Countable conjunctions
    2. Functions with finite integral are finite almost everywhere
    3. Limits almost everywhere

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice
 Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences CauchyComplete LimitAlgebra.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries ExtendedScaling Measure MeasureLimits MeasurableReal
  MeasurableLimit MeasurableExtended Integral AlmostEverywhere IntegralAE IndicatorReal.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

Section AELimit.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal).

  (** * 1. Countable conjunctions *)

  Definition ae_countable `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (P : nat -> X -> Type) (a : forall n, ae mu (P n))
    : ae mu (fun x => forall n, P n x).
  Proof.
    pose (U := fun n => ae_null (a n)).
    pose proof (fun n => ae_measurable (a n)) as mU.
    refine (Build_ae mu (sup U) (measurable_sup U mU) _ _).
    - apply le_zero_eq. refine (transitivity (emeasure_countable_subadditive mu U mU) _).
      rewrite (esum_eventually_zero _ 0 (fun n _ => ae_zero (a n))). exact (reflexivity _).
    - intros x nx n. exact (ae_holds (a n) x (fun u => nx (subset_sup_in U n x u))).
  Defined. (* data: its value is computed with *)

  Example ae_countable_null `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (P : nat -> X -> Type) (a : forall n, ae mu (P n))
    : ae_null (ae_countable P a) = sup (fun n => ae_null (a n)) := idpath.

  (** * 2. Functions with finite integral are finite almost everywhere *)

  Definition nat_level `{ua : Univalence} (n : nat) : nonneg_real := (INR n; INR_nonneg n).

  Example nat_level_two `{ua : Univalence} : (nat_level 2).1 = INR 2 := idpath.

  Theorem ae_finite_of_lintegral `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (f : X -> ennreal) `{!IsMeasurableMap f}
    (h : lintegral mu f <> infty)
    : ae mu (fun x => f x <> infty).
  Proof.
    pose (N := inf_seq (fun n => level_above f (inl (nat_level n)))).
    assert (mN : is_measurable N).
    { apply measurable_inf_seq. intros n. exact (measurable_level_above f _). }
    assert (iN : forall x, N x -> f x = infty).
    { intros x w. revert w. unfold N, inf_seq, level_above, complement. cbn.
      destruct (f x) as [[s hs] | []]; intros w; [| reflexivity].
      apply Empty_rec. refine (Trunc_rec _ (archimedes s)). intros [n hn].
      exact (w n (Rlt_le_incl _ _ hn)). }
    assert (bound : forall t : nonneg_real, inl t * mu N ≤ lintegral mu f).
    { intros t. refine (transitivity _ (markov_e mu f t)).
      apply ennreal_mult_le_compat_l. refine (emeasure_mono mu _ _ mN (measurable_level_above f _) _).
      intros x w. change (~ (f x ≤ inl t)). rewrite (iN x w). exact idmap. }
    revert h bound. destruct (lintegral mu f) as [[c hc] | []]; intros h bound;
      [| destruct (h idpath)].
    refine (Build_ae mu N mN _ _).
    - revert bound. destruct (mu N) as [[m hm] | []]; intros bound.
      + destruct (Rle_lt_dec m 0) as [l | l].
        * exact (path_fin m 0 hm _ (Rle_antisym _ _ l hm)).
        * apply Empty_rec.
          assert (ht : 0 ≤ (c + 1) / m).
          { apply Rlt_le_incl. refine (Rdiv_pos _ _ _ l). clear bound h. pose proof Rlt_0_1. linarith. }
          pose proof (bound ((c + 1) / m; ht)) as b. change ((c + 1) / m * m ≤ c) in b.
          assert (q : (c + 1) / m * m = c + 1).
          { assert (ne : m <> 0). { intros e. rewrite e in l. exact (Rlt_irrefl 0 l). }
            transitivity ((c + 1) * (/ m * m)); [cring_paths |].
            rewrite (Rinv_l_left m ne). cring_paths. }
          clear bound h. rewrite q in b. pose proof Rlt_0_1. linarith.
      + apply Empty_rec. pose proof (bound (nat_level 1)) as b. revert b.
        change (scale_infty (nat_level 1) ≤ inl (c; hc) -> Empty). unfold scale_infty.
        destruct (Rle_lt_dec (nat_level 1).1 0) as [l | l]; intros b; [| exact b].
        exact (Rlt_not_le _ _ (INR_S_pos 0) l).
    - intros x nx e. apply nx. intros n. change (~ (f x ≤ inl (nat_level n))).
      rewrite e. exact idmap.
  Qed.

  (** * 3. Limits almost everywhere *)

  Section Limit.

    Context (u : nat -> X -> R).

    Definition ae_lim `{lem : ExcludedMiddle} `{ua : Univalence}
        (a : ae mu (fun x => Cauchy_crit (fun n => u n x))) (x : X) : R
      := match LEM (ae_null a x) _ with
         | inl _ => 0
         | inr n => (R_complete _ (ae_holds a x n)).1
         end.

    Example ae_lim_at `{lem : ExcludedMiddle} `{ua : Univalence}
        (a : ae mu (fun x => Cauchy_crit (fun n => u n x))) (x : X)
      : ae_lim a x = match LEM (ae_null a x) _ with
                   | inl _ => 0
                   | inr n => (R_complete _ (ae_holds a x n)).1
                   end
      := idpath.

    Lemma ae_lim_cv `{lem : ExcludedMiddle} `{ua : Univalence}
        (a : ae mu (fun x => Cauchy_crit (fun n => u n x)))
        (x : X) (n : ~ ae_null a x) : Un_cv (fun k => u k x) (ae_lim a x).
    Proof.
      unfold ae_lim. destruct (LEM (ae_null a x) _) as [w | w].
      - destruct (n w).
      - exact (R_complete _ (ae_holds a x w)).2.
    Qed.

    Definition ae_cut `{lem : ExcludedMiddle} `{ua : Univalence}
        (a : ae mu (fun x => Cauchy_crit (fun n => u n x)))
        (k : nat) (x : X) : R := rind (complement (ae_null a)) x * u k x.

    Example ae_cut_at `{lem : ExcludedMiddle} `{ua : Univalence}
        (a : ae mu (fun x => Cauchy_crit (fun n => u n x))) (k : nat) (x : X)
      : ae_cut a k x = rind (complement (ae_null a)) x * u k x := idpath.

    Lemma ae_cut_cv `{lem : ExcludedMiddle} `{ua : Univalence}
        (a : ae mu (fun x => Cauchy_crit (fun n => u n x)))
        (x : X) : Un_cv (fun k => (ae_cut a) k x) (ae_lim a x).
    Proof.
      unfold ae_cut. destruct (LEM (ae_null a x) _) as [w | w].
      - assert (e : ae_lim a x = 0).
        { unfold ae_lim. destruct (LEM (ae_null a x) _) as [w' | w']; [reflexivity | destruct (w' w)]. }
        rewrite e. refine (Un_cv_ext (fun _ => 0) _ _ _ (Un_cv_const 0)). intros k.
        rewrite (rind_out (complement (ae_null a)) x (fun c => (c : ~ ae_null a x) w)). cring_paths.
      - refine (Un_cv_ext (fun k => u k x) _ _ _ (ae_lim_cv a x w)). intros k.
        rewrite (rind_in _ x w). cring_paths.
    Qed.

    Global Instance measurable_ae_lim `{lem : ExcludedMiddle} `{ua : Univalence}
        `{H0 : forall n, IsMeasurableMap (u n)} (a : ae mu (fun x => Cauchy_crit (fun n => u n x)))
        : IsMeasurableMap (ae_lim a).
    Proof.
      refine (measurable_real_lim (ae_cut a) _ (ae_lim a) (ae_cut_cv a)). intros k.
      pose proof (measurable_rind (complement (ae_null a))
                    (measurable_compl _ (ae_measurable a))).
      exact (measurable_real_mult _ _).
    Qed.

  End Limit.

End AELimit.
