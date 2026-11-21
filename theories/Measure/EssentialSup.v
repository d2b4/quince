(** The essential supremum. For a measurable [f : X -> R] and a real
    [t], [above f t] is the measurable set where [t < |f|]; [t] is an
    essential bound ([ess_bound f t]) when [0 ≤ t] and that set is null,
    that is, when [|f| ≤ t] almost everywhere. [f] is in [L∞]
    ([IsLinf], a proposition) when it has an essential bound, and [linf_norm f], its
    essential supremum, is the greatest lower bound of its essential
    bounds, taken from the completeness axiom. The infimum is itself an
    essential bound: the set where [|f|] exceeds it is the union of the
    null sets where [|f|] exceeds it by [1/(n + 1)]. The norm respects
    almost-everywhere equality and is zero only for a function zero
    almost everywhere.

    Re-proved from FormalML ProbTheory/RandomVariableLinf
    ([Linfty_term], [Linfty_norm], [IsLinfty], [Linfty_norm_nneg],
    [almostR2_abs_le_Linfty_norm], [Linfty_norm_almostR2_eq],
    [IsLinfty_almostR2_eq], [Linfty_norm0]; the module names no author;
    IBM's FormalML project).
    Changes: over any [[0, ∞]]-valued measure; the infimum over the
    non-negative essential bounds, a real number, in place of FormalML's
    [Glb_Rbar] in the extended reals; [IsLinf] carries the existence of
    a bound as a proposition.

    Contents:
    1. Level sets and essential bounds
    2. The essential supremum
    3. The bound is attained
    4. Almost-everywhere equality

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/RandomVariableLinf (`Linfty_term`,
    `Linfty_norm`, `IsLinfty`, `almostR2_abs_le_Linfty_norm`,
    `Linfty_norm_almostR2_eq`, `Linfty_norm0`, lines 1-660 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 2634 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice
 CompleteLattice Subsets.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Archimedean
  Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  Measure MeasureLimits MeasurableReal Integrable AlmostEverywhere.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section EssentialSup.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  (** * 1. Level sets and essential bounds *)

  Definition above `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) (t : R) : X -> HProp := level_gt (fun x => Rabs (f x)) t.

  Example above_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) (t : R) (x : X) : above f t x = Build_HProp (t < Rabs (f x))
    := idpath.

  Lemma measurable_above `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsMeasurableMap f} (t : R) : is_measurable (above f t).
  Proof. exact (measurable_real_gt (fun x => Rabs (f x)) t). Qed.

  Lemma above_mono `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) (s t : R) (h : s ≤ t) : subset (above f t) (above f s).
  Proof. intros x l. exact (Rle_lt_trans _ _ _ h l). Qed.

  Definition ess_bound `{lem : ExcludedMiddle} `{ua : Univalence} (f : X -> R) (t : R) : HProp
    := Build_HProp ((0 ≤ t) * (mu (above f t) = 0))%type.

  Lemma ess_bound_of_ae `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f : X -> R) `{!IsMeasurableMap f} (t : R) (ht : 0 ≤ t)
    (a : ae mu (fun x => Rabs (f x) ≤ t))
    : ess_bound f t.
  Proof.
    split; [exact ht |]. apply le_zero_eq. rewrite <- (ae_zero a).
    refine (emeasure_mono mu _ _ (measurable_above f t) (ae_measurable a) _).
    intros x l. destruct (LEM (ae_null a x) _) as [n | n]; [exact n |].
    destruct (Rlt_not_le _ _ l (ae_holds a x n)).
  Qed.

  Definition ae_of_ess_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsMeasurableMap f} (t : R) (b : ess_bound f t)
    : ae mu (fun x => Rabs (f x) ≤ t)
    := Build_ae mu (above f t) (measurable_above f t) (snd b)
         (fun x n => match Rle_lt_dec (Rabs (f x)) t with
                     | inl l => l
                     | inr l => Empty_rec (n l)
                     end).

  Lemma ess_bound_mono `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f : X -> R) `{!IsMeasurableMap f} (s t : R) (h : s ≤ t)
    (b : ess_bound f s)
    : ess_bound f t.
  Proof.
    split; [exact (Rle_trans _ _ _ (fst b) h) |]. apply le_zero_eq. rewrite <- (snd b).
    exact (emeasure_mono mu _ _ (measurable_above f t) (measurable_above f s) (above_mono f s t h)).
  Qed.

  Class IsLinf `{lem : ExcludedMiddle} `{ua : Univalence} (f : X -> R) := {
    linf_measurable :: IsMeasurableMap f ;
    linf_bounded : merely {t : R & ess_bound f t} }.

  Global Instance ishprop_islinf `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) : IsHProp (IsLinf f).
  Proof. exact (istrunc_equiv_istrunc _ (ltac:(issig) : _ <~> IsLinf f)). Qed.

  (** * 2. The essential supremum *)

  Definition neg_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) : R -> HProp := fun y => ess_bound f (- y).

  Lemma neg_bounds_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) : bound (neg_bounds f).
  Proof. apply tr. exists 0. intros y b. pose proof (fst b). linarith. Qed.

  Lemma neg_bounds_inhabited `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsLinf f} : merely {y : R & neg_bounds f y}.
  Proof.
    refine (Trunc_functor _ _ linf_bounded). intros [t b]. exists (- t).
    exact (transport (ess_bound f) (Ropp_involutive t)^ b).
  Qed.

  Definition linf_lub `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsLinf f} : {m : R & is_lub (neg_bounds f) m}
    := completeness (neg_bounds f) (neg_bounds_bound f) (neg_bounds_inhabited f).

  Definition linf_norm `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsLinf f} : R := - (linf_lub f).1.

  Example linf_norm_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsLinf f} : linf_norm f = - (linf_lub f).1 := idpath.

  Lemma linf_norm_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsLinf f} (t : R) (b : ess_bound f t) : linf_norm f ≤ t.
  Proof.
    pose proof (fst (linf_lub f).2 (- t) (transport (ess_bound f) (Ropp_involutive t)^ b)).
    unfold linf_norm. linarith.
  Qed.

  Lemma le_linf_norm `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsLinf f} (c : R) (h : forall t, ess_bound f t -> c ≤ t)
    : c ≤ linf_norm f.
  Proof.
    pose proof (snd (linf_lub f).2 (- c) (fun y b => ltac:(pose proof (h (- y) b); linarith))).
    unfold linf_norm. linarith.
  Qed.

  Lemma linf_norm_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsLinf f} : 0 ≤ linf_norm f.
  Proof. exact (le_linf_norm f 0 (fun t b => fst b)). Qed.

  (** * 3. The bound is attained *)

  Theorem linf_norm_ess_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (f : X -> R) `{!IsLinf f} : ess_bound f (linf_norm f).
  Proof.
    split; [exact (linf_norm_nonneg f) |].
    pose (U := fun n => above f (linf_norm f + / INR (S n))).
    pose proof (fun n => measurable_above f (linf_norm f + / INR (S n))) as mU.
    assert (zU : forall n, mu (U n) = 0).
    { intros n. pose proof (Rinv_pos _ (INR_S_pos n)) as hn.
      pose (c := linf_norm f + / INR (S n)).
      destruct (LEM (merely {t : R & (ess_bound f t * (t < c))%type}) _) as [e | e].
      - refine (Trunc_rec _ e). intros [t [bt lt]]. apply le_zero_eq. rewrite <- (snd bt).
        exact (emeasure_mono mu _ _ (mU n) (measurable_above f t)
                 (above_mono f t _ (Rlt_le_incl _ _ lt))).
      - apply Empty_rec.
        assert (hc : c ≤ linf_norm f).
        { apply le_linf_norm. intros t bt.
          destruct (Rle_lt_dec c t) as [l | l]; [exact l |].
          destruct (e (tr (t; (bt, l)))). }
        unfold c in hc. linarith. }
    apply le_zero_eq.
    refine (transitivity (emeasure_mono mu _ _ (measurable_above f _) (measurable_sup U mU) _) _).
    - intros x l.
      change (linf_norm f < Rabs (f x)) in l.
      assert (d : 0 < Rabs (f x) - linf_norm f) by linarith.
      refine (Trunc_functor _ _ (archimedes_inv _ d)). intros [N hN]. exists N.
      change (linf_norm f + / INR (S N) < Rabs (f x)). linarith.
    - refine (transitivity (emeasure_countable_subadditive mu U mU) _).
      rewrite (esum_eventually_zero _ 0 (fun n _ => zU n)). exact (reflexivity _).
  Qed.

  Definition linf_ae `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f : X -> R) `{!IsLinf f} : ae mu (fun x => Rabs (f x) ≤ linf_norm f)
    := ae_of_ess_bound f _ (linf_norm_ess_bound f).

  Lemma linf_norm_le_of_ae `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f : X -> R) `{!IsLinf f} (t : R) (ht : 0 ≤ t)
    (a : ae mu (fun x => Rabs (f x) ≤ t))
    : linf_norm f ≤ t.
  Proof. exact (linf_norm_le f t (ess_bound_of_ae f t ht a)). Qed.

  (** * 4. Almost-everywhere equality *)

  Lemma ess_bound_ae_eq `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f g : X -> R) `{!IsMeasurableMap f} `{!IsMeasurableMap g}
    (h : ae_eq mu f g) (t : R) (b : ess_bound f t)
    : ess_bound g t.
  Proof.
    refine (ess_bound_of_ae g t (fst b) (ae_mono mu _ _ _ (ae_and mu _ _ h (ae_of_ess_bound f t b)))).
    intros x [e l]. exact (transport (fun s => Rabs s ≤ t) e l).
  Qed.

  Lemma islinf_ae_eq `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f g : X -> R) `{!IsLinf f} `{!IsMeasurableMap g} (h : ae_eq mu f g)
    : IsLinf g.
  Proof.
    split; [exact _ |].
    exact (Trunc_functor _ (fun tb => (tb.1; ess_bound_ae_eq f g h tb.1 tb.2)) linf_bounded).
  Qed.

  Theorem linf_norm_ae_eq `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    (f g : X -> R) `{!IsLinf f} `{!IsLinf g} (h : ae_eq mu f g)
    : linf_norm f = linf_norm g.
  Proof.
    apply Rle_antisym.
    - exact (linf_norm_le f _ (ess_bound_ae_eq g f (ae_eq_sym mu _ _ h) _ (linf_norm_ess_bound g))).
    - exact (linf_norm_le g _ (ess_bound_ae_eq f g h _ (linf_norm_ess_bound f))).
  Qed.

  Theorem ae_zero_of_linf_norm `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (f : X -> R) `{!IsLinf f} (z : linf_norm f = 0)
    : ae_eq mu f (fun _ => 0).
  Proof.
    refine (ae_mono mu _ _ _ (linf_ae f)). intros x l. rewrite z in l.
    exact (Rabs_eq_0 _ (Rle_antisym _ _ l (Rabs_pos _))).
  Qed.

  Lemma linf_norm_of_ae_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (f : X -> R) `{!IsLinf f} (h : ae_eq mu f (fun _ => 0))
    : linf_norm f = 0.
  Proof.
    apply Rle_antisym; [| exact (linf_norm_nonneg f)].
    refine (linf_norm_le_of_ae f 0 (Rle_refl 0) (ae_mono mu _ _ _ h)). intros x e.
    rewrite e, Rabs_R0. exact (Rle_refl 0).
  Qed.

End EssentialSup.
