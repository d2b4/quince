(** Extreme values of continuous functions on a closed interval: a
    function continuous at every point of [a, b] is bounded there, and
    it attains its maximum and its minimum. Boundedness is
    Analysis/IntervalCover with no condition on the bounds; for the
    maximum, if every value were below the supremum [M] of the values,
    IntervalCover with the bounds below [M] would give a bound below
    [M], so excluded middle yields a point where the value is [M].

    Original. The statements follow Rocq Stdlib's Rtopology.v and
    Ranalysis1.v ([continuity_ab_maj], [continuity_ab_min]) with the
    truncated existential in place of Stdlib's [exists]; nothing is
    copied.

    Contents:
    1. Continuity on an interval
    2. Boundedness
    3. The maximum and the minimum

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax Abs Dist Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity IntervalCover.
Local Open Scope hierarchy_scope.

(** * 1. Continuity on an interval *)

Definition continuous_on `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a b : R) : Type
  := forall x, a ≤ x -> x ≤ b -> continuity_pt f x.

Example continuous_on_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c a b : R) : continuous_on (fun _ => c) a b
  := fun x _ _ => continuity_pt_const c x.

Section Extreme.

  (** * 2. Boundedness *)

  Theorem continuity_ab_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on f a b)
    : merely {B : R & forall y, a ≤ y -> y ≤ b -> f y ≤ B}.
  Proof.
    refine (Trunc_functor (-1) (fun h => (h.1; snd h.2))
              (interval_cover (fun _ => Unit) f a b (fun _ _ _ _ => tt) hab _)).
    intros c h1 h2.
    refine (Trunc_functor (-1) _ (continuity_pt_full f c (hc c h1 h2) 1 Rlt_0_1)).
    intros [d [pd hd]]. exists d. refine (pd, (f c + 1; (tt, fun y hy => _))).
    exact (Rlt_le_incl _ _ (snd (Rdist_lt_bounds _ _ _ (hd y hy)))).
  Qed.

  (** * 3. The maximum and the minimum *)

  Theorem continuity_ab_maj `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on f a b)
    : merely {x : R & prod (prod (a ≤ x) (x ≤ b)) (forall y, a ≤ y -> y ≤ b -> f y ≤ f x)}.
  Proof.
    set (Im := fun z => Build_HProp (merely {x : R & prod (prod (a ≤ x) (x ≤ b)) (z = f x)})).
    assert (hb : bound Im).
    { refine (Trunc_functor (-1) _ (continuity_ab_bound f a b hab hc)). intros [B hB].
      exists B. intros z hz. refine (Trunc_rec _ hz). intros [x [[h1 h2] e]].
      destruct e^. exact (hB x h1 h2). }
    destruct (completeness Im hb (tr (f a; tr (a; ((Rle_refl a, hab), idpath)))))
      as [M [ub least]].
    destruct (LEM (merely {x : R & prod (prod (a ≤ x) (x ≤ b)) (f x = M)}) _) as [y | n].
    - refine (Trunc_functor (-1) _ y). intros [x [hx e]]. exists x. refine (hx, fun z h1 h2 => _).
      destruct e. exact (ub (f z) (tr (z; ((h1, h2), idpath)))).
    - assert (below : forall x, a ≤ x -> x ≤ b -> f x < M).
      { intros x h1 h2. destruct (ub (f x) (tr (x; ((h1, h2), idpath)))) as [l | e]; [exact l |].
        exact (Empty_rec (n (tr (x; ((h1, h2), e))))). }
      refine (Trunc_rec _ (interval_cover (fun B => B < M) f a b (fun u v => Rmax_lub_lt u v M) hab _)).
      + intros [B [PB hB]].
        refine (Empty_rec (Rlt_not_le _ _ PB (least B _))).
        intros z hz. refine (Trunc_rec _ hz). intros [x [[h1 h2] e]]. destruct e^.
        exact (hB x h1 h2).
      + intros c h1 h2. pose proof (Rlt_minus_pos _ _ (below c h1 h2)) as pm.
        pose proof (Rhalf_pos _ pm) as pe.
        refine (Trunc_functor (-1) _ (continuity_pt_full f c (hc c h1 h2) _ pe)).
        intros [d [pd hd]]. exists d. refine (pd, (f c + (M - f c) / 2; (_, fun y hy => _))).
        * refine (Rlt_rewrite_l (Rhalf_mid M (f c))^ _).
          refine (Rlt_rewrite_r _ (Rlt_plus_pos (M - (M - f c) / 2) _ pe)). cring_paths.
        * exact (Rlt_le_incl _ _ (snd (Rdist_lt_bounds _ _ _ (hd y hy)))).
  Qed.

  Theorem continuity_ab_min `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on f a b)
    : merely {x : R & prod (prod (a ≤ x) (x ≤ b)) (forall y, a ≤ y -> y ≤ b -> f x ≤ f y)}.
  Proof.
    refine (Trunc_functor (-1) _ (continuity_ab_maj (fun x => - f x) a b hab
                                    (fun x h1 h2 => continuity_pt_opp f x (hc x h1 h2)))).
    intros [x [hx h]]. exists x. refine (hx, fun y h1 h2 => _).
    exact (Rle_rewrite_l (Ropp_involutive _) (Rle_rewrite_r (Ropp_involutive _)
             (Ropp_le_contravar _ _ (h y h1 h2)))).
  Qed.

  Lemma continuous_on_Rabs_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on g a b)
    : merely {B : R & forall y, a ≤ y -> y ≤ b -> Rabs (g y) ≤ B}.
  Proof.
    refine (Trunc_rec _ (continuity_ab_bound g a b hab hc)). intros [B HB].
    refine (Trunc_rec _ (continuity_ab_min g a b hab hc)). intros [x [_ Hx]].
    apply tr. exists (Rabs B + Rabs (g x)). intros y y1 y2.
    pose proof (HB y y1 y2) as U. pose proof (Hx y y1 y2) as L.
    pose proof (Rle_abs B) as A1. pose proof (Rabs_pos B) as A2.
    pose proof (Rabs_pos (g x)) as A3.
    pose proof (Rle_abs (- g x)) as A4. rewrite Rabs_Ropp in A4.
    apply Rabs_le; linarith.
  Qed.

End Extreme.
