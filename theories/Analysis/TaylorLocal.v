(** A local second-order Taylor bound. Let [l] have the derivative
    [l'], and [l'] the derivative [l''], at every point within [δ] of
    [a], with [|l''| ≤ M] there. Then for [|t - a| < δ],
    [|l t - l a - (t - a) l' a| ≤ M (t - a)²] ([taylor_local]). The
    first derivative stays within [M |s|] of [l' a] at [a + s] for
    [|s| ≤ |t - a|], and the increment of [l] along the segment then
    differs from [(t - a) l' a] by at most [M |t - a| · |t - a|]: both
    steps are PartialIncrement's [segment_increment]. The bound has no
    factor [½]; DerivativeBound's [taylor1_bound] has it, but asks for
    the bound on all of [R].

    Original; the Lagrange form of Taylor's theorem at order one, as a
    bound, restricted to an interval.

    Contents:
    1. The local bound
    2. Examples

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import Derivatives ChainRule PartialIncrement.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. The local bound *)

Section TaylorLocal.

  (** The derivative moves by at most [M |s|] from [a] to [a + s]. *)
  Lemma derivative_local `{lem : ExcludedMiddle} `{ua : Univalence}
      (l' l'' : R -> R) (a delta M : R)
      (hd2 : forall t, Rabs (t - a) < delta -> derivable_pt_lim l' t (l'' t))
      (hb : forall t, Rabs (t - a) < delta -> Rabs (l'' t) ≤ M)
      (s : R) (hs : Rabs s < delta) : Rabs (l' (a + s) - l' a) ≤ M * Rabs s.
  Proof.
    assert (e : forall u, a + u - a = u) by (intro u; cring_paths).
    pose proof (segment_increment (fun u => l' (a + u)) s 0 M) as k. cbv beta in k.
    assert (e2 : l' (a + s) - l' (a + 0) - s * 0 = l' (a + s) - l' a)
      by (rewrite Rplus_0_r; cring_paths).
    rewrite e2 in k. apply k.
    intros u hu. exists (l'' (a + u)). split.
    - apply derivable_pt_lim_shift. apply hd2. rewrite e. exact (Rle_lt_trans _ _ _ hu hs).
    - assert (z : l'' (a + u) - 0 = l'' (a + u)) by cring_paths. rewrite z.
      apply hb. rewrite e. exact (Rle_lt_trans _ _ _ hu hs).
  Qed.

  Theorem taylor_local `{lem : ExcludedMiddle} `{ua : Univalence}
      (l l' l'' : R -> R) (a delta M : R)
      (hd1 : forall t, Rabs (t - a) < delta -> derivable_pt_lim l t (l' t))
      (hd2 : forall t, Rabs (t - a) < delta -> derivable_pt_lim l' t (l'' t))
      (hb : forall t, Rabs (t - a) < delta -> Rabs (l'' t) ≤ M) (t : R) (ht : Rabs (t - a) < delta)
    : Rabs (l t - l a - (t - a) * l' a) ≤ M * ((t - a) * (t - a)).
  Proof.
    assert (e : forall u, a + u - a = u) by (intro u; cring_paths).
    assert (hM : 0 ≤ M).
    { refine (Rle_trans _ _ _ (Rabs_pos (l'' a)) (hb a _)).
      assert (z : a - a = 0) by cring_paths. rewrite z, Rabs_R0.
      exact (Rle_lt_trans _ _ _ (Rabs_pos _) ht). }
    set (b := t - a).
    pose proof (segment_increment (fun u => l (a + u)) b (l' a) (M * Rabs b)) as k. cbv beta in k.
    assert (et : a + b = t) by (unfold b; cring_paths).
    rewrite et, Rplus_0_r in k.
    assert (sq : M * Rabs b * Rabs b = M * (b * b)).
    { assert (q : Rabs b * Rabs b = b * b).
      { rewrite <- Rabs_mult. apply Rabs_pos_eq. exact (Rle_0_sqr b). }
      rewrite <- q. cring_paths. }
    rewrite <- sq. apply k.
    intros u hu. exists (l' (a + u)). split.
    - apply derivable_pt_lim_shift. apply hd1. rewrite e. exact (Rle_lt_trans _ _ _ hu ht).
    - refine (Rle_trans _ _ _ (derivative_local l' l'' a delta M hd2 hb u (Rle_lt_trans _ _ _ hu ht)) _).
      exact (Rmult_le_compat_l _ _ _ hM hu).
  Qed.

End TaylorLocal.

(** * 2. Examples *)

(** At the centre the bound reads [|l a - l a - 0 · l' a| ≤ M · 0]. *)
Example taylor_local_centre `{lem : ExcludedMiddle} `{ua : Univalence}
    (l l' l'' : R -> R) (a delta M : R)
  (hd1 : forall t, Rabs (t - a) < delta -> derivable_pt_lim l t (l' t))
  (hd2 : forall t, Rabs (t - a) < delta -> derivable_pt_lim l' t (l'' t))
  (hb : forall t, Rabs (t - a) < delta -> Rabs (l'' t) ≤ M) (ha : Rabs (a - a) < delta)
  : Rabs (l a - l a - (a - a) * l' a) ≤ M * ((a - a) * (a - a))
  := taylor_local l l' l'' a delta M hd1 hd2 hb a ha.
