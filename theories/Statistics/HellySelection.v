(** Helly's selection theorem: a uniformly bounded sequence of
    nondecreasing functions [F n : R -> R] has a subsequence that
    converges at every continuity point of a nondecreasing,
    right-continuous function [G] with the same bound
    ([helly_selection]). [Analysis/DiagonalSubsequence] gives a
    subsequence converging at every grid point [g_j] of
    [Measure/RealDense], to [l_j]; [G t] is the infimum of [l_j] over
    the grid points [g_j > t] ([helly_limit]). Above [t] the values
    [F (φ k) t ≤ F (φ k) g_j → l_j] stay below [G t + ε]; below, a grid
    point [g_i] in [(t - δ / 2, t)] has [l_i ≥ G (t - δ / 2)], close to
    [G t] when [G] is continuous at [t].

    Original, following Avigad, Hölzl and Serafin, "A formally verified
    proof of the central limit theorem", arXiv 1405.7012v3, section 4.4,
    p. 31 ([Helly_selection]), for the statement; the paper assumes each
    [F n] right-continuous, which this proof does not use.

    Contents:
    1. The limit function
    2. Convergence at continuity points
    3. Examples

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CompleteField.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity FunctionLimits LimitOrder
  MonotoneSubsequence DiagonalSubsequence IntervalCover.
From Quince.Measure Require Import RealDense.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.

(** * 1. The limit function *)

Section Helly.
  Context `{Funext}.
  Variables (F : nat -> R -> R) (M : R)
    (hm : forall n s t, s ≤ t -> F n s ≤ F n t).

  (** The subsequence, and the limits [l_j] at the grid points. *)
  Definition helly_index `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall n t, Rabs (F n t) ≤ M) : nat -> nat
    := diagonal (fun j n => F n (grid_point j)) M (fun j n => hb n (grid_point j)).
  Definition helly_grid `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall n t, Rabs (F n t) ≤ M) (j : nat) : R
    := diagonal_limit (fun j n => F n (grid_point j)) M (fun j n => hb n (grid_point j)) j.

  Lemma helly_grid_converges `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall n t, Rabs (F n t) ≤ M) (j : nat)
    : Un_cv (fun k => F (helly_index hb k) (grid_point j)) (helly_grid hb j).
  Proof.
    exact (diagonal_converges (fun j n => F n (grid_point j)) M (fun j n => hb n (grid_point j)) j).
  Qed.

  Lemma helly_grid_lower `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall n t, Rabs (F n t) ≤ M) (j : nat) : - M ≤ helly_grid hb j.
  Proof.
    apply (Un_cv_ge_const _ _ _ (helly_grid_converges hb j)). intro k.
    pose proof (Rle_abs (- F (helly_index hb k) (grid_point j))) as h.
    rewrite Rabs_Ropp in h. pose proof (hb (helly_index hb k) (grid_point j)). linarith.
  Qed.

  Lemma helly_grid_upper `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall n t, Rabs (F n t) ≤ M) (j : nat) : helly_grid hb j ≤ M.
  Proof.
    apply (Un_cv_le_const _ _ _ (helly_grid_converges hb j)). intro k.
    exact (Rle_trans _ _ _ (Rle_abs _) (hb _ _)).
  Qed.

  (** [G t]: the infimum of [l_j] over the grid points above [t]. *)
  Lemma helly_limit_spec `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall n t, Rabs (F n t) ≤ M) (t : R)
    : {c : R & (forall j, t < grid_point j -> c ≤ helly_grid hb j)
               * (forall r, (forall j, t < grid_point j -> r ≤ helly_grid hb j) -> r ≤ c)
               * (forall e, 0 < e -> merely {j : nat & (t < grid_point j)
                                                 * (helly_grid hb j < c + e)})}.
  Proof.
    pose (E := fun r : R => Build_HProp
      (merely {j : nat & (t < grid_point j) * (r = - helly_grid hb j)})).
    assert (inE : forall j, t < grid_point j -> E (- helly_grid hb j)).
    { intros j v. exact (tr (j; (v, idpath))). }
    assert (ubE : is_upper_bound_pred E M).
    { intros r hr. strip_truncations. destruct hr as [j [_ e]]. rewrite e.
      pose proof (helly_grid_lower hb j). linarith. }
    assert (ne : merely {r : R & E r}).
    { pose proof (grid_point_above t) as h. strip_truncations. destruct h as [j v].
      exact (tr (- helly_grid hb j; inE j v)). }
    destruct (completeness E (tr (M; ubE)) ne) as [m [ub least]].
    refine (- m; ((_, _), _)).
    - intros j v. pose proof (ub _ (inE j v)). linarith.
    - intros r hr. assert (ubr : is_upper_bound_pred E (- r)).
      { intros s hs. strip_truncations. destruct hs as [j [v e]]. rewrite e.
        pose proof (hr j v). linarith. }
      pose proof (least _ ubr). linarith.
    - intros e he. pose proof (lub_approx E m e (ub, least) he) as h.
      strip_truncations. destruct h as [r [er lr]].
      strip_truncations. destruct er as [j [v ea]]. refine (tr (j; (v, _))).
      rewrite ea in lr. linarith.
  Qed.

  Definition helly_limit `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall n t, Rabs (F n t) ≤ M) (t : R) : R := (helly_limit_spec hb t).1.

  Definition helly_limit_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall n t, Rabs (F n t) ≤ M) (t : R) (j : nat) (v : t < grid_point j)
    : helly_limit hb t ≤ helly_grid hb j
    := fst (fst (helly_limit_spec hb t).2) j v.

  Definition helly_limit_greatest `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall n t, Rabs (F n t) ≤ M) (t r : R)
    (h : forall j, t < grid_point j -> r ≤ helly_grid hb j)
    : r ≤ helly_limit hb t
    := snd (fst (helly_limit_spec hb t).2) r h.

  Definition helly_limit_approx `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall n t, Rabs (F n t) ≤ M) (t e : R) (he : 0 < e)
    : merely {j : nat & (t < grid_point j) * (helly_grid hb j < helly_limit hb t + e)}
    := snd (helly_limit_spec hb t).2 e he.

  Lemma helly_limit_mono `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall n t, Rabs (F n t) ≤ M) (s t : R) (hst : s ≤ t)
    : helly_limit hb s ≤ helly_limit hb t.
  Proof.
    apply (helly_limit_greatest hb). intros j v. apply (helly_limit_le hb). linarith.
  Qed.

  Lemma helly_limit_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall n t, Rabs (F n t) ≤ M) (t : R) : Rabs (helly_limit hb t) ≤ M.
  Proof.
    apply Rabs_le.
    - apply (helly_limit_greatest hb). intros j _. exact (helly_grid_lower hb j).
    - pose proof (grid_point_above t) as h. strip_truncations. destruct h as [j v].
      exact (Rle_trans _ _ _ (helly_limit_le hb t j v) (helly_grid_upper hb j)).
  Qed.

  Lemma helly_limit_right_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall n t, Rabs (F n t) ≤ M) (t e : R) (he : 0 < e)
    : merely {d : R & (0 < d)
               * forall s, t ≤ s -> s < t + d -> helly_limit hb s < helly_limit hb t + e}.
  Proof.
    pose proof (helly_limit_approx hb t e he) as h. strip_truncations.
    destruct h as [j [v lj]]. apply tr. exists (grid_point j - t). split.
    - linarith.
    - intros s _ hs. assert (hsj : s < grid_point j) by linarith.
      pose proof (helly_limit_le hb s j hsj). linarith.
  Qed.

  (** * 2. Convergence at continuity points *)

  Lemma helly_converges `{lem : ExcludedMiddle} `{ua : Univalence}
    (hb : forall n t, Rabs (F n t) ≤ M) (t : R) (ct : continuity_pt (helly_limit hb) t)
    : Un_cv (fun k => F (helly_index hb k) t) (helly_limit hb t).
  Proof.
    intros eps he.
    assert (he2 : 0 < eps / 2) by linarith.
    pose proof (helly_limit_approx hb t _ he2) as h1. strip_truncations.
    destruct h1 as [j [vj lj]].
    pose proof (helly_grid_converges hb j _ he2) as c1. strip_truncations.
    destruct c1 as [N1 hN1].
    pose proof (ct _ he2) as h2. strip_truncations. destruct h2 as [d [hd hnear]].
    assert (hd2 : t - d / 2 < t) by linarith.
    pose proof (grid_point_between _ _ hd2) as h3. strip_truncations.
    destruct h3 as [i [vi1 vi2]].
    pose proof (helly_grid_converges hb i _ he2) as c2. strip_truncations.
    destruct c2 as [N2 hN2].
    assert (hs : Rdist (helly_limit hb (t - d / 2)) (helly_limit hb t) < eps / 2).
    { apply hnear.
      - intro e. rewrite e in hd2. linarith.
      - unfold Rdist. rewrite Rabs_left; linarith. }
    apply Rabs_def2 in hs. destruct hs as [hs1 hs2].
    pose proof (helly_limit_le hb _ i vi1) as gi.
    apply tr. exists (N1 + N2)%nat. intros k hk.
    pose proof (Rabs_def2 _ _ (hN1 k (leq_trans (leq_add_r _ _) hk))) as [a1 a2].
    pose proof (Rabs_def2 _ _ (hN2 k (leq_trans (leq_add_l _ _) hk))) as [b1 b2].
    assert (m1 : F (helly_index hb k) t ≤ F (helly_index hb k) (grid_point j))
      by (apply hm; linarith).
    assert (m2 : F (helly_index hb k) (grid_point i) ≤ F (helly_index hb k) t)
      by (apply hm; linarith).
    unfold Rdist. apply Rabs_def1; linarith.
  Qed.

End Helly.

Theorem helly_selection `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (F : nat -> R -> R) (M : R)
  (hm : forall n s t, s ≤ t -> F n s ≤ F n t) (hb : forall n t, Rabs (F n t) ≤ M)
  : {φ : nat -> nat & increasing_index φ
      * {G : R -> R & (forall s t, s ≤ t -> G s ≤ G t)
          * (forall t, Rabs (G t) ≤ M)
          * (forall t e, 0 < e -> merely {d : R & (0 < d)
               * forall s, t ≤ s -> s < t + d -> G s < G t + e})
          * (forall t, continuity_pt G t -> Un_cv (fun k => F (φ k) t) (G t))}}.
Proof.
  refine (helly_index F M hb; (diagonal_increasing _ _ _, (helly_limit F M hb; _))).
  refine (((_, _), _), _).
  - exact (helly_limit_mono F M hb).
  - exact (helly_limit_bound F M hb).
  - exact (helly_limit_right_continuous F M hb).
  - exact (helly_converges F M hm hb).
Qed.

(** * 3. Examples *)

(** For a constant sequence of constant functions, every grid limit, and
    so the limit function, is the constant. *)
Example helly_limit_const `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (c M : R) (hc : Rabs c ≤ M) (t : R)
  : helly_limit (fun _ _ => c) M (fun _ _ => hc) t = c.
Proof.
  assert (g : forall j, helly_grid (fun _ _ => c) M (fun _ _ => hc) j = c).
  { intro j. exact (UL_sequence _ _ _ (helly_grid_converges _ _ _ j) (Un_cv_const c)). }
  apply Rle_antisym.
  - pose proof (grid_point_above t) as h. strip_truncations. destruct h as [j v].
    rewrite <- (g j). exact (helly_limit_le _ _ _ t j v).
  - apply helly_limit_greatest. intros j _. rewrite (g j). exact (Rle_refl c).
Qed.

