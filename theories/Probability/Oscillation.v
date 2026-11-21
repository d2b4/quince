(** A convergence criterion for real sequences by oscillation. A sequence
    [y] crosses [[a, b]] often when, after every index, it is at most [a]
    at one index and at least [b] at a later one. If [y] crosses no
    interval between two grid points of Measure/RealDense often, and is
    infinitely often in [[-M, M]] (Combinatorics/InfinitelyOften's
    [infinitely]), then it converges: its limit is the
    least upper bound of the reals it is eventually above, its lower
    limit. Below that bound [y] is eventually above every real; were it
    infinitely often above the bound by [ε], it would cross often an
    interval between grid points just above the bound.

    Re-proved from FormalML ProbTheory/MartingaleConvergence (the
    pointwise step of [martingale_convergence], where a sequence with
    lower limit below a rational [a] and upper limit above a rational
    [b] upcrosses [[a, b]] infinitely often; the module names no author;
    IBM's FormalML project).
    Changes: no extended lower and upper limits; the lower limit taken
    from the completeness axiom only for a sequence infinitely often
    bounded, as in Analysis/CauchyComplete; rational endpoints replaced
    by the grid points of Measure/RealDense.

    Contents:
    1. Crossing often
    2. The limit

    Layer: Probability.

    Provenance: FormalML; module ProbTheory/MartingaleConvergence (the
    pointwise step of `martingale_convergence`, lines 2748-2756 and 2850-2880
    read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 3763 upstream
    lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist Completeness.
From Quince.Analysis Require Import Sequences CauchyComplete AbsoluteSeries.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import RealDense.
From Quince.Combinatorics Require Import InfinitelyOften.

Local Open Scope hierarchy_scope.

Section Oscillation.


  (** * 1. Crossing often *)

  Definition crosses_often (y : nat -> R) (a b : R) : Type
    := forall N : nat,
       merely {n : nat & {n' : nat
         & ((N <= n)%nat * (n < n')%nat * (y n ≤ a) * (b ≤ y n'))%type}}.

  Lemma crosses_of_often (y : nat -> R) (a b : R) (h1 : infinitely (fun n => y n ≤ a))
    (h2 : infinitely (fun n => b ≤ y n))
    : crosses_often y a b.
  Proof.
    intros N. pose proof (h1 N) as t1. strip_truncations. destruct t1 as [n [hn la]].
    pose proof (h2 (S n)) as t2. strip_truncations. destruct t2 as [n' [hn' lb]].
    exact (tr (n; (n'; (hn, hn', la, lb)))).
  Qed.

  Example crosses_often_const (a : R) : crosses_often (fun _ => a) a a.
  Proof. apply crosses_of_often; intros N; exact (tr (N; (leq_refl N, Rle_refl a))). Qed.

  Definition no_grid_crossing `{lem : ExcludedMiddle} `{ua : Univalence} (y : nat -> R) : Type
    := forall i j : nat, grid_point i < grid_point j
       -> ~ crosses_often y (grid_point i) (grid_point j).

  Example no_grid_crossing_at `{lem : ExcludedMiddle} `{ua : Univalence} (y : nat -> R)
    : no_grid_crossing y = forall i j : nat, grid_point i < grid_point j
                           -> ~ crosses_often y (grid_point i) (grid_point j) := idpath.

  (** A sequence crossing no grid interval often is not infinitely often
      at most [l] and infinitely often at least [L > l]. *)
  Lemma no_alternation `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : nat -> R) (hc : no_grid_crossing y) (l L : R) (p : l < L)
    (h1 : infinitely (fun n => y n ≤ l)) (h2 : infinitely (fun n => L ≤ y n))
    : Empty.
  Proof.
    pose proof (grid_point_between l L p) as gi. strip_truncations. destruct gi as [i [li iL]].
    pose proof (grid_point_between (grid_point i) L iL) as gj. strip_truncations.
    destruct gj as [j [ij jL]].
    refine (hc i j ij (crosses_of_often y _ _ _ _)); intros N.
    - refine (Trunc_functor (-1) _ (h1 N)). intros [n [hn q]]. exists n. split; [exact hn | linarith].
    - refine (Trunc_functor (-1) _ (h2 N)). intros [n [hn q]]. exists n. split; [exact hn | linarith].
  Qed.

  (** * 2. The limit *)

  Section Limit.

    Context (y : nat -> R) (M : R).

    Lemma osc_bound `{lem : ExcludedMiddle} `{ua : Univalence}
        (hM : infinitely (fun n => Rabs (y n) ≤ M)) : bound (eventually_below y).
    Proof.
      apply tr. exists M. intros x e. strip_truncations. destruct e as [N hN].
      pose proof (hM N) as t. strip_truncations. destruct t as [n [hn q]].
      pose proof (hN n hn). pose proof (Rle_abs (y n)). linarith.
    Qed.

    Lemma osc_inhabited `{lem : ExcludedMiddle} `{ua : Univalence}
        (hc : no_grid_crossing y) (hM : infinitely (fun n => Rabs (y n) ≤ M))
        : eventually_below y (- M - 1).
    Proof.
      destruct (LEM (eventually_below y (- M - 1)) _) as [e | ne]; [exact e |].
      apply Empty_rec. refine (no_alternation y hc (- M - 1) (- M) _ _ _).
      - linarith.
      - refine (infinitely_of_not_eventually (fun n => - M - 1 < y n) _ _ ne). intros n q.
        destruct (Rle_lt_dec (y n) (- M - 1)) as [l | l]; [destruct (q l) | exact l].
      - intros N. refine (Trunc_functor (-1) _ (hM N)). intros [n [hn q]]. exists n.
        split; [exact hn |]. pose proof (Rle_abs (- y n)). rewrite Rabs_Ropp in X. linarith.
    Qed.

    Lemma osc_cv_lub `{lem : ExcludedMiddle} `{ua : Univalence}
        (hc : no_grid_crossing y) (l : R) (hl : is_lub (eventually_below y) l) : Un_cv y l.
    Proof.
      destruct hl as [ub least]. intros eps pe.
      assert (t1 : merely {x : R & (eventually_below y x * (l - eps < x))%type}).
      { destruct (LEM (merely {x : R & (eventually_below y x * (l - eps < x))%type}) _)
          as [t | f]; [exact t |].
        apply Empty_rec. assert (q : l ≤ l - eps).
        { apply least. intros x ex. destruct (Rle_lt_dec x (l - eps)) as [a | a]; [exact a |].
          destruct (f (tr (x; (ex, a)))). }
        linarith. }
      assert (t2 : merely {N : nat & forall n : nat, (N <= n)%nat -> y n < l + eps}).
      { destruct (LEM (merely {N : nat & forall n : nat, (N <= n)%nat -> y n < l + eps}) _)
          as [t | f]; [exact t |].
        apply Empty_rec. refine (no_alternation y hc (l + eps / 2) (l + eps) _ _ _).
        - linarith.
        - refine (infinitely_of_not_eventually (fun n => l + eps / 2 < y n) _ _ _).
          + intros n q. destruct (Rle_lt_dec (y n) (l + eps / 2)) as [a | a];
              [destruct (q a) | exact a].
          + intros e. pose proof (ub _ e). linarith.
        - refine (infinitely_of_not_eventually (fun n => y n < l + eps) _ _ f). intros n q.
          destruct (Rle_lt_dec (l + eps) (y n)) as [a | a]; [destruct (q a) | exact a]. }
      strip_truncations. destruct t1 as [x [ex lx]]. strip_truncations.
      destruct ex as [N1 h1]. destruct t2 as [N2 h2]. apply tr. exists (nat_max N1 N2).
      intros n hn. pose proof (h1 n (leq_trans (leq_nat_max_l N1 N2) hn)).
      pose proof (h2 n (leq_trans (leq_nat_max_r N1 N2) hn)).
      apply Rdist_lt_of_bounds; linarith.
    Qed.

    Definition osc_lim `{lem : ExcludedMiddle} `{ua : Univalence}
        (hc : no_grid_crossing y) (hM : infinitely (fun n => Rabs (y n) ≤ M)) : R
      := (completeness (eventually_below y) (osc_bound hM) (tr (- M - 1; (osc_inhabited hc hM)))).1.

    Example osc_lim_is_lub `{lem : ExcludedMiddle} `{ua : Univalence}
        (hc : no_grid_crossing y) (hM : infinitely (fun n => Rabs (y n) ≤ M))
        : is_lub (eventually_below y) (osc_lim hc hM)
      := (completeness (eventually_below y) (osc_bound hM) (tr (- M - 1; (osc_inhabited hc hM)))).2.

    Theorem osc_cv `{lem : ExcludedMiddle} `{ua : Univalence}
        (hc : no_grid_crossing y) (hM : infinitely (fun n => Rabs (y n) ≤ M))
        : Un_cv y (osc_lim hc hM).
    Proof.
      exact (osc_cv_lub hc _
               (completeness (eventually_below y) (osc_bound hM) (tr (- M - 1; (osc_inhabited hc hM)))).2).
    Qed.

  End Limit.

  Theorem cauchy_of_no_crossing `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : nat -> R) (hc : no_grid_crossing y) (M : R)
    (hM : infinitely (fun n => Rabs (y n) ≤ M))
    : Cauchy_crit y.
  Proof. exact (cv_cauchy y _ (osc_cv y M hc hM)). Qed.

End Oscillation.
