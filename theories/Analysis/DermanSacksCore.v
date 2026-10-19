(** The recursion of Derman and Sacks without growth factors. Let [ξ]
    be non-negative with [ξₙ₊₁ ≤ max (αₙ, ξₙ + dₙ - eₙ)], where [αₙ → 0],
    the partial sums of [d] are Cauchy, [eₙ ≥ 0] and [Σ eₙ] diverges.
    Then [ξₙ → 0]: shifted by the partial sums of [d] from a start [k],
    the recursion stays below the larger of a constant [p] bounding
    [αₙ] minus those sums, and [ξ k] minus the sums of [e] from [k]; the
    latter eventually falls below [p]. Lemmas on maxima: monotone,
    lowered by a constant, scaled by a non-negative factor. Example: a
    maximum lowered by a non-negative amount.

    Re-proved from FormalML QLearn/Dvoretzky ([DS_1_helper],
    [DS_1_part1], [DS_1_part2]; lines 745-1282 read; Koundinya Vajjha,
    Avraham Shinnar, Barry Trager, Vasily Pestun, Nathan Fulton; IBM's
    FormalML project).
    Changes: no maximum over a list of restart points ([DS_1_helper]'s
    [Rmax_list]): one invariant, the larger of a constant and the start
    minus the sums of [e], bounds the recursion shifted by the partial
    sums of [d]; the growth factors [1 + bₙ] are removed first
    ([Analysis/DermanSacks]); divergence as [cv_infty]; no decidable
    order of the reals.

    Contents:
    1. Maxima
    2. The recursion with [bₙ = 0]
    3. Examples

    Layer: Analysis.
    Dependencies: ProductDivergent, CauchyComplete, Sequences; Numbers
    Linarith; Reals Axioms, Ring, Order, Inequalities, Abs, Dist, MinMax;
    Hierarchy Operations, Notations, RangeSum, OrderedRing; HoTT Basics, Types,
    Truncations, Spaces.Nat.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences CauchyComplete ProductDivergent.
Local Open Scope hierarchy_scope.

(** * 1. Maxima *)

Lemma Rmax_mono (x y x' y' : R) (hx : x ≤ x') (hy : y ≤ y') : Rmax x y ≤ Rmax x' y'.
Proof.
  exact (Rmax_lub _ _ _ (Rle_trans _ _ _ hx (Rmax_l _ _)) (Rle_trans _ _ _ hy (Rmax_r _ _))).
Qed.

Lemma Rmax_sub_le (x y t : R) : Rmax x y - t ≤ Rmax (x - t) (y - t).
Proof.
  pose proof (Rmax_l (x - t) (y - t)). pose proof (Rmax_r (x - t) (y - t)).
  assert (h : Rmax x y ≤ Rmax (x - t) (y - t) + t) by (apply Rmax_lub; linarith). linarith.
Qed.

(** Lowering the second argument by [t ≥ 0] lowers the maximum by at most [t]. *)
Lemma Rmax_sub_nonneg (p x t : R) (ht : 0 ≤ t) : Rmax p x - t ≤ Rmax p (x - t).
Proof.
  pose proof (Rmax_l p (x - t)). pose proof (Rmax_r p (x - t)).
  assert (h : Rmax p x ≤ Rmax p (x - t) + t) by (apply Rmax_lub; linarith). linarith.
Qed.

Lemma Rmax_mult_le (x y t : R) (ht : 0 ≤ t) : Rmax x y * t ≤ Rmax (x * t) (y * t).
Proof.
  refine (Rmax_case (fun m => m * t ≤ Rmax (x * t) (y * t)) x y (Rmax_l _ _) (Rmax_r _ _)).
Qed.

(** * 2. The recursion with [bₙ = 0] *)

Section Core.
  Context (alpha d e xi : nat -> R) (he : forall n, 0 ≤ e n) (hxi : forall n, 0 ≤ xi n)
    (ha : Un_cv alpha 0) (hd : Cauchy_crit (sum_range d)) (hE : cv_infty (sum_range e))
    (hrec : forall n, xi (S n) ≤ Rmax (alpha n) (xi n + d n - e n)).

  Local Notation Sd := (sum_range d).
  Local Notation Se := (sum_range e).

  (** Shifted by the partial sums of [d] from [k], [ξ] stays below the larger of [p] and
      [ξ k] minus the sums of [e] from [k]. *)
  Lemma core_invariant (p : R) (k : nat) (hp : forall j, alpha (j + k)%nat - (Sd (S j + k) - Sd k) ≤ p)
    (j : nat)
    : xi (j + k)%nat - (Sd (j + k) - Sd k) ≤ Rmax p (xi k - (Se (j + k) - Se k)).
  Proof.
    induction j as [| j IH].
    - change (xi k - (Sd k - Sd k) ≤ Rmax p (xi k - (Se k - Se k))).
      refine (Rle_trans _ _ _ _ (Rmax_r _ _)). refine (Rle_rewrite_l _ (Rle_refl _)). ring_paths.
    - change (xi (S (j + k)) - (Sd (j + k) + d (j + k)%nat - Sd k)
              ≤ Rmax p (xi k - (Se (j + k) + e (j + k)%nat - Se k))).
      pose proof (Rmax_sub_le (alpha (j + k)%nat) (xi (j + k)%nat + d (j + k)%nat - e (j + k)%nat)
                    (Sd (j + k) + d (j + k)%nat - Sd k)) as m1.
      pose proof (hrec (j + k)%nat) as m0.
      pose proof (Rmax_sub_nonneg p (xi k - (Se (j + k) - Se k)) (e (j + k)%nat) (he _)) as m2.
      pose proof (hp j) as h. change (Sd (S j + k)) with (Sd (j + k) + d (j + k)%nat) in h.
      assert (m3 : Rmax (alpha (j + k)%nat - (Sd (j + k) + d (j + k)%nat - Sd k))
                     (xi (j + k)%nat + d (j + k)%nat - e (j + k)%nat - (Sd (j + k) + d (j + k)%nat - Sd k))
                   ≤ Rmax p (Rmax p (xi k - (Se (j + k) - Se k)) - e (j + k)%nat)).
      { refine (Rmax_mono _ _ _ _ h _). linarith. }
      assert (m4 : Rmax p (Rmax p (xi k - (Se (j + k) - Se k)) - e (j + k)%nat)
                   ≤ Rmax p (xi k - (Se (j + k) + e (j + k)%nat - Se k))).
      { refine (Rmax_lub _ _ _ (Rmax_l _ _) (Rle_trans _ _ _ m2 (Rle_rewrite_r _ (Rle_refl _)))).
        assert (q : xi k - (Se (j + k) - Se k) - e (j + k)%nat = xi k - (Se (j + k) + e (j + k)%nat - Se k))
          by ring_paths.
        rewrite q. reflexivity. }
      linarith.
  Qed.

  (** Below [p] at the start's offsets, and with the sums of [e] past [ξ k], [ξ] is small. *)
  Lemma core_small (eps p : R) (k n : nat) (hk : (k <= n)%nat) (hp0 : 0 ≤ p)
    (hp : forall j, alpha (j + k)%nat - (Sd (S j + k) - Sd k) ≤ p)
    (hS : Rabs (Sd n - Sd k) < eps - p) (hE' : xi k + Se k < Se n)
    : xi n < eps.
  Proof.
    pose proof (core_invariant p k hp (n - k)) as h. rewrite (nat_add_sub_l_cancel hk) in h.
    assert (m : Rmax p (xi k - (Se n - Se k)) ≤ p) by (apply Rmax_lub; [exact (Rle_refl _) | linarith]).
    pose proof (Rle_abs (Sd n - Sd k)). linarith.
  Qed.

  Theorem core_lim_0 : Un_cv xi 0.
  Proof.
    intros eps heps. pose proof (Rhalf_pos _ heps) as h2. pose proof (Rhalf_pos _ h2) as h4.
    pose proof (Rhalf_sum eps). pose proof (Rhalf_sum (eps / 2)).
    pose proof (ha _ h2) as k1. pose proof (hd _ h4) as k2. strip_truncations.
    destruct k1 as [K1 hK1], k2 as [K2 hK2].
    set (k := (K1 + K2)%nat).
    refine (Trunc_functor (-1) _ (hE (xi k + Se k))). intros [N hN]. exists (N + k)%nat.
    intros n hn. rewrite Rdist_0_r, (Rabs_pos_eq _ (hxi n)).
    refine (core_small eps (eps / 2 + eps / 2 / 2) k n (leq_trans (leq_add_l k N) hn) _ (fun j => _) _
              (hN n (leq_trans (leq_add_r N k) hn))).
    - linarith.
    - pose proof (hK1 (j + k)%nat (leq_trans (leq_add_r K1 K2) (leq_add_l k j))) as a1.
      pose proof (hK2 (S j + k)%nat k (leq_trans (leq_add_l K2 K1) (leq_add_l k (S j)))
                    (leq_add_l K2 K1)) as a2.
      rewrite Rdist_0_r in a1. unfold Rdist in a2.
      pose proof (Rle_abs (alpha (j + k)%nat)). pose proof (Rle_abs (- (Sd (S j + k) - Sd k))).
      rewrite Rabs_Ropp in *. linarith.
    - pose proof (hK2 n k (leq_trans (leq_trans (leq_add_l K2 K1) (leq_add_l k N)) hn)
                    (leq_add_l K2 K1)) as a2.
      unfold Rdist in a2. linarith.
  Qed.
End Core.

(** * 3. Examples *)

Example Rmax_sub_two : Rmax 3 1 - 2 ≤ Rmax 3 (1 - 2).
Proof. exact (Rmax_sub_nonneg 3 1 2 (Rlt_le_incl _ _ Rlt_0_2)). Qed.
