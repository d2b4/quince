(** The deterministic lemma of Derman and Sacks. Let [ζ] be
    non-negative with [ζₙ₊₁ ≤ max (aₙ, (1 + bₙ) ζₙ + δₙ - cₙ)] from some
    index on, where [aₙ → 0], [bₙ, cₙ ≥ 0], [Σ bₙ] and [Σ δₙ] converge
    and [Σ cₙ] diverges. Then [ζₙ → 0]. Dividing by the products
    [Pₙ = ∏_{k<n} (1 + bₖ)], which lie in [[1, exp (Σ b)]], reduces to
    the recursion without growth factors ([Analysis/DermanSacksCore]),
    with [a], [δ] and [c] weighted by [1 / Pₙ₊₁]: the weighted [δ] still
    has Cauchy partial sums, by Abel's inequality, and the weighted [c]
    still has divergent sums. Example: the products for [bₙ = 1] at two.

    Re-proved from FormalML QLearn/Dvoretzky ([DS_lemma1]; lines
    1283-1521 read; Koundinya Vajjha, Avraham Shinnar, Barry Trager,
    Vasily Pestun, Nathan Fulton; IBM's FormalML project).
    Changes: the recursion divided by the partial products, rather than
    bounded through a maximum over restart points; the divided [δ]
    summable in the Cauchy sense by Abel's inequality
    ([Analysis/AbelSummation]); divergence as [cv_infty]; the start
    index removed by shifting every sequence.

    Contents:
    1. Dividing by the products
    2. From some index on
    3. Examples

    Layer: Analysis.
    Dependencies: DermanSacksCore, AbelSummation, ProductBounds,
    HarmonicSeries, ProductDivergent, CauchyComplete, AbsoluteSeries,
    Exp, Sequences, LimitAlgebra, LimitOrder, Series; Numbers Linarith;
    Reals Axioms, Ring, Order, Inequalities, Abs, Dist, MinMax, Sum,
    Archimedean; Hierarchy Operations, Notations, Ring, RangeSum,
    OrderedRing; HoTT Basics, Types, Truncations, Spaces.Nat.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Ring RangeSum OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist MinMax Sum Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Sequences LimitAlgebra LimitOrder Series CauchyComplete
  AbsoluteSeries InfiniteProduct ProductDivergent HarmonicSeries ProductBounds AbelSummation
  DermanSacksCore.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

#[local] Instance issemiring_R : IsSemiRing R := issemiring_isring.

(** * 1. Dividing by the products *)

Section Divide.
  Context (a b c delta zeta : nat -> R) (ha0 : forall n, 0 ≤ a n) (hb0 : forall n, 0 ≤ b n)
    (hc0 : forall n, 0 ≤ c n) (hz0 : forall n, 0 ≤ zeta n) (ha : Un_cv a 0)
    (lb : R) (hb : infinite_sum b lb) (ld : R) (hdl : infinite_sum delta ld)
    (hc : cv_infty (sum_range c))
    (hrec : forall n, zeta (S n) ≤ Rmax (a n) ((1 + b n) * zeta n + delta n - c n)).

  Local Notation P := (prod_range (fun k => 1 + b k)).

  Lemma prod_ge_1 (n : nat) : 1 ≤ P n.
  Proof.
    induction n as [| n IH]; [exact (Rle_refl _) |].
    assert (q : 1 ≤ 1 + b n) by (pose proof (hb0 n); linarith).
    pose proof (Rlt_le_incl _ _ Rlt_0_1) as z.
    refine (Rle_rewrite_l _ (Rmult_le_compat_nonneg _ _ _ _ z z IH q)). ring_paths.
  Qed.

  Lemma prod_pos (n : nat) : 0 < P n.
  Proof. exact (Rlt_le_trans _ _ _ Rlt_0_1 (prod_ge_1 n)). Qed.

  Lemma prod_incr (n : nat) : P n ≤ P (S n).
  Proof.
    change (P n ≤ P n * (1 + b n)). pose proof (hb0 n).
    refine (Rle_rewrite_l _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (prod_pos n)) (_ : 1 ≤ 1 + b n))).
    - ring_paths.
    - linarith.
  Qed.

  (** The weights [/ Pₙ₊₁], non-increasing in [[exp (- Σ b), 1]]. *)
  Local Notation w n := (/ P (S n)).

  Lemma weight_nonneg (n : nat) : 0 ≤ w n.
  Proof. exact (Rlt_le_incl _ _ (Rinv_pos _ (prod_pos _))). Qed.

  Lemma weight_le_1 (n : nat) : w n ≤ 1.
  Proof.
    refine (Rle_rewrite_r _ (Rinv_le_contravar _ _ Rlt_0_1 (prod_ge_1 (S n)))).
    field_paths. exact (Rlt_Req_neq' _ Rlt_0_1).
  Qed.

  Lemma weight_ge (n : nat) : / exp lb ≤ w n.
  Proof. exact (Rinv_le_contravar _ _ (prod_pos _) (prod_one_plus_bounded b hb0 lb hb (S n))). Qed.

  Lemma divided_rec (n : nat)
    : zeta (S n) / P (S n) ≤ Rmax (a n * w n) (zeta n / P n + delta n * w n - c n * w n).
  Proof.
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (weight_nonneg n) (hrec n)) _).
    refine (Rle_rewrite_r _ (Rmax_mult_le _ _ _ (weight_nonneg n))).
    assert (q : 0 < 1 + b n) by (pose proof (hb0 n); linarith).
    change (P (S n)) with (P n * (1 + b n)).
    apply ap. field_paths. split; refine (Rlt_Req_neq' _ _); [exact q | exact (prod_pos n)].
  Qed.

  Theorem divided_lim_0 : Un_cv (fun n => zeta n / P n) 0.
  Proof.
    refine (core_lim_0 (fun n => a n * w n) (fun n => delta n * w n) (fun n => c n * w n) _
              (fun n => Rmult_le_pos _ _ (hc0 n) (weight_nonneg n))
              (fun n => Rmult_le_pos _ _ (hz0 n) (Rlt_le_incl _ _ (Rinv_pos _ (prod_pos n))))
              _ _ _ divided_rec).
    - refine (Un_cv_squeeze (fun _ => 0) _ a 0 (Un_cv_const 0) ha
                (fun n => Rmult_le_pos _ _ (ha0 n) (weight_nonneg n)) (fun n => _)).
      refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (ha0 n) (weight_le_1 n))). ring_paths.
    - refine (weighted_cauchy delta (fun n => w n) weight_nonneg
                (fun n => Rinv_le_contravar _ _ (prod_pos _) (prod_incr _)) weight_le_1 _).
      exact (cv_cauchy _ _ (Un_cv_unshift_S _ _ hdl)).
    - refine (cv_infty_le _ _ (fun n => _) (cv_infty_scal _ _ (Rinv_pos _ (exp_pos lb)) hc)).
      rewrite sum_range_mult_l. refine (sum_range_Rle _ _ n (fun i => _)).
      rewrite (Rmult_comm (/ exp lb)). exact (Rmult_le_compat_l _ _ _ (hc0 i) (weight_ge i)).
  Qed.

  Theorem derman_sacks_0 : Un_cv zeta 0.
  Proof.
    assert (e : exp lb * 0 = 0) by ring_paths.
    refine (Un_cv_squeeze (fun _ => 0) _ (fun n => exp lb * (zeta n / P n)) 0 (Un_cv_const 0)
              (transport (Un_cv _) e (CV_scal _ _ _ divided_lim_0)) hz0 (fun n => _)).
    pose proof (Rmult_le_pos _ _ (hz0 n) (Rlt_le_incl _ _ (Rinv_pos _ (prod_pos n)))) as q.
    refine (Rle_rewrite_l _ (Rmult_le_compat_r _ _ _ q (prod_one_plus_bounded b hb0 lb hb n))).
    field_paths. exact (Rlt_Req_neq' _ (prod_pos n)).
  Qed.
End Divide.

(** * 2. From some index on *)

(** The sums of [c] started at [N] diverge once those of [c] do. *)
Lemma cv_infty_tail (c : nat -> R) (N : nat)
  : cv_infty (sum_range c) -> cv_infty (sum_range (fun k => c (k + N)%nat)).
Proof.
  intros hc M. refine (Trunc_functor (-1) _ (hc (M + sum_range c N))). intros [K hK]. exists K.
  intros n hn. pose proof (hK (n + N)%nat (leq_trans hn (leq_add_r n N))) as h.
  rewrite sum_range_split_tail in h. linarith.
Qed.

(** The lemma of Derman and Sacks. *)
Theorem derman_sacks (a b c delta zeta : nat -> R) (ha0 : forall n, 0 ≤ a n)
  (hb0 : forall n, 0 ≤ b n) (hc0 : forall n, 0 ≤ c n) (hz0 : forall n, 0 ≤ zeta n)
  (ha : Un_cv a 0) (lb : R) (hb : infinite_sum b lb) (ld : R) (hdl : infinite_sum delta ld)
  (hc : cv_infty (sum_range c)) (N0 : nat)
  (hrec : forall n, (N0 <= n)%nat -> zeta (S n) ≤ Rmax (a n) ((1 + b n) * zeta n + delta n - c n))
  : Un_cv zeta 0.
Proof.
  refine (Un_cv_unshift _ _ N0 (derman_sacks_0 (fun n => a (n + N0)%nat) (fun n => b (n + N0)%nat)
            (fun n => c (n + N0)%nat) (fun n => delta (n + N0)%nat) (fun n => zeta (n + N0)%nat)
            (fun n => ha0 _) (fun n => hb0 _) (fun n => hc0 _) (fun n => hz0 _) (Un_cv_shift _ _ N0 ha)
            _ (infinite_sum_tail b lb hb N0) _ (infinite_sum_tail delta ld hdl N0)
            (cv_infty_tail c N0 hc) (fun n => hrec _ (leq_add_l N0 n)))).
Qed.

(** * 3. Examples *)

Example prod_two_twos : prod_range (fun k => 1 + (fun _ => 1) k) 2 = 4.
Proof. cbn. ring_paths. Qed.
