(** Joint continuity of a series in two variables. A finite sum of functions jointly
    continuous at [(t₀, x₀)] is jointly continuous there. If the terms [g n] are, and on
    a box around [(t₀, x₀)] they are bounded by [M n] with [Σ M n] convergent, then the
    sum [G] of the series is jointly continuous at [(t₀, x₀)]: the M-test of
    [UniformConvergence.weierstrass_m] in two variables, by the same tail bound. The
    one-variable uniform convergence [cvu] cannot say this, which is why the heat
    equation's solution needs it.

    Original. The M-test, for functions on any set, is J. Lebl, Basic Analysis II
    (version 6.3, 2026), Theorem 11.2.4, p. 146; here it is joined to the continuity of
    the partial sums on a box in [R × R].

    Contents:
    1. Finite sums
    2. Dominated series

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import Spaces.Nat.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Dist.
From Quince.Reals Require Import Sum.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import ParamContinuity.
From Quince.Analysis Require Import JointContinuity.
From Quince.Analysis Require Import UniformConvergence.
Local Open Scope hierarchy_scope.

(** * 1. Finite sums *)

Lemma cont2_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : nat -> R -> R -> R) (t0 x0 : R) (hc : forall n, cont2_at (g n) t0 x0) (N : nat)
  : cont2_at (fun t x => sum_f_R0 (fun k => g k t x) N) t0 x0.
Proof.
  induction N as [| N IH].
  - exact (cont2_plus _ _ t0 x0 (cont2_const 0 t0 x0) (hc O)).
  - exact (cont2_plus _ _ t0 x0 IH (hc (S N))).
Qed.

(** * 2. Dominated series *)

(** The sum of a series of jointly continuous terms, dominated on the box of radius [r]
    around [(t₀, x₀)] by a convergent series, is jointly continuous at [(t₀, x₀)]. *)
Theorem cont2_at_uniform_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : nat -> R -> R -> R) (G : R -> R -> R) (M : nat -> R) (Ms t0 x0 r : R) (hr : 0 < r)
    (hc : forall n, cont2_at (g n) t0 x0) (hM : infinite_sum M Ms)
    (hb : forall n t x, Rdist t t0 < r -> Rdist x x0 < r -> Rabs (g n t x) ≤ M n)
    (hG : forall t x, Rdist t t0 < r -> Rdist x x0 < r
          -> infinite_sum (fun n => g n t x) (G t x))
  : cont2_at G t0 x0.
Proof.
  intros eps he.
  pose proof (Rhalf_pos _ he) as he2. pose proof (Rhalf_pos _ he2) as he4.
  refine (Trunc_rec _ (hM _ he4)). intros [N hN].
  pose proof (Rle_lt_trans _ _ _ (Rle_abs _)
                (Rlt_rewrite_l (Rdist_sym _ _) (hN N (leq_refl N)))) as tailN.
  (* the partial sum [N] is within [eps / 4] of the sum on the whole box *)
  assert (tl : forall t x, Rdist t t0 < r -> Rdist x x0 < r
               -> Rdist (sum_f_R0 (fun k => g k t x) N) (G t x) < eps / 2 / 2).
  { intros t x h1 h2.
    exact (Rle_lt_trans _ _ _ (tail_bound (fun k => g k t) M Ms x _ hM
                                 (fun k => hb k t x h1 h2) (hG t x h1 h2) N) tailN). }
  pose proof (tl t0 x0 (Rlt_rewrite_l (Rdist_eq t0)^ hr) (Rlt_rewrite_l (Rdist_eq x0)^ hr))
    as tl0.
  refine (near2_mono _ _ _ _ _ (near2_and _ _ _ _ (cont2_sum g t0 x0 hc N _ he2)
            (tr (r; (hr, fun t x h1 h2 => tl t x h1 h2))))).
  intros t x [H1 H2].
  refine (Rle_lt_trans _ _ _ (Rdist_tri _ _ (sum_f_R0 (fun k => g k t x) N)) _).
  refine (Rlt_rewrite_r (Rquarter_sum eps) (Rplus_lt_compat _ _ _ _ _ _)).
  - rewrite Rdist_sym. exact H2.
  - refine (Rle_lt_trans _ _ _ (Rdist_tri _ _ (sum_f_R0 (fun k => g k t0 x0) N)) _).
    exact (Rplus_lt_compat _ _ _ _ H1 tl0).
Qed.
