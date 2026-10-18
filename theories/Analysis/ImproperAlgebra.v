(** Improper integrals over the whole line respect pointwise equality,
    sums and scalar multiples: if [f] and [g] have improper integrals
    [l] and [m], then [f + g] has [l + m] and [k f] has [k l]; past the
    larger of the two bounds, each integral over [[A, B]] is within
    [eps / 2] of its limit.

    Original; the whole-line counterparts of Analysis/Improper's
    lemmas over [[a, ∞)].

    Contents:
    1. Pointwise equality
    2. Sums and scalars

    Layer: Analysis.
    Dependencies: Sequences, LimitAlgebra, UniformContinuity, Integral,
    IntegralLinear, ImproperLine; Reals Axioms, Ring, Order,
    Inequalities, Abs, Dist, MinMax; Hierarchy Operations, Notations;
    HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist MinMax.
From Quince.Analysis Require Import Sequences LimitAlgebra UniformContinuity Integral IntegralLinear
  ImproperLine.
Local Open Scope hierarchy_scope.

(** * 1. Pointwise equality *)

Lemma improper_ext (f g : R -> R) (l : R) (e : forall x, f x = g x)
  : is_improper f l -> is_improper g l.
Proof.
  intros [pf hl].
  refine (fun A B AB => squeeze_integrable g A B _
                          (squeezed_ext f g A B _ e (integrable_squeezed f A B (pf A B AB))),
          fun eps he => _).
  refine (Trunc_functor (-1) _ (hl eps he)). intros [K h].
  exists K. intros A B pr hA hB. pose proof (integrable_le _ A B pr) as AB.
  rewrite (RiemannInt_squeeze g A B _ pr
             (squeezed_ext f g A B _ e (integrable_squeezed f A B (pf A B AB)))).
  exact (h A B _ hA hB).
Qed.

(** * 2. Sums and scalars *)

Lemma improper_plus (f g : R -> R) (l m : R)
  : is_improper f l -> is_improper g m -> is_improper (fun y => f y + g y) (l + m).
Proof.
  intros [pf hl] [pg hm].
  refine (fun A B AB => Riemann_integrable_plus f g A B (pf A B AB) (pg A B AB), _).
  intros eps he.
  refine (Trunc_rec _ (hl _ (Rhalf_pos eps he))). intros [K1 h1].
  refine (Trunc_functor (-1) _ (hm _ (Rhalf_pos eps he))). intros [K2 h2].
  exists (Rmax K1 K2). intros A B pr hA hB.
  pose proof (integrable_le _ A B pr) as AB.
  rewrite (RiemannInt_plus f g A B (pf A B AB) (pg A B AB) pr).
  refine (Rle_lt_trans _ _ _ (Rdist_plus _ _ _ _) _).
  refine (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_lt_compat _ _ _ _ _ _)).
  - exact (h1 A B _ (Rle_trans _ _ _ hA (Ropp_le_contravar _ _ (Rmax_l _ _)))
             (Rle_trans _ _ _ (Rmax_l _ _) hB)).
  - exact (h2 A B _ (Rle_trans _ _ _ hA (Ropp_le_contravar _ _ (Rmax_r _ _)))
             (Rle_trans _ _ _ (Rmax_r _ _) hB)).
Qed.

Lemma improper_scal (k : R) (f : R -> R) (l : R)
  : is_improper f l -> is_improper (fun y => k * f y) (k * l).
Proof.
  intros [pf hl].
  refine (fun A B AB => Riemann_integrable_scal k f A B (pf A B AB), _).
  intros eps he. pose proof (Rabs_plus_1_pos k) as hk.
  refine (Trunc_functor (-1) _ (hl _ (Rdiv_pos _ _ he hk))). intros [K h].
  exists K. intros A B pr hA hB.
  pose proof (integrable_le _ A B pr) as AB.
  rewrite (RiemannInt_scal k f A B (pf A B AB) pr), Rdist_mult_l.
  exact (Rmult_bound_lt _ _ _ _ hk (Rlt_le_incl _ _ (Rlt_plus_pos _ _ Rlt_0_1)) (Rdist_pos _ _)
           (h A B _ hA hB)).
Qed.

Example improper_scal_zero (f : R -> R) (l : R) (h : is_improper f l)
  : is_improper (fun y => 0 * f y) (0 * l) := improper_scal 0 f l h.
