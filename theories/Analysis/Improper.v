(** Improper integrals over [[a, ∞)]: [is_improper_from f a l] holds
    when [f] is integrable on every [[a, b]] and the integrals tend to
    [l] as [b] grows. The limit is unique; it respects sums and scalar
    multiples, and order: a function below another on [[a, ∞)] has the
    smaller improper integral.

    Original. Rocq Stdlib has no improper integral; the definition is
    the textbook one over the Darboux integral of Analysis/Integral,
    with the truncated existential for the bound past which the
    integrals are close.

    Contents:
    1. The improper integral over [[a, ∞)]
    2. Uniqueness
    3. Sums and scalars
    4. Order

    Layer: Analysis.
    Dependencies: Reals Axioms, Ring, Order, Inequalities, Abs, Dist,
    MinMax; Analysis Sequences, LimitAlgebra, UniformContinuity,
    Integral, IntegralLinear; Hierarchy Operations and Notations; HoTT
    Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist MinMax.
From Quince.Analysis Require Import Sequences LimitAlgebra UniformContinuity Integral IntegralLinear.
Local Open Scope hierarchy_scope.

(** * 1. The improper integral over [[a, ∞)] *)

(** Past [B], every integral of [f] from [a] is within [eps] of [l]. *)
Definition tail_close (f : R -> R) (a l eps B : R) : Type
  := forall b (pr : Riemann_integrable f a b), B ≤ b -> Rdist (RiemannInt f a b pr) l < eps.

Definition is_improper_from (f : R -> R) (a l : R) : Type
  := prod (forall b, a ≤ b -> Riemann_integrable f a b)
          (forall eps, 0 < eps -> merely {B : R & tail_close f a l eps B}).

(** A point past [a] and two bounds. *)
Definition past (a B1 B2 : R) : R := Rmax a (Rmax B1 B2).

Lemma past_a (a B1 B2 : R) : a ≤ past a B1 B2.
Proof. exact (Rmax_l _ _). Qed.

Lemma past_1 (a B1 B2 : R) : B1 ≤ past a B1 B2.
Proof. exact (Rle_trans _ _ _ (Rmax_l B1 B2) (Rmax_r _ _)). Qed.

Lemma past_2 (a B1 B2 : R) : B2 ≤ past a B1 B2.
Proof. exact (Rle_trans _ _ _ (Rmax_r B1 B2) (Rmax_r _ _)). Qed.

(** * 2. Uniqueness *)

Lemma improper_from_unique (f : R -> R) (a l m : R)
  : is_improper_from f a l -> is_improper_from f a m -> l = m.
Proof.
  intros [pf hl] [_ hm]. apply cond_eq. intros eps he.
  refine (Trunc_rec _ (hl _ (Rhalf_pos eps he))). intros [B1 h1].
  refine (Trunc_rec _ (hm _ (Rhalf_pos eps he))). intros [B2 h2].
  set (b := past a B1 B2). pose proof (pf b (past_a a B1 B2)) as pr.
  refine (dist_halves l m (RiemannInt f a b pr) eps _ _).
  - exact (Rlt_rewrite_l (Rdist_sym _ _) (h1 b pr (past_1 a B1 B2))).
  - exact (Rlt_rewrite_l (Rdist_sym _ _) (h2 b pr (past_2 a B1 B2))).
Qed.

(** * 3. Sums and scalars *)

Lemma improper_from_plus (f g : R -> R) (a l m : R)
  : is_improper_from f a l -> is_improper_from g a m
    -> is_improper_from (fun y => f y + g y) a (l + m).
Proof.
  intros [pf hl] [pg hm].
  refine (fun b hb => Riemann_integrable_plus f g a b (pf b hb) (pg b hb), _).
  intros eps he.
  refine (Trunc_rec _ (hl _ (Rhalf_pos eps he))). intros [B1 h1].
  refine (Trunc_functor (-1) _ (hm _ (Rhalf_pos eps he))). intros [B2 h2].
  exists (Rmax B1 B2). intros b pr hb.
  pose proof (integrable_le _ a b pr) as ab.
  rewrite (RiemannInt_plus f g a b (pf b ab) (pg b ab) pr).
  refine (Rle_lt_trans _ _ _ (Rdist_plus _ _ _ _) _).
  refine (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_lt_compat _ _ _ _ _ _)).
  - exact (h1 b _ (Rle_trans _ _ _ (Rmax_l _ _) hb)).
  - exact (h2 b _ (Rle_trans _ _ _ (Rmax_r _ _) hb)).
Qed.

Lemma improper_from_scal (k : R) (f : R -> R) (a l : R)
  : is_improper_from f a l -> is_improper_from (fun y => k * f y) a (k * l).
Proof.
  intros [pf hl].
  refine (fun b hb => Riemann_integrable_scal k f a b (pf b hb), _).
  intros eps he. pose proof (Rabs_plus_1_pos k) as hk.
  refine (Trunc_functor (-1) _ (hl _ (Rdiv_pos _ _ he hk))). intros [B h].
  exists B. intros b pr hb.
  pose proof (integrable_le _ a b pr) as ab.
  rewrite (RiemannInt_scal k f a b (pf b ab) pr), Rdist_mult_l.
  exact (Rmult_bound_lt _ _ _ _ hk (Rlt_le_incl _ _ (Rlt_plus_pos _ _ Rlt_0_1)) (Rdist_pos _ _)
           (h b _ hb)).
Qed.

(** * 4. Order *)

Lemma improper_from_le (f g : R -> R) (a l m : R)
  (hfg : forall y, a ≤ y -> f y ≤ g y)
  : is_improper_from f a l -> is_improper_from g a m -> l ≤ m.
Proof.
  intros [pf hl] [pg hm].
  destruct (Rle_lt_dec l m) as [p | p]; [exact p |].
  pose proof (Rhalf_pos _ (Rlt_minus_pos _ _ p)) as he.
  refine (Empty_rec (Trunc_rec _ (hl _ he))). intros [B1 h1].
  refine (Trunc_rec _ (hm _ he)). intros [B2 h2].
  set (b := past a B1 B2). pose proof (past_a a B1 B2) as ab.
  pose proof (fst (Rdist_lt_bounds _ _ _ (h1 b (pf b ab) (past_1 a B1 B2)))) as h1'.
  pose proof (snd (Rdist_lt_bounds _ _ _ (h2 b (pg b ab) (past_2 a B1 B2)))) as h2'.
  pose proof (RiemannInt_le f g a b (pf b ab) (pg b ab) (fun y h _ => hfg y h)) as hle.
  refine (Rlt_irrefl _ (Rlt_le_trans _ _ _ (Rlt_trans _ _ _ h2' _) hle)).
  refine (Rlt_rewrite_l (x := l - (l - m) / 2) _ h1'). pose proof Rlt_0_2. field_lra.
Qed.

Example is_improper_from_unfold (f : R -> R) (a l : R)
  : is_improper_from f a l
    = prod (forall b, a ≤ b -> Riemann_integrable f a b)
           (forall eps, 0 < eps -> merely {B : R & tail_close f a l eps B})
  := idpath.
