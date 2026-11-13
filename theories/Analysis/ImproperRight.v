(** Improper integrals at a finite right end: [is_improper_right f a b l]
    holds when [f] is integrable on every [[a, c]] with [c < b] and the
    integrals tend to [l] as [c] increases to [b]. It is the right-end
    counterpart of ImproperLeft's [is_improper_left], for integrands
    unbounded near [b]. The limit is unique when [a < b] and keeps the
    order of the integrands ([improper_right_le]); it respects sums and
    scalar multiples.

    Original, mirroring ImproperLeft.

    Contents:
    1. The improper integral over [[a, b)]
    2. Uniqueness and order
    3. Sums and scalars

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist MinMax.
From Quince.Analysis Require Import Sequences LimitAlgebra Integral IntegralLinear.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The improper integral over [[a, b)] *)

(** Within [d] of [b], every integral of [f] from [a] is within [eps] of [l]. *)
Definition foot_close (f : R -> R) (a b l eps d : R) : Type
  := forall c (pr : Riemann_integrable f a c), b - d < c -> c < b
     -> Rdist (RiemannInt f a c pr) l < eps.

Definition is_improper_right (f : R -> R) (a b l : R) : Type
  := prod (forall c, a ≤ c -> c < b -> Riemann_integrable f a c)
          (forall eps, 0 < eps -> merely {d : R & prod (0 < d) (foot_close f a b l eps d)}).

Example is_improper_right_unfold (f : R -> R) (a b l : R)
  : is_improper_right f a b l
    = prod (forall c, a ≤ c -> c < b -> Riemann_integrable f a c)
           (forall eps, 0 < eps -> merely {d : R & prod (0 < d) (foot_close f a b l eps d)})
  := idpath.

(** A point of [[a, b)] within [d] of [b]. *)
Definition foot (a b d : R) : R := b - Rmin d (b - a) / 2.

Example foot_unfold (a b d : R) : foot a b d = b - Rmin d (b - a) / 2 := idpath.

Lemma foot_bounds (a b d : R) (ab : a < b) (hd : 0 < d)
  : (b - d < foot a b d) * (foot a b d < b) * (a ≤ foot a b d).
Proof.
  pose proof (Rmin_pos d (b - a) hd ltac:(linarith)) as h0.
  pose proof (Rmin_l d (b - a)). pose proof (Rmin_r d (b - a)).
  unfold foot. refine ((_, _), _); linarith.
Qed.

(** * 2. Uniqueness and order *)

Lemma improper_right_unique (f : R -> R) (a b l m : R) (ab : a < b)
  : is_improper_right f a b l -> is_improper_right f a b m -> l = m.
Proof.
  intros [pf hl] [_ hm]. apply cond_eq. intros eps he.
  refine (Trunc_rec _ (hl _ (Rhalf_pos eps he))). intros [d1 [p1 h1]].
  refine (Trunc_rec _ (hm _ (Rhalf_pos eps he))). intros [d2 [p2 h2]].
  destruct (foot_bounds a b (Rmin d1 d2) ab (Rmin_pos _ _ p1 p2)) as [[dc cb] ac].
  pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2).
  set (c := foot a b (Rmin d1 d2)) in *. pose proof (pf c ac cb) as pr.
  refine (Rdist_halves l (RiemannInt f a c pr) m eps _ _).
  - refine (Rlt_rewrite_l (Rdist_sym _ _) (h1 c pr _ cb)). linarith.
  - refine (h2 c pr _ cb). linarith.
Qed.

(** Integrals over [[a, b)] keep the order of their integrands. *)
Lemma improper_right_le (f g : R -> R) (a b l m : R) (ab : a < b)
  (hfg : forall y, a ≤ y -> y < b -> f y ≤ g y)
  : is_improper_right f a b l -> is_improper_right g a b m -> l ≤ m.
Proof.
  intros [pf hl] [pg hm]. apply Rle_of_lt_plus. intros eps he.
  refine (Trunc_rec _ (hl _ (Rhalf_pos eps he))). intros [d1 [p1 h1]].
  refine (Trunc_rec _ (hm _ (Rhalf_pos eps he))). intros [d2 [p2 h2]].
  destruct (foot_bounds a b (Rmin d1 d2) ab (Rmin_pos _ _ p1 p2)) as [[dc cb] ac].
  pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2).
  set (c := foot a b (Rmin d1 d2)) in *.
  assert (c1 : b - d1 < c) by linarith. assert (c2 : b - d2 < c) by linarith.
  pose proof (Rdist_lt_bounds _ _ _ (h1 c (pf c ac cb) c1 cb)) as [u1 u2].
  pose proof (Rdist_lt_bounds _ _ _ (h2 c (pg c ac cb) c2 cb)) as [v1 v2].
  pose proof (RiemannInt_le f g a c (pf c ac cb) (pg c ac cb)
                (fun y h h' => hfg y h (Rle_lt_trans _ _ _ h' cb))) as fg.
  linarith.
Qed.

(** * 3. Sums and scalars *)

Lemma improper_right_plus (f g : R -> R) (a b l m : R)
  : is_improper_right f a b l -> is_improper_right g a b m
    -> is_improper_right (fun y => f y + g y) a b (l + m).
Proof.
  intros [pf hl] [pg hm].
  refine (fun c ac cb => Riemann_integrable_plus f g a c (pf c ac cb) (pg c ac cb), _).
  intros eps he.
  refine (Trunc_rec _ (hl _ (Rhalf_pos eps he))). intros [d1 [p1 h1]].
  refine (Trunc_functor (-1) _ (hm _ (Rhalf_pos eps he))). intros [d2 [p2 h2]].
  refine (Rmin d1 d2; (Rmin_pos _ _ p1 p2, fun c pr dc cb => _)).
  pose proof (integrable_le _ a c pr) as ac.
  pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2).
  rewrite (RiemannInt_plus f g a c (pf c ac cb) (pg c ac cb) pr).
  refine (Rle_lt_trans _ _ _ (Rdist_plus _ _ _ _) _).
  refine (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_lt_compat _ _ _ _ _ _)).
  - refine (h1 c _ _ cb). linarith.
  - refine (h2 c _ _ cb). linarith.
Qed.

Lemma improper_right_scal (k : R) (f : R -> R) (a b l : R)
  : is_improper_right f a b l -> is_improper_right (fun y => k * f y) a b (k * l).
Proof.
  intros [pf hl].
  refine (fun c ac cb => Riemann_integrable_scal k f a c (pf c ac cb), _).
  intros eps he. pose proof (Rabs_plus_1_pos k) as hk.
  refine (Trunc_functor (-1) _ (hl _ (Rdiv_pos _ _ he hk))). intros [d [p h]].
  refine (d; (p, fun c pr dc cb => _)).
  pose proof (integrable_le _ a c pr) as ac.
  rewrite (RiemannInt_scal k f a c (pf c ac cb) pr), Rdist_mult_l.
  exact (Rmult_bound_lt _ _ _ _ hk (Rlt_le_incl _ _ (Rlt_plus_pos _ _ Rlt_0_1)) (Rdist_pos _ _)
           (h c _ dc cb)).
Qed.
