(** The Bohr–Mollerup theorem: [Γ] is the only positive function [f]
    on [(0, ∞)] with [f 1 = 1], [f (x + 1) = x f x] and [f] log-convex,
    [f (λ x + (1 - λ) y) ≤ f x ^ λ f y ^ (1 - λ)] for [0 ≤ λ ≤ 1]. [Γ]
    has the three properties ([gamma_nat_succ], [gamma_succ],
    [gamma_log_convex]); taking logarithms, [ln f] and [ln Γ] are
    convex, vanish at [1] and satisfy [H (x + 1) = ln x + H x], so
    LogConvexUnique.v makes them equal. [Γ] is defined on proofs of
    [0 < s]; [gamma_ext] extends it by [1] to all of [R] so that it is
    a function to which the uniqueness applies.

    Original. The theorem of H. Bohr and J. Mollerup (1922), its
    statement written from memory with no text in reach (backlog
    2026-10-21).

    Contents:
    1. The logarithm of a log-convex function
    2. [Γ] on all of [R]
    3. The theorem

    Layer: Analysis.
    Dependencies: Reals Axioms, Ring, Order, Inequalities; Analysis
    Exp, Ln, Rpower, TaylorPoly, GammaReal, GammaRecurrence, GammaConvex,
    LogConvexUnique; Numbers Linarith; Hierarchy Operations, Notations,
    Orders, OrderedRing, Field; HoTT Basics, Types, Truncations,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing Field.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Analysis Require Import Exp Ln Rpower TaylorPoly GammaReal GammaRecurrence GammaConvex
  LogConvexUnique.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The logarithm of a log-convex function *)

(** A convex combination of positive numbers is positive. *)
Lemma convex_comb_pos (x y lam : R) (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
  : 0 < lam * x + (1 - lam) * y.
Proof.
  destruct (Rle_lt_dec x y) as [l | g].
  - pose proof (Rmult_le_pos (1 - lam) (y - x) ltac:(linarith) ltac:(linarith)).
    assert (e : lam * x + (1 - lam) * y = x + (1 - lam) * (y - x)) by ring_paths.
    rewrite e. linarith.
  - pose proof (Rmult_le_pos lam (x - y) h0 ltac:(linarith)).
    assert (e : lam * x + (1 - lam) * y = y + lam * (x - y)) by ring_paths.
    rewrite e. linarith.
Qed.

Lemma ln_Rpower (a b : R) : ln (Rpower a b) = b * ln a.
Proof. exact (ln_exp _). Qed.

Lemma ln_log_convex (f : R -> R) (fpos : forall x, 0 < x -> 0 < f x)
  (fconv : forall x y lam : R, 0 < x -> 0 < y -> 0 ≤ lam -> lam ≤ 1 ->
     f (lam * x + (1 - lam) * y) ≤ Rpower (f x) lam * Rpower (f y) (1 - lam))
  (x y lam : R) (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
  : ln (f (lam * x + (1 - lam) * y)) ≤ lam * ln (f x) + (1 - lam) * ln (f y).
Proof.
  pose proof (ln_le _ _ (fpos _ (convex_comb_pos x y lam hx hy h0 h1)) (fconv x y lam hx hy h0 h1))
    as l.
  rewrite (ln_mult _ _ (Rpower_pos _ _) (Rpower_pos _ _)), !ln_Rpower in l. exact l.
Qed.

Lemma ln_recurrence (f : R -> R) (fpos : forall x, 0 < x -> 0 < f x)
  (frec : forall x, 0 < x -> f (x + 1) = x * f x) (x : R) (hx : 0 < x)
  : ln (f (x + 1)) = ln x + ln (f x).
Proof. rewrite (frec x hx). exact (ln_mult _ _ hx (fpos x hx)). Qed.

Section BohrMollerup.

  Context `{ExcludedMiddle}.

  (** * 2. [Γ] on all of [R] *)

  Definition gamma_ext (s : R) : R
    := match Rle_lt_dec s 0 with inl _ => 1 | inr h => gamma s h end.

  Lemma gamma_ext_eq (s : R) (hs : 0 < s) : gamma_ext s = gamma s hs.
  Proof.
    unfold gamma_ext. destruct (Rle_lt_dec s 0) as [l | h].
    - exact (Empty_rec (Rlt_not_le _ _ hs l)).
    - exact (ap (gamma s) (path_ishprop h hs)).
  Qed.

  Lemma gamma_ext_pos (s : R) (hs : 0 < s) : 0 < gamma_ext s.
  Proof. rewrite (gamma_ext_eq s hs). exact (gamma_pos s hs). Qed.

  Lemma gamma_ext_one : gamma_ext 1 = 1.
  Proof.
    assert (h : 0 < INR 0 + 1) by (cbn; linarith).
    assert (e : (1 : R) = INR 0 + 1) by (cbn; ring_paths).
    exact (ap gamma_ext e @ gamma_ext_eq _ h @ gamma_nat_succ 0 h @ Rfact_O).
  Qed.

  Lemma gamma_ext_succ (x : R) (hx : 0 < x) : gamma_ext (x + 1) = x * gamma_ext x.
  Proof.
    assert (h1 : 0 < x + 1) by linarith.
    rewrite (gamma_ext_eq _ h1), (gamma_ext_eq _ hx). exact (gamma_succ x hx h1).
  Qed.

  Example gamma_ext_two : gamma_ext (1 + 1) = 1.
  Proof.
    rewrite (gamma_ext_succ 1 Rlt_0_1), gamma_ext_one. ring_paths.
  Qed.

  Lemma gamma_ext_log_convex (x y lam : R) (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1)
    : gamma_ext (lam * x + (1 - lam) * y)
      ≤ Rpower (gamma_ext x) lam * Rpower (gamma_ext y) (1 - lam).
  Proof.
    pose proof (convex_comb_pos x y lam hx hy h0 h1) as hz.
    rewrite (gamma_ext_eq _ hz), (gamma_ext_eq _ hx), (gamma_ext_eq _ hy).
    exact (gamma_log_convex x y lam hx hy h0 h1 hz).
  Qed.

  (** * 3. The theorem *)

  Theorem bohr_mollerup (f : R -> R) (fpos : forall x, 0 < x -> 0 < f x)
    (fconv : forall x y lam : R, 0 < x -> 0 < y -> 0 ≤ lam -> lam ≤ 1 ->
       f (lam * x + (1 - lam) * y) ≤ Rpower (f x) lam * Rpower (f y) (1 - lam))
    (frec : forall x, 0 < x -> f (x + 1) = x * f x) (f1 : f 1 = 1)
    (x : R) (hx : 0 < x)
    : f x = gamma x hx.
  Proof.
    refine (ln_inv _ _ (fpos x hx) (gamma_pos x hx) _).
    refine (_ @ ap ln (gamma_ext_eq x hx)).
    refine (log_convex_unique (fun y => ln (f y)) (fun y => ln (gamma_ext y))
              (ln_log_convex f fpos fconv) (ln_recurrence f fpos frec)
              (ln_log_convex gamma_ext gamma_ext_pos gamma_ext_log_convex)
              (ln_recurrence gamma_ext gamma_ext_pos gamma_ext_succ) _ x hx).
    exact (ap ln (f1 @ gamma_ext_one^)).
  Qed.

End BohrMollerup.
