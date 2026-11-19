(** Power series with complex coefficients, [Σ a k zᵏ], measured
    against the real power series of the moduli [Cmod (a k)]. Where
    [Cmod (a k) rᵏ] is bounded and [Cmod z < r], the series converges
    absolutely (Abel's lemma); where it converges, [Cmod (a k) (Cmod z)ᵏ]
    is bounded. So the radius of convergence of the real series
    [Σ Cmod (a k) xᵏ] is that of the complex one: the series diverges
    for [Cmod z] beyond it, and, under excluded middle as for the
    reals, converges absolutely within it.

    Original, over Radius. M. Beck, G. Marchesi, D. Pixton and
    L. Sabalka, A First Course in Complex Analysis, edition 1.6 (2025),
    Definition 7.4.1 (p. 111) at the centre [0], and Theorem 7.4.3
    (p. 111) for a radius given as a real least upper bound: its (c),
    and its (a) under excluded middle. Its (b), uniform convergence on
    [Cmod z ≤ r < R], and its case [R = ∞] are not stated here. The
    radius is the least upper bound of the [r ≥ 0] at which
    [Cmod (a k) rᵏ] is bounded, where Beck et al.'s is that of the
    [x ≥ 0] at which [Σ a k xᵏ] converges. [C_ps_cv_bounded] then
    [C_abel_abs] are the two steps of their Proposition 7.4.5
    (pp. 111-112) at the centre [0].

    Contents:
    1. Terms
    2. Abel's lemma and bounded terms
    3. The radius of convergence

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Power.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Series Radius Complex ComplexModulus ComplexSeries.
Local Open Scope hierarchy_scope.

(** * 1. Terms *)

Definition C_ps_term (a : nat -> C) (z : C) (k : nat) : C := a k * npow z k.

(** The modulus of a term is the term of the real series of moduli. *)
Lemma Cmod_ps_term `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (z : C) (k : nat)
  : Cmod (C_ps_term a z k) = Rabs (Cmod (a k) * pow (Cmod z) k).
Proof.
  unfold C_ps_term. rewrite Cmod_mult, Cmod_npow. symmetry. apply Rabs_pos_eq.
  exact (Rmult_le_pos _ _ (Cmod_nonneg _) (pow_le _ _ (Cmod_nonneg z))).
Qed.

Example C_ps_term_0 (a : nat -> C) (z : C) : C_ps_term a z 0 = a 0%nat * 1.
Proof. reflexivity. Qed.

(** * 2. Abel's lemma and bounded terms *)

Theorem C_abel_abs `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (r : R) (z : C)
  (hb : ps_bounded (fun k => Cmod (a k)) r) (hz : Cmod z < r)
  : {s : R & infinite_sum (fun k => Cmod (C_ps_term a z k)) s}.
Proof.
  rewrite <- (Rabs_pos_eq _ (Cmod_nonneg z)) in hz.
  destruct (abel_lemma _ r _ hb hz) as [s hs].
  exists s. exact (infinite_sum_ext _ _ _ (fun k => (Cmod_ps_term a z k)^) hs).
Qed.

Corollary C_abel `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (r : R) (z : C)
  (hb : ps_bounded (fun k => Cmod (a k)) r) (hz : Cmod z < r)
  : {l : C & C_infinite_sum (C_ps_term a z) l}.
Proof. exact (C_sum_cv_abs _ _ (C_abel_abs a r z hb hz).2). Qed.

Lemma C_ps_cv_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (z l : C) (h : C_infinite_sum (C_ps_term a z) l)
  : ps_bounded (fun k => Cmod (a k)) (Cmod z).
Proof.
  refine (Trunc_functor (-1) _ (C_infinite_sum_bounded _ _ h)). intros [M hM].
  exists M. intro n. refine (Rle_trans _ _ _ _ (hM n)). right.
  unfold C_ps_term. rewrite (Rabs_pos_eq _ (Cmod_nonneg (a n))), Cmod_mult, Cmod_npow.
  reflexivity.
Qed.

(** * 3. The radius of convergence *)

Theorem C_radius_outside `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (rho : R) (h : is_radius (fun k => Cmod (a k)) rho)
  (z : C) (hz : rho < Cmod z) (l : C) : C_infinite_sum (C_ps_term a z) l -> Empty.
Proof.
  intro hs. exact (Rlt_not_le _ _ hz (fst h _ (Cmod_nonneg z, C_ps_cv_bounded a z l hs))).
Qed.

Theorem C_radius_inside `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (rho : R)
  (h : is_radius (fun k => Cmod (a k)) rho) (z : C) (hz : Cmod z < rho)
  : {s : R & infinite_sum (fun k => Cmod (C_ps_term a z k)) s}.
Proof.
  rewrite <- (Rabs_pos_eq _ (Cmod_nonneg z)) in hz.
  destruct (radius_inside _ rho h _ hz) as [s hs].
  exists s. exact (infinite_sum_ext _ _ _ (fun k => (Cmod_ps_term a z k)^) hs).
Qed.
