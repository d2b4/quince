(** The Bolzano–Weierstrass theorem: a bounded real sequence has a
    convergent subsequence. A subsequence of a convergent sequence
    converges to the same limit. By [MonotoneSubsequence] a bounded
    sequence has a monotone subsequence, which converges by
    [MonotoneConvergence] (a decreasing one through its negation). In
    [R]ⁿ, as section 11's [fvec n] over [R], a bounded sequence has a
    subsequence converging in every coordinate: extract a subsequence
    for the first [n] coordinates, then one of it for the last.

    Original, following Lebl, "Basic Analysis I", version 6.3,
    Theorem 2.3.8 (page 78) for the statement; the proof is through
    monotone subsequences, Lebl's Exercise 2.3.10, rather than Lebl's
    bisection. Under [ExcludedMiddle]: over Bishop's constructive
    mathematics the theorem is equivalent to the limited principle of
    omniscience.

    Contents:
    1. Subsequences of convergent sequences
    2. Bolzano–Weierstrass on the line
    3. In [R]ⁿ, coordinatewise

    Layer: Analysis.
    Dependencies: Reals Axioms, Order, Inequalities, Abs, Completeness;
    Algebra FreeModule; Analysis Sequences, LimitAlgebra,
    MonotoneConvergence, MonotoneSubsequence; Hierarchy Operations,
    Notations; HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core,
    Spaces.Finite.Fin, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Spaces.Finite.Fin
  ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Order Inequalities Abs Completeness.
From Quince.Algebra Require Import FreeModule.
From Quince.Analysis Require Import Sequences LimitAlgebra MonotoneConvergence
  MonotoneSubsequence.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.

(** * 1. Subsequences of convergent sequences *)

Lemma Un_cv_subsequence (u : nat -> R) (l : R) (φ : nat -> nat) (hφ : increasing_index φ)
  : Un_cv u l -> Un_cv (fun k => u (φ k)) l.
Proof.
  intros h eps heps. refine (Trunc_functor (-1) _ (h eps heps)). intros [N hN].
  exists N. intros k hk. exact (hN (φ k) (leq_trans hk (increasing_index_ge φ hφ k))).
Qed.

(** A sequence bounded in absolute value has its terms bounded above. *)
Lemma bound_EUn_abs (v : nat -> R) (M : R) (hb : forall n, Rabs (v n) ≤ M) : bound (EUn v).
Proof.
  apply tr. exists M. intros x hx. strip_truncations. destruct hx as [n e].
  destruct e^. exact (Rle_trans _ _ _ (Rle_abs _) (hb n)).
Qed.

(** * 2. Bolzano–Weierstrass on the line *)

Section Line.

  Context `{Funext} `{ExcludedMiddle}.

  Theorem bolzano_weierstrass (u : nat -> R) (M : R) (hb : forall n, Rabs (u n) ≤ M)
    : {φ : nat -> nat & increasing_index φ * {l : R & Un_cv (fun k => u (φ k)) l}}.
  Proof.
    destruct (monotone_subsequence u) as [φ [hφ [g | d]]]; exists φ; split; try exact hφ.
    - exact (growing_cv _ g (bound_EUn_abs _ M (fun k => hb (φ k)))).
    - destruct (growing_cv (fun k => - u (φ k)) (fun k => Ropp_le_contravar _ _ (d k))
                  (bound_EUn_abs _ M (fun k => transport (fun x => x ≤ M) (Rabs_Ropp _)^ (hb (φ k))))) as [l hl].
      exists (- l). refine (Un_cv_ext _ _ _ _ _). 2: exact (CV_opp _ _ hl).
      intro k. exact (Ropp_involutive _).
  Qed.

End Line.

(** * 3. In [R]ⁿ, coordinatewise *)

Theorem bolzano_weierstrass_fvec `{Funext} `{ExcludedMiddle} (n : nat)
  (w : nat -> fvec (R := R) n) (M : R) (hb : forall k i, Rabs (w k i) ≤ M)
  : {φ : nat -> nat & increasing_index φ
                      * {l : fvec (R := R) n & forall i, Un_cv (fun k => w (φ k) i) (l i)}}.
Proof.
  induction n as [| n IH].
  - exists idmap. split; [exact (fun k => leq_refl _) |]. exists (fun i => Empty_rec i). intros [].
  - destruct (IH (fun k i => w k (inl i)) (fun k i => hb k (inl i))) as [φ [hφ [l hl]]].
    destruct (bolzano_weierstrass (fun k => w (φ k) (inr tt)) M (fun k => hb _ _))
      as [ψ [hψ [a ha]]].
    exists (fun k => φ (ψ k)). split; [exact (increasing_index_compose φ ψ hφ hψ) |].
    exists (fun i => match i with inl i => l i | inr _ => a end). intros [i | []].
    + exact (Un_cv_subsequence _ _ ψ hψ (hl i)).
    + exact ha.
Qed.
