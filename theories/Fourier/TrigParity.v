(** Parity of the trigonometric system. Every index [n] is [N + N] or [N + N + 1];
    [trig (N + N)], a multiple of [cos (N x)], is even, and
    [trig (N + N + 1) = sin ((N + 1) x)/√π] is odd. Also: a real number equal to its
    negative is [0].

    Written here, over [Fourier/KernelProduct], for the Dirichlet problem of the heat
    equation on [[0, π]] by sine series: J. K. Hunter, Notes on Partial Differential
    Equations, the problem (6.2), p. 177, with [Ω = (0, π)] and [f = 0].

    Contents:
    1. Parity of the indices, and [−y = y] gives [y = 0]
    2. Parity of the trigonometric functions

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import TrigIdentities.
From Quince.Fourier Require Import TrigFunctions.
From Quince.Fourier Require Import KernelProduct.

Local Open Scope hierarchy_scope.

(** * 1. Parity of the indices *)

(** Every [n] is [N + N] or [N + N + 1]. *)
Lemma nat_double_or_succ (n : nat)
  : {N : nat & n = (N + N)%nat} + {N : nat & n = (N + N).+1%nat}.
Proof.
  induction n as [| n IH].
  - exact (inl (0%nat; idpath)).
  - destruct IH as [[N p] | [N p]].
    + exact (inr (N; ap S p)).
    + refine (inl (N.+1%nat; _)). rewrite p. exact (ap S (nat_add_succ_r N N)^).
Qed.

(** A real number equal to its negative is [0]. *)
Lemma opp_eq_self_zero `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) (hy : - y = y)
  : y = 0.
Proof.
  assert (s1 : y + y = - y + y) by (rewrite hy; reflexivity).
  assert (s2 : - y + y = 0) by cring_paths.
  pose proof (transport (fun z => y + y ≤ z) (s1 @ s2) (Rle_refl _)).
  pose proof (transport (fun z => z ≤ y + y) (s1 @ s2) (Rle_refl _)).
  apply Rle_antisym; linarith.
Qed.

(** * 2. Parity of the trigonometric functions *)

Lemma trig_even_reflect `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat) (x : R)
  : trig (N + N)%nat (- x) = trig (N + N)%nat x.
Proof.
  rewrite !trig_even. assert (e : INR N * - x = - (INR N * x)) by cring_paths.
  rewrite e, (snd (sin_cos_neg _)). reflexivity.
Qed.

Lemma trig_odd_reflect `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat) (x : R)
  : trig (N + N).+1%nat (- x) = - trig (N + N).+1%nat x.
Proof.
  rewrite !trig_odd. assert (e : INR N.+1 * - x = - (INR N.+1 * x)) by cring_paths.
  rewrite e, (fst (sin_cos_neg _)). cring_paths.
Qed.
