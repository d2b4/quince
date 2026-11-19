(** Subsequences and monotone subsequences. A subsequence of [u] is
    [u ∘ φ] for a strictly increasing [φ : nat -> nat]; such [φ]
    compose, and [k ≤ φ k]. Every real sequence has a monotone
    subsequence: call [n] a peak when [u m ≤ u n] for every [m ≥ n]. If
    there are peaks beyond every [N] (Combinatorics/InfinitelyOften's
    [infinitely]), the peaks in increasing order give a decreasing
    subsequence. Otherwise past some [N] no index is a
    peak, so each [n ≥ N] has a later [m] with [u n < u m], and these
    give an increasing subsequence. Which case holds is decided by
    excluded middle; the indices are found by search, since the order of
    [R] is decidable.

    Original, following Lebl, "Basic Analysis I", version 6.3,
    Exercise 2.3.10 (a) (page 81), whose hint defines peaks so.

    Contents:
    1. Strictly increasing indices
    2. Peaks
    3. Monotone subsequences

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Combinatorics Require Import BoundedSearch InfinitelyOften.
From Quince.Analysis Require Import MonotoneConvergence.

Local Open Scope hierarchy_scope.
Local Open Scope type_scope.

(** * 1. Strictly increasing indices *)

Definition increasing_index (φ : nat -> nat) : Type := forall k : nat, (φ k < φ (S k))%nat.

Example increasing_index_S : increasing_index S := fun k => leq_refl _.

Lemma increasing_index_lt (φ : nat -> nat) (hφ : increasing_index φ) (k k' : nat)
  : (k < k')%nat -> (φ k < φ k')%nat.
Proof.
  intro h. induction h as [| k' h IH].
  - exact (hφ k).
  - exact (lt_trans IH (hφ k')).
Qed.

Lemma increasing_index_le (φ : nat -> nat) (hφ : increasing_index φ) (k k' : nat)
  : (k <= k')%nat -> (φ k <= φ k')%nat.
Proof.
  intro h. destruct h as [| k' h].
  - exact (leq_refl _).
  - exact (leq_lt (increasing_index_lt φ hφ k (S k') (leq_succ h))).
Qed.

Lemma increasing_index_ge (φ : nat -> nat) (hφ : increasing_index φ) (k : nat) : (k <= φ k)%nat.
Proof.
  induction k as [| k IH].
  - exact (leq_zero_l _).
  - exact (leq_trans (leq_succ IH) (hφ k)).
Qed.

Lemma increasing_index_compose (φ ψ : nat -> nat) (hφ : increasing_index φ)
  (hψ : increasing_index ψ) : increasing_index (fun k => φ (ψ k)).
Proof. intro k. exact (increasing_index_lt φ hφ _ _ (hψ k)). Qed.

(** * 2. Peaks *)

(** [n] is a peak of [u] when no later term exceeds [u n]. *)
Definition is_peak (u : nat -> R) (n : nat) : Type := forall m : nat, (n <= m)%nat -> u m ≤ u n.

Example is_peak_const (c : R) (n : nat) : is_peak (fun _ => c) n := fun m _ => Rle_refl c.

Global Instance ishprop_is_peak `{ua : Univalence}
    `{Funext} (u : nat -> R) (n : nat) : IsHProp (is_peak u n).
Proof. unfold is_peak. exact _. Qed.

(** * 3. Monotone subsequences *)

Section Monotone.

  Context `{Funext} (u : nat -> R).

  (** With peaks beyond every [N], the peaks in order decrease. *)
  Section ManyPeaks.

    Context (hp : infinitely (is_peak u)).

    Definition next_peak `{lem : ExcludedMiddle} `{ua : Univalence}
        (N : nat) : {n : nat & (N <= n)%nat * is_peak u n}
      := minimal_n _ (fun n => LEM _ _) (hp N).

    Example next_peak_fst `{lem : ExcludedMiddle} `{ua : Univalence} (N : nat)
      : (next_peak N).1 = (minimal_n _ (fun n => LEM _ _) (hp N)).1 := idpath.

    Fixpoint peak_index `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) : nat
      := match k with
         | O => (next_peak 0).1
         | S k => (next_peak (S (peak_index k))).1
         end.

    Example peak_index_S `{lem : ExcludedMiddle} `{ua : Univalence}
        (k : nat) : peak_index (S k) = (next_peak (S (peak_index k))).1
      := idpath.

    Lemma peak_index_peak `{lem : ExcludedMiddle} `{ua : Univalence}
        (k : nat) : is_peak u (peak_index k).
    Proof. destruct k as [| k]; exact (snd (next_peak _).2). Qed.

    Lemma peak_index_increasing `{lem : ExcludedMiddle} `{ua : Univalence}
        : increasing_index peak_index.
    Proof. intro k. exact (fst (next_peak (S (peak_index k))).2). Qed.

    Lemma peak_index_decreasing `{lem : ExcludedMiddle} `{ua : Univalence}
        : Un_decreasing (fun k => u (peak_index k)).
    Proof.
      intro k. apply (peak_index_peak k). exact (leq_lt (peak_index_increasing k)).
    Qed.

  End ManyPeaks.

  (** Past [N] with no peak beyond it, each term has a larger later one. *)
  Section FewPeaks.

    Context (N : nat) (hN : ~ merely {n : nat & (N <= n)%nat * is_peak u n}).

    Lemma later_larger `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (h : (N <= n)%nat)
      : merely {m : nat & (n < m)%nat * (u n < u m)}.
    Proof.
      destruct (LEM (merely {m : nat & (n < m)%nat * (u n < u m)}) _) as [y | no]; [exact y |].
      refine (Empty_rec (hN (tr (n; (h, _))))). intros m hm.
      destruct (Rle_lt_dec (u m) (u n)) as [le | lt]; [exact le |].
      refine (Empty_rec (no (tr (m; (_, lt))))).
      destruct (equiv_leq_lt_or_eq hm) as [l | e]; [exact l |].
      destruct e. exact (Empty_rec (Rlt_irrefl _ lt)).
    Qed.

    Definition larger_after `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (h : (N <= n)%nat)
      : {m : nat & (n < m)%nat * (u n < u m)}
      := minimal_n _ (fun m => LEM _ _) (later_larger n h).

    Example larger_after_fst `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (h : (N <= n)%nat)
      : (larger_after n h).1 = (minimal_n _ (fun m => LEM _ _) (later_larger n h)).1 := idpath.

    Definition next_larger `{lem : ExcludedMiddle} `{ua : Univalence}
        (n : {n : nat & (N <= n)%nat}) : {n : nat & (N <= n)%nat}
      := ((larger_after n.1 n.2).1; leq_trans n.2 (leq_lt (fst (larger_after n.1 n.2).2))).

    Example next_larger_fst `{lem : ExcludedMiddle} `{ua : Univalence}
        (n : {n : nat & (N <= n)%nat})
      : (next_larger n).1 = (larger_after n.1 n.2).1 := idpath.

    Fixpoint larger_index `{lem : ExcludedMiddle} `{ua : Univalence}
        (k : nat) : {n : nat & (N <= n)%nat}
      := match k with
         | O => (N; leq_refl N)
         | S k => next_larger (larger_index k)
         end.

    Example larger_index_0 `{lem : ExcludedMiddle} `{ua : Univalence}
        : (larger_index 0).1 = N := idpath.

    Example larger_index_S `{lem : ExcludedMiddle} `{ua : Univalence}
        (k : nat) : larger_index (S k) = next_larger (larger_index k)
      := idpath.

    Lemma larger_index_step `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat)
      : ((larger_index k).1 < (larger_index (S k)).1)%nat
        * (u (larger_index k).1 < u (larger_index (S k)).1).
    Proof. exact (larger_after _ _).2. Qed.

    Lemma larger_index_increasing `{lem : ExcludedMiddle} `{ua : Univalence}
        : increasing_index (fun k => (larger_index k).1).
    Proof. intro k. exact (fst (larger_index_step k)). Qed.

    Lemma larger_index_growing `{lem : ExcludedMiddle} `{ua : Univalence}
        : Un_growing (fun k => u (larger_index k).1).
    Proof. intro k. exact (Rlt_le_incl _ _ (snd (larger_index_step k))). Qed.

  End FewPeaks.

  (** Every real sequence has a monotone subsequence. *)
  Theorem monotone_subsequence `{lem : ExcludedMiddle} `{ua : Univalence}
    : {φ : nat -> nat & increasing_index φ
                        * (Un_growing (fun k => u (φ k)) + Un_decreasing (fun k => u (φ k)))}.
  Proof.
    destruct (LEM (infinitely (is_peak u)) _)
      as [hp | hp].
    - exact (peak_index hp; (peak_index_increasing hp, inr (peak_index_decreasing hp))).
    - pose (P N := ~ merely {n : nat & (N <= n)%nat * is_peak u n}).
      assert (ex : merely {N : nat & P N}).
      { destruct (LEM (merely {N : nat & P N}) _) as [y | no]; [exact y |].
        refine (Empty_rec (hp _)). intro N.
        destruct (LEM (merely {n : nat & (N <= n)%nat * is_peak u n}) _) as [y | n]; [exact y |].
        exact (Empty_rec (no (tr (N; n)))). }
      destruct (minimal_n P (fun N => LEM _ _) ex) as [N hN].
      exact ((fun k => (larger_index N hN k).1);
             (larger_index_increasing N hN, inl (larger_index_growing N hN))).
  Qed.

End Monotone.
