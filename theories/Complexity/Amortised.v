(** The potential method for amortised cost, in Danielsson's form
    without subtraction: if each step [i] from a state [s] satisfies
    [cost + Φ(after) ≤ a i + Φ(s)], then [n] steps from [s] cost at most
    [Σ_{i<n} a i + Φ(s)], since the potentials telescope. The binary
    counter is the test: [incr] on a little-endian list of bits, with
    [Φ] the number of ones, has amortised cost [2], so [n] increments
    from zero cost at most [2 n].

    Original, following Danielsson, "Lightweight semiformal time
    complexity analysis for purely functional data structures" (POPL
    2008, author's version), section 9.3, p. 8 (the invariant
    [credit Σ₂ + n ≤ credit Σ₁ + time τ]), and Erickson, *Algorithms*,
    lecture 9 "Amortized Analysis" (Fall 2013), sections 9.1 and
    9.2.4, p. 4 (the potential method, [Σ aᵢ = Σ cᵢ + Φₙ - Φ₀], and the
    binary counter at amortised cost 2). Statements only; the proofs
    are original.

    Contents:
    1. The potential method
    2. The binary counter

    Layer: Complexity.
    Dependencies: Complexity Cost; Numbers Nat; Hierarchy Operations,
    Notations, List, RangeSum; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations List RangeSum.
From Quince.Numbers Require Import Nat.
From Quince.Complexity Require Import Cost.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The potential method *)

(** [n] steps from [s], the [i]-th by [step i]. *)
Fixpoint run {St : Type} (step : nat -> St -> Cost St) (n : nat) (s : St) : Cost St
  := match n with
     | O => cret s
     | S k => cbind (run step k s) (step k)
     end.

Example run_two (s : nat) : run (fun i t => tick (cret (t + i))) 2 s = (2, s + 0 + 1)
  := idpath.

(** Swapping the first two of three summands. *)
Lemma nat_add_swap_mid (a b c : nat) : a + (b + c) = b + (a + c).
Proof. rewrite !nat_add_assoc. exact (ap (fun t => t + c) (nat_add_comm a b)). Qed.

Section Potential.
  Context {St : Type} (step : nat -> St -> Cost St) (phi : St -> nat) (amort : nat -> nat)
    (h : forall i s, cost (step i s) + phi (snd (step i s)) <= amort i + phi s).

  (** The potentials telescope. *)
  Theorem potential_run (n : nat) (s : St)
    : cost (run step n s) + phi (snd (run step n s)) <= sum_range amort n + phi s.
  Proof.
    induction n as [| k IH].
    - exact (leq_refl _).
    - change (cost (run step k s) + cost (step k (snd (run step k s)))
                + phi (snd (step k (snd (run step k s))))
              <= sum_range amort k + amort k + phi s).
      rewrite <- nat_add_assoc.
      refine (leq_trans (nat_add_monotone (leq_refl _) (h k _)) _).
      rewrite nat_add_swap_mid.
      refine (leq_trans (nat_add_monotone (leq_refl _) IH) _).
      rewrite nat_add_swap_mid, nat_add_assoc. exact (leq_refl _).
  Qed.

  (** The amortised bound: the potential is never negative. *)
  Corollary amortised_bound (n : nat) (s : St)
    : cost (run step n s) <= sum_range amort n + phi s.
  Proof. exact (leq_trans (leq_add_r _ _) (potential_run n s)). Qed.
End Potential.

(** * 2. The binary counter *)

(** Increment on little-endian bits, one tick per bit visited. *)
Fixpoint incr (bs : list Bool) : Cost (list Bool)
  := match bs with
     | nil => tick (cret (true :: nil))
     | false :: bs' => tick (cret (true :: bs'))
     | true :: bs' => tick (cbind (incr bs') (fun r => cret (false :: r)))
     end.

Example incr_three : incr (true :: true :: nil) = (3, false :: false :: true :: nil) := idpath.

(** The number of ones, [Φ] for the counter. *)
Fixpoint count_ones (bs : list Bool) : nat
  := match bs with
     | nil => 0
     | true :: bs' => S (count_ones bs')
     | false :: bs' => count_ones bs'
     end.

Example count_ones_three : count_ones (true :: false :: true :: nil) = 2 := idpath.

(** Each increment has amortised cost [2]. *)
Lemma incr_potential (bs : list Bool) : cost (incr bs) + count_ones (snd (incr bs)) <= 2 + count_ones bs.
Proof.
  simple_list_induction bs b t IH.
  - exact (leq_refl _).
  - destruct b.
    + change (S (cost (incr t) + 0) + count_ones (snd (incr t)) <= S (2 + count_ones t)).
      rewrite nat_add_zero_r. exact (leq_succ IH).
    + exact (leq_refl _).
Qed.

Lemma sum_range_two (n : nat) : sum_range (fun _ => 2) n = 2 * n.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - change (sum_range (fun _ => 2) n + 2 = 2 * S n). rewrite IH. simpl.
    exact (nat_add_comm _ 2 @ ap S (nat_add_succ_r _ _)^).
Qed.

(** [n] increments from zero cost at most [2 n]. *)
Theorem counter_cost (n : nat) : cost (run (fun _ => incr) n nil) <= 2 * n.
Proof.
  pose proof (amortised_bound (fun _ => incr) count_ones (fun _ => 2) (fun _ => incr_potential) n nil)
    as b.
  rewrite sum_range_two in b. rewrite <- (nat_add_zero_r (2 * n)). exact b.
Qed.
