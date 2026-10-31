(** Minsky machine halting as regular FRACTRAN halting (Theorem 6.3).
    The primes of the encoding are the even and odd terms of the
    increasing sequence [prime_seq] ([mf_p], [mf_q]), so each sequence
    is injective and the two are disjoint. A machine [P] with registers
    below [n] first loses its self loops ([mm_remove_self_loops]), at
    the cost of a spare register [0]; the program of the result
    ([mm_fractran]) is regular, and halts from
    [p_1 · q_1^{x_1} ⋯ q_n^{x_n}] exactly when [P] halts from
    [(1, [x_1; …; x_n])], because the spare register adds the factor
    [q_0^0 = 1] ([mf_regs_vcons]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 6.2, Theorem 6.3 and its proof, p. 35:19.
    The paper fixes the two sequences of primes without naming them;
    here they come from Euclid's [prime_gt]
    ([Combinatorics/InfinitePrimes]).

    Contents:
    1. Two disjoint sequences of primes
    2. The spare register
    3. Theorem 6.3

    Layer: Logic.
    Dependencies: Hierarchy List; Combinatorics NatPrime, NatDouble, InfinitePrimes;
    Logic DioLogic, Minsky, MinskySelfLoop, Fractran, MinskyFractran;
    HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Combinatorics Require Import NatPrime NatDouble InfinitePrimes.
From Quince.Logic Require Import DioLogic Minsky MinskySelfLoop Fractran MinskyFractran.

Local Open Scope nat_scope.

(** * 1. Two disjoint sequences of primes *)

(** The labels' primes, the even terms of [prime_seq]. *)
Definition mf_p (i : nat) : Prime := prime_seq (nat_double i).

(** The registers' primes, the odd terms of [prime_seq]. *)
Definition mf_q (j : nat) : Prime := prime_seq (S (nat_double j)).

Example mf_p_q_0 : (nat_of_prime (mf_p 0), nat_of_prime (mf_q 0)) = (2, 3) := idpath.

Lemma mf_p_inj (i i' : nat) (e : nat_of_prime (mf_p i) = mf_p i') : i = i'.
Proof.
  exact (nat_double_inj _ _ (prime_seq_inj _ _ e)).
Qed.

Lemma mf_q_inj (j j' : nat) (e : nat_of_prime (mf_q j) = mf_q j') : j = j'.
Proof.
  exact (nat_double_inj _ _ (path_nat_succ _ _ (prime_seq_inj _ _ e))).
Qed.

Lemma mf_p_q (i j : nat) : nat_of_prime (mf_p i) <> mf_q j.
Proof.
  intro e. pose proof (ap nat_split (prime_seq_inj _ _ e)) as e'.
  rewrite (fst (nat_split_double i)), (snd (nat_split_double j)) in e'. exact (inl_ne_inr _ _ e').
Qed.

(** * 2. The spare register *)

(** A spare register [0] holding [0] adds the factor [q_0^0 = 1]: the
    rest is [q_1^{v_0} ⋯ q_n^{v_{n-1}}]. *)
Lemma mf_regs_vcons (q : nat -> Prime) (n : nat) (v : nat -> nat)
  : mf_regs q (S n) (vcons 0 v) = mf_regs (fun j => q (S j)) n v.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - change (mf_regs q (S n) (vcons 0 v) * nat_pow (q (S n)) (v n)
            = mf_regs (fun j => q (S j)) n v * nat_pow (q (S n)) (v n)).
    exact (ap (fun a => a * _) IH).
Qed.

(** * 3. Theorem 6.3 *)

(** Theorem 6.3: for a machine [P] with registers below [n] there is a
    regular FRACTRAN program that halts from
    [p_1 · q_1^{x_1} ⋯ q_n^{x_n}] exactly when [P] halts from
    [(1, [x_1; …; x_n])]. *)
Theorem mm_fractran `{Funext} (n : nat) (P : list mm_instr) (h : mm_regs n 1 P)
  : {Q : list (nat * nat) & prod (fr_regular Q)
       (forall v, mm_halts 1 P (1, v)
                  <-> fr_halts Q (mf_p 1 * mf_regs (fun j => mf_q (S j)) n v))}.
Proof.
  destruct (mm_remove_self_loops n P h) as [P1 [[hr hs] e]].
  exists (mf_code mf_p mf_q 1 P1). split; [exact (fr_regular_mf_code _ _ _ _) |].
  intro v. rewrite <- mf_regs_vcons.
  refine (iff_compose (e v) _).
  exact (mf_halts_iff mf_p mf_q mf_p_inj mf_q_inj mf_p_q (S n) 1 P1 hs hr (1, vcons 0 v)).
Defined. (* data: the program *)
