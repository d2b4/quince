(** Cut elimination for [PA_ω] and its consistency. One step lowers the
    cut bound by one at the price of the height: a derivation
    [pw (S ρ) α Γ] becomes [pw ρ (ω^α) Γ] ([pw_elim_step]), by
    induction on the derivation; every rule other than cut is rebuilt
    at the heights [ω^β < ω^α], and each cut, of rank at most [ρ], is
    removed by the reduction lemma ([pw_reduce]) at [ω^α], which bounds
    [ω^β + ω^γ] and [ω^γ + ω^β]. Iterated, it reaches cut bound 0 at a
    tower of [ω]-powers ([pw_elim]). A cut-free derivation of the empty
    sequent has no last rule, so no derivation of it exists
    ([pw_consistent]); neither does one of a sequent of false literals
    ([pw_no_false_seq]), such as [0 = 1] ([pw_zero_ne_one]), nor of
    both [A] and [¬A]
    ([pw_no_contradiction]).

    Original, after Bryce and Goré, "A formally verified constructive
    proof of the consistency of Peano arithmetic using ordinal
    assignments", arXiv 2603.00487v1 (2026): Theorems 13 and 14, p. 28,
    for the statements, and section 3.4, Lemma 15 and
    [inconsistent_danger], pp. 31-32, for the consistency. Their step
    lowers the degree by one at height [2^α] and their Theorem 13
    leaves the height unknown; here the step goes to [ω^α], since a
    height only bounds the premises' heights and [ω^α] bounds both sums
    without the base cases [2^α] needs, and the height after the
    iteration is named.

    Contents:
    1. One step of cut elimination
    2. Cut elimination
    3. Consistency

    Layer: Logic.
    Dependencies: ArithNnf, CantorNormalForm, CantorWellFounded,
    CantorArith, PAOmega, PAOmegaInversion, PAOmegaReduce; Hierarchy
    List; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Logic Require Import Syntax NaturalDeduction Robinson RobinsonLeibniz.
From Quince.Logic Require Import CantorNormalForm CantorWellFounded CantorArith.
From Quince.Logic Require Import ArithNnf PAOmega PAOmegaInversion PAOmegaReduce.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. One step of cut elimination *)

Lemma pw_elim_step {ρ : nat} {α : cnf} {Γ : list (nform 0)}
  : pw (S ρ) α Γ -> pw ρ (cnf_omega_pow α) Γ.
Proof.
  intros d.
  induction d as [α Γ b s t i h|α Γ A B β γ i l d1 IH1 l' d2 IH2|α Γ A B β i l d IH|α Γ A B β i l d IH|α Γ A β i l d IH|α Γ A k β i l d IH|α Γ C β γ r l d1 IH1 l' d2 IH2].
  - exact (pw_lit b s t i h).
  - exact (pw_and A B _ _ i (cnf_lt_omega_pow l) IH1 (cnf_lt_omega_pow l') IH2).
  - exact (pw_orl A B _ i (cnf_lt_omega_pow l) IH).
  - exact (pw_orr A B _ i (cnf_lt_omega_pow l) IH).
  - exact (pw_all A _ i (fun k => cnf_lt_omega_pow (l k)) IH).
  - exact (pw_ex A k _ i (cnf_lt_omega_pow l) IH).
  - exact (pw_reduce C (leq_pred' r) IH1 IH2
             (inl (cnf_omega_pow_add_lt l l')) (inl (cnf_omega_pow_add_lt l' l))).
Qed.

(** * 2. Cut elimination *)

(** [cnf_tower n α] is [α] under [n] powers of [ω]. *)
Fixpoint cnf_tower (n : nat) (α : cnf) : cnf
  := match n with
     | 0 => α
     | S n => cnf_tower n (cnf_omega_pow α)
     end.

(** Two powers over [0] give [ω^(ω^0) = ω^1]. *)
Example cnf_tower_two
  : cnf_tower 2 cnf_zero = cnf_cons (cnf_cons cnf_zero 0 cnf_zero) 0 cnf_zero
  := idpath.

Lemma pw_elim {ρ : nat} {α : cnf} {Γ : list (nform 0)}
  : pw ρ α Γ -> pw 0 (cnf_tower ρ α) Γ.
Proof.
  revert α; induction ρ as [|ρ IH]; intros α d.
  - exact d.
  - exact (IH _ (pw_elim_step d)).
Qed.

(** * 3. Consistency *)

(** A cut-free derivation of the empty sequent has no last rule: every
    rule but cut has its main formula in the sequent, and cut needs a
    rank below 0. *)
Lemma pw_cutfree_empty {α : cnf} : pw 0 α nil -> Empty.
Proof.
  assert (e : forall Γ, pw 0 α Γ -> (forall A, InList A Γ -> Empty) -> Empty).
  { intros Γ d h; destruct d as [α Γ b s t i|α Γ A B β γ i|α Γ A B β i|α Γ A B β i
                                |α Γ A β i|α Γ A k β i|α Γ C β γ r].
    1-6: exact (h _ i).
    exact (not_lt_zero_r _ r). }
  intros d; exact (e nil d (fun _ i => i)).
Qed.

(** [PA_ω] is consistent: the empty sequent has no derivation. *)
Theorem pw_consistent {ρ : nat} {α : cnf} : pw ρ α nil -> Empty.
Proof.
  intros d; exact (pw_cutfree_empty (pw_elim d)).
Qed.

(** No sequent of false literals is derivable, among them [0 = 1]. *)
Theorem pw_no_false_seq {ρ : nat} {α : cnf} {Γ : list (nform 0)}
  : seq_within nfalse Γ nil -> pw ρ α Γ -> Empty.
Proof.
  intros h d; exact (pw_consistent (pw_inv_false_gen d nil h)).
Qed.

(** No closed formula is derivable together with its negation: a cut
    on it would derive the empty sequent. *)
Theorem pw_no_contradiction {ρ ρ' : nat} {α β : cnf} {A : nform 0}
  : pw ρ α [A] -> pw ρ' β [nneg A] -> Empty.
Proof.
  intros d1 d2.
  set (m := nat_max (S (nrank A)) (nat_max ρ ρ')).
  refine (pw_consistent (ρ := m) (α := cnf_succ (cnf_max α β))
            (pw_cut A α β (leq_nat_max_l _ _) _ (pw_cut_bound _ d1) _ (pw_cut_bound _ d2))).
  - exact (cnf_le_lt_trans (cnf_le_max_l α β) (cnf_lt_succ _)).
  - exact (leq_trans (leq_nat_max_l ρ ρ') (leq_nat_max_r _ _)).
  - exact (cnf_le_lt_trans (cnf_le_max_r α β) (cnf_lt_succ _)).
  - exact (leq_trans (leq_nat_max_r ρ ρ') (leq_nat_max_r _ _)).
Qed.

(** In particular [0 = 1] has no derivation. *)
Theorem pw_zero_ne_one {ρ : nat} {α : cnf}
  : pw ρ α [nlit true tzero (num 1)] -> Empty.
Proof.
  apply pw_no_false_seq, seq_within_head.
  intro p; exact (neq_nat_zero_succ 0 p).
Qed.
