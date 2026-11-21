(** Binary words and compositions, two sequence classes. Words over
    two letters of size [1], [W = SEQ(Z + Z)] ([comb_words]), number
    [Wₙ = 2ⁿ] ([comb_count_words]). The positive integers sized by value
    form the class [I] (the size map [S : nat -> nat],
    [iscombclass_succ]), and compositions, [C = SEQ(I)]
    ([comb_compositions]), number [C_(n+1) = 2ⁿ]
    ([comb_count_compositions]). Both counts come from the sequence
    recurrence of [CombClassSeq]: [W_(n+1) = 2 Wₙ], and
    [C_(m+1) = C_m + Σ_(k ≤ m) I_k C_(m-k)], whose sum is [C_m] for
    [m ≥ 1].

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), chapter I: Example I.1, p. 16, and
    p. 34 (binary words, [Wₙ = 2ⁿ]); Note I.5, p. 27, and (34)–(37),
    pp. 40–41 (the class [I] and [Cₙ = 2^(n-1)] for [n ≥ 1]).
    Difference: the book reads both counts off the rational generating
    functions [1/(1 − 2z)] and [(1 − z)/(1 − 2z)]; here they are proved
    from the recurrence in [nat]. docs/hints/30-analytic-combinatorics.md,
    Combinatorial classes (a), lemma 10, gives the route.

    Contents:
    1. Sums in [nat]
    2. Words
    3. Compositions
    4. Examples

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Notations RangeSum List.
From Quince.Numbers Require Import Nat Int.
From Quince.Combinatorics Require Import FiniteType.
From Quince.AnalyticCombinatorics Require Import FormalPowerSeries CombClass CombClassOgf
  CombClassSeq.

Local Open Scope hierarchy_scope.

(** * 1. Sums in [nat] *)

(** [Σ_(i ≤ n) f_i = f_0 + Σ_(i < n) f_(i+1)] in [nat]. *)
Definition sum_range_shift_nat (f : nat -> nat) (n : nat)
  : sum_range f (S n) = (f 0 + sum_range (fun i => f (S i)) n)%nat
  := sum_range_shift f n.

Lemma sum_range_zero_nat (m : nat) : sum_range (fun _ : nat => 0%nat) m = 0%nat.
Proof.
  induction m as [| m IH]; [reflexivity | exact (nat_add_zero_r _ @ IH)].
Qed.

(** * 2. Words *)

(** Binary words: [W = SEQ(Z + Z)], two letters of size [1]. *)
Definition comb_letters : Unit + Unit -> nat := comb_sum_size (comb_point 1) (comb_point 1).

Definition comb_letters_pos : hfiber comb_letters 0 -> Empty.
Proof. intros [[[] | []] p]; exact (neq_nat_zero_succ 0 p^). Qed.

Definition comb_words : list (Unit + Unit) -> nat := comb_seq_size comb_letters.

#[local] Instance iscombclass_words : IsCombClass comb_words
  := iscombclass_seq comb_letters comb_letters_pos.

(** Example I.1: [Wₙ = 2ⁿ]. *)
Theorem comb_count_words (n : nat) : comb_count comb_words n = nat_pow 2 n.
Proof.
  induction n as [| n IH].
  - exact (comb_count_seq_zero comb_letters comb_letters_pos).
  - refine (comb_count_seq_succ comb_letters comb_letters_pos n @ _).
    rewrite sum_range_shift_nat, sum_range_shift_nat. simpl.
    rewrite nat_sub_zero_r, sum_range_zero_nat.
    change (comb_count (comb_seq_size comb_letters) n) with (comb_count comb_words n).
    rewrite IH. exact (nat_add_zero_r _).
Qed.

(** * 3. Compositions *)

(** The positive integers sized by value, the class [I] of (35), p. 40, and
    Note I.5, p. 27: one object of each size [n ≥ 1]. *)
Global Instance iscombclass_succ : IsCombClass S.
Proof.
  intros [| m].
  - exact (finite_equiv' Empty (equiv_to_empty (fun x => neq_nat_zero_succ _ x.2^))^-1
             finite_empty).
  - apply finite_contr.
    apply (Build_Contr _ ((m; idpath) : hfiber S (S m))). intros [k p].
    apply path_sigma_hprop. exact (ap nat_pred p)^.
Defined. (* computes: counts of compositions, as the Examples show *)

Definition comb_succ_pos : hfiber S 0 -> Empty
  := fun x => neq_nat_zero_succ _ x.2^.

Definition comb_compositions : list nat -> nat := comb_seq_size S.

#[local] Instance iscombclass_compositions : IsCombClass comb_compositions
  := iscombclass_seq S comb_succ_pos.

(** (37): [C_(n+1) = 2ⁿ]. *)
Theorem comb_count_compositions (n : nat)
  : comb_count comb_compositions (S n) = nat_pow 2 n.
Proof.
  set (C := comb_count comb_compositions).
  (** [Σ_(k ≤ m) I_k C_(m-k) = Σ_(i < m) C_(m-1-i)]. *)
  assert (hD : forall m, sum_range (fun k => comb_count S k * C (m - k))%nat (S m)
                         = sum_range (fun i => C (m - S i)%nat) m).
  { intro m. rewrite sum_range_shift_nat. simpl.
    apply sum_range_ext. intros i _. exact (nat_add_zero_r _). }
  (** [C_(m+1) = C_m + Σ_(k ≤ m) I_k C_(m-k)]. *)
  assert (step : forall m,
             C (S m) = (C m + sum_range (fun k => comb_count S k * C (m - k))%nat (S m))%nat).
  { intro m. refine (comb_count_seq_succ S comb_succ_pos m @ _).
    rewrite hD, sum_range_shift_nat. simpl.
    rewrite hD, nat_sub_zero_r. reflexivity. }
  induction n as [| n IH].
  - exact (step 0).
  - refine (step (S n) @ _).
    refine (ap (fun t => (C (S n) + t)%nat) (comb_count_seq S comb_succ_pos (S n))^ @ _).
    rewrite IH. simpl. rewrite nat_add_zero_r.
    exact (ap (nat_add _) IH).
Qed.

(** * 4. Examples *)

Example comb_count_words_3 : comb_count comb_words 3 = 8%nat := idpath.

Example comb_count_compositions_4 : comb_count comb_compositions 4 = 8%nat := idpath.

(** The series of [SEQ(Z + Z)] over the integers has [16] at [z⁴]. *)
Example comb_ogf_words_4
  : fps_coef (comb_ogf (R := Int) comb_words) 4 = int_of_nat 16
  := idpath.

