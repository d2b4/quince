(** The sequence construction and the [k]-fold product of combinatorial
    classes. For a class [B], [SEQ(B)] is [list B] sized by the sum of
    the sizes ([comb_seq_size]). It is isomorphic to [E + B × SEQ(B)]
    ([comb_seq_iso]), so when [B] has no object of size [0] its fibres
    are finite by strong induction on the size ([iscombclass_seq]), its
    counts satisfy [S₀ = 1] and [Sₙ = Σ_(k ≤ n) B_k S_(n-k)] for
    [n ≥ 1] ([comb_count_seq_zero], [comb_count_seq_succ]), and its
    generating function satisfies [S = 1 + B·S] ([comb_ogf_seq_eq]) and
    [S·(1 − B) = 1] ([comb_ogf_seq_inv]). The [k]-fold product [B^k]
    ([comb_tuple]) has generating function [B(z)^k]
    ([comb_ogf_tuple]). Words and compositions are [CombClassWords].

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), chapter I: the sequence class, p. 25,
    with its size, p. 26; the sequence part of Theorem I.1, p. 27
    ([A = SEQ(B) ⟹ A(z) = 1/(1 − B(z))], for [B₀ = ∅]), rendered
    2026-11-17; (27), p. 31 ([SEQ_k(B)], with [A(z) = B(z)^k]).
    Differences: the quotient [1/(1 − B(z))] is stated as
    [S·(1 − B) = 1], with no division in the ring; [SEQ_k(B)] is the
    iterated product [B × (B × ⋯ × E)], not the lists of length [k].
    docs/hints/30-analytic-combinatorics.md, Combinatorial classes (a),
    lemmas 8–9, gives the route.

    Contents:
    1. Sequences
    2. The k-fold product
    3. Examples

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Ring RangeSum
  Power Fin FinNat List CRingTactic.
From Quince.Numbers Require Import Nat.
From Quince.Combinatorics Require Import FiniteType FiniteClosure FiniteSigma.
From Quince.AnalyticCombinatorics Require Import FormalPowerSeries FpsRing CombClass CombClassOgf.

Local Open Scope hierarchy_scope.

#[local] Existing Instance issemiring_isring.

(** * 1. Sequences *)

Section Seq.

  Context {A : Type} (sA : A -> nat).

  (** p. 26: [|(β₁, …, β_ℓ)| = |β₁| + ⋯ + |β_ℓ|]. *)
  Fixpoint comb_seq_size (l : list A) : nat
    := match l with
       | nil => 0%nat
       | cons a l => (sA a + comb_seq_size l)%nat
       end.

  (** [SEQ(B) ≅ E + B × SEQ(B)]. *)
  Definition comb_seq_equiv : list A <~> Unit + prod A (list A)
    := equiv_adjointify
         (fun l => match l with nil => inl tt | cons a l => inr (a, l) end)
         (fun x => match x with inl _ => nil | inr (a, l) => cons a l end)
         (fun x => match x with inl tt => idpath | inr (a, l) => idpath end)
         (fun l => match l with nil => idpath | cons a l => idpath end).

  Definition comb_seq_iso
    : CombIso comb_seq_size (comb_sum_size (comb_point 0) (comb_prod_size sA comb_seq_size)).
  Proof. exists comb_seq_equiv. intros [| a l]; reflexivity. Defined. (* computes: counts of sequences *)

  (** With no object of size [0] in [B], [SEQ(B)] is a class. *)
  Lemma iscombclass_seq `{IsCombClass A sA} (h0 : hfiber sA 0 -> Empty)
    : IsCombClass comb_seq_size.
  Proof.
    intro n. induction n as [n IH] using nat_ind_strong.
    refine (finite_equiv' _ (comb_iso_fiber comb_seq_iso n)^-1 _).
    refine (finite_equiv' _ (comb_fiber_sum _ _ n)^-1 (finite_sum _ _)).
    refine (finite_equiv' _ (comb_fiber_prod sA _ n)^-1 (finite_sigma _ (H0 := _))).
    intro k. unfold comb_prod_split.
    generalize (is_bounded_fin_to_nat k). generalize (fin_to_nat k).
    intros [| j] hj.
    - exact (finite_equiv' Empty (equiv_to_empty (fun x => h0 (fst x)))^-1 finite_empty).
    - refine (finite_prod _ _ (H0 := IH _ _)).
      exact (lt_moveR_nV (S j) (leq_pred' hj) (leq_succ (leq_add_l _ _))).
  Defined. (* computes: [comb_count] of a sequence class reduces to a number *)

  Context `{IsCombClass A sA} (h0 : hfiber sA 0 -> Empty).

  #[local] Instance iscombclass_seq_local : IsCombClass comb_seq_size
    := iscombclass_seq h0.

  (** [Sₙ = [n = 0] + Σ_(k ≤ n) B_k S_(n-k)]. *)
  Lemma comb_count_seq (n : nat)
    : comb_count comb_seq_size n
      = (comb_count (comb_point 0) n
         + sum_range (fun k => comb_count sA k * comb_count comb_seq_size (n - k))%nat (S n))%nat.
  Proof.
    refine (comb_count_iso comb_seq_iso n @ _).
    refine (comb_count_sum _ _ n @ _).
    exact (ap (nat_add _) (comb_count_prod _ _ n)).
  Qed.

  Lemma comb_count_seq_zero : comb_count comb_seq_size 0 = 1%nat.
  Proof.
    refine (comb_count_seq 0 @ _).
    rewrite comb_count_point.
    change (S (0 + comb_count sA 0 * comb_count comb_seq_size 0)%nat = 1%nat).
    exact (ap (fun m => S (0 + m * _)%nat)
             (fcard_equiv' (equiv_to_empty h0) (H0 := finite_empty) : comb_count sA 0 = 0%nat)).
  Qed.

  Lemma comb_count_seq_succ (n : nat)
    : comb_count comb_seq_size (S n)
      = sum_range (fun k => comb_count sA k * comb_count comb_seq_size (S n - k))%nat (S (S n)).
  Proof. refine (comb_count_seq (S n) @ _). rewrite comb_count_point. reflexivity. Qed.

  Section Ogf.

    Context {R : Type} `{IsCommutativeRing R}.

    Local Notation c := fps_coef.
    Local Notation S := (comb_ogf (R := R) comb_seq_size).
    Local Notation B := (comb_ogf (R := R) sA).

    (** [S = 1 + B·S], on coefficients. *)
    Lemma comb_ogf_seq (n : nat) : c S n = c (1 + B * S) n.
    Proof.
      refine (comb_ogf_iso comb_seq_iso n @ _).
      refine (comb_ogf_sum _ _ n @ _).
      exact (ap011 plus (comb_ogf_neutral n) (comb_ogf_prod _ _ n)).
    Qed.

    Lemma comb_ogf_seq_eq `{Funext} : S = 1 + B * S.
    Proof. apply fps_path. exact comb_ogf_seq. Qed.

    (** Theorem I.1: [S·(1 − B) = 1], that is, [S = 1/(1 − B)]. *)
    Theorem comb_ogf_seq_inv `{Funext} : S * (1 - B) = 1.
    Proof.
      set (S' := S). set (B' := B).
      assert (e : S' = 1 + B' * S') by exact comb_ogf_seq_eq.
      refine (_ @ ap (fun t => t - B' * S') e @ _); cring_paths.
    Qed.

  End Ogf.

End Seq.

(** * 2. The k-fold product *)

Section Tuple.

  Context {A : Type} (sA : A -> nat) `{IsCombClass A sA}.

  (** [B^k = B × (B × ⋯ × E)]. *)
  Fixpoint comb_tuple (k : nat) : Type
    := match k with O => Unit | S k => prod A (comb_tuple k) end.

  Fixpoint comb_tuple_size (k : nat) : comb_tuple k -> nat
    := match k with
       | O => comb_point 0
       | S k => comb_prod_size sA (comb_tuple_size k)
       end.

  Global Instance iscombclass_tuple (k : nat) : IsCombClass (comb_tuple_size k).
  Proof.
    induction k as [| k IH].
    - exact (iscombclass_point 0).
    - exact (iscombclass_prod sA (comb_tuple_size k)).
  Defined. (* computes: counts of tuples, as the Examples show *)

  (** (27): [SEQ_k(B)] has [A(z) = B(z)^k]. *)
  Theorem comb_ogf_tuple `{Funext} {R : Type} `{IsCommutativeRing R} (k : nat)
    : comb_ogf (R := R) (comb_tuple_size k) = npow (comb_ogf sA) k.
  Proof.
    induction k as [| k IH].
    - apply fps_path. exact comb_ogf_neutral.
    - exact (comb_ogf_prod_eq sA (comb_tuple_size k) @ ap (fun t => comb_ogf sA * t) IH).
  Qed.

End Tuple.

(** * 3. Examples *)

(** [Z × Z × E], the 2-fold product of the atom, has one object, of size [2]. *)
Example comb_count_tuple_2 : comb_count (comb_tuple_size (comb_point 1) 2) 2 = 1%nat
  := idpath.
