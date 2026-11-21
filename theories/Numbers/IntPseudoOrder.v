(** The integers' order, two further facts. First, the naturals' order
    is the integers' restricted along [int_of_nat]: [n ≤ m] exactly when
    [int_of_nat n ≤ int_of_nat m], and [n < m] exactly when
    [int_of_nat n < int_of_nat m], so [int_of_nat] is an order embedding
    for both. Second, with the apartness [x <> y], the integers are a
    pseudo-ordered ring ([IsPseudoOrderedRing]): [<] is a full
    pseudo-order compatible with addition and with products of positive
    elements.

    Re-proved from Coq-HoTT Classes.implementations.natpair_integers
    ([Zle_cast_embedding], [Z_is_apart], [Z_full_psorder],
    [Zmult_strong_ext_l], [Z_full_pseudo_srorder]; the module names no
    author) onto the Quince tower. Upstream works over its quotient of
    pairs of naturals and proves each law of the apartness and the
    pseudo-order by induction on representatives; here the integers are
    the kernel's [Int], already a strictly ordered ring with a decided
    trichotomy ([Numbers/IntOrder]), so the pseudo-ordered ring is
    [Hierarchy/DecidablePseudoOrder]'s [ispseudoorderedring_trichotomy]
    at [Int]. Upstream's [OrderEmbedding] is stated for [≤] only; the
    strict form is added. The reflection of [≤] is proved from the
    naturals' dichotomy and [x < x + 1], not by unfolding the order.

    Contents:
    1. The naturals' order in the integers
    2. The integers a pseudo-ordered ring

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Classes.implementations.natpair_integers
    (`Zle_cast_embedding`, `Z_is_apart`, `Z_full_psorder`,
    `Zmult_strong_ext_l`, `Z_full_pseudo_srorder`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 120 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Truncations.Core Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing PseudoOrder
  PseudoOrderedRing DecidablePseudoOrder.
From Quince.Numbers Require Import Nat Int IntOrder.
Local Open Scope hierarchy_scope.

(** * 1. The naturals' order in the integers *)

Lemma int_of_nat_succ_add_one (n : nat) : int_of_nat (S n) = int_of_nat n + 1.
Proof.
  refine ((int_nat_succ n)^ @ _).
  exact (int_add_succ_r _ 0 @ ap int_succ (int_add_0_r _))^.
Qed.

Lemma int_of_nat_le (n m : nat) (p : n ≤ m) : int_of_nat n ≤ int_of_nat m.
Proof.
  unfold le, le_int. change (int_nonneg (int_add (int_of_nat m) (int_neg (int_of_nat n)))).
  rewrite (int_nat_sub m n p). exact (int_nonneg_of_nat _).
Qed.

Lemma int_of_nat_le_reflect (n m : nat) (q : int_of_nat n ≤ int_of_nat m) : n ≤ m.
Proof.
  destruct (leq_dichotomy n m) as [p | g]; [exact p |].
  pose proof (transitivity (int_of_nat_le _ _ g) q) as r.
  rewrite int_of_nat_succ_add_one in r.
  elim (strict_ordered_ring_lt_not_le _ _
          (strict_ordered_ring_lt_plus_pos (int_of_nat m) 1 strict_ordered_ring_zero_lt_one) r).
Qed.

Lemma int_of_nat_lt (n m : nat) (p : n < m) : int_of_nat n < int_of_nat m.
Proof.
  apply (snd (strict_ordered_ring_lt_iff _ _)). split.
  - apply int_of_nat_le. exact (leq_succ_l p).
  - intro q. exact (lt_irrefl n (lt_lt_leq_trans p (int_of_nat_le_reflect _ _ q))).
Qed.

Lemma int_of_nat_lt_reflect (n m : nat) (q : int_of_nat n < int_of_nat m) : n < m.
Proof.
  destruct (leq_dichotomy m n) as [p | g]; [| exact g].
  elim (strict_ordered_ring_lt_not_le _ _ q (int_of_nat_le _ _ p)).
Qed.

Theorem int_of_nat_le_iff (n m : nat) : n ≤ m <-> int_of_nat n ≤ int_of_nat m.
Proof. exact (int_of_nat_le n m, int_of_nat_le_reflect n m). Qed.

Theorem int_of_nat_lt_iff (n m : nat) : n < m <-> int_of_nat n < int_of_nat m.
Proof. exact (int_of_nat_lt n m, int_of_nat_lt_reflect n m). Qed.

(** [2 ≤ 5] in the naturals, read back from the integers, where it holds
    by computation. *)
Example int_of_nat_le_reflect_two_five : 2%nat ≤ 5%nat := int_of_nat_le_reflect 2 5 tt.

Example int_of_nat_lt_reflect_two_three : 2%nat < 3%nat := int_of_nat_lt_reflect 2 3 tt.

(** * 2. The integers a pseudo-ordered ring *)

Global Instance ispseudoorderedring_int `{Funext} : IsPseudoOrderedRing Int
  := ispseudoorderedring_trichotomy int_trichotomy.

Section Examples.

  Context `{Funext}.

  (** Cotransitivity at [-1 < 2], with [0] between them. *)
  Example int_cotrans_neg_one_two : merely (((- (1 : Int)) < 0) + ((0 : Int) < 2)).
  Proof. apply (pseudo_order_cotrans (- 1) 2). exact tt. Qed.

  Example int_lt_plus_pos_two : (- (1 : Int)) < (- 1) + 2 := pseudo_lt_plus_pos (- 1) 2 tt.

End Examples.
