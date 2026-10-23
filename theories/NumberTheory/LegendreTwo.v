(** The second supplementary law. For an odd prime [p], [h = p/2], and
    [a = 2], the residues of [2k] for [k = 1, …, h] are [2k] itself, and
    [2k > h] exactly when [k − 1 ≥ h/2]; so Gauss's count is
    [h − h/2], and [(2/p) = (−1)^(h − h/2)]. Thus [2] is a square modulo
    [p] exactly when [h − h/2] is even, that is, when [p ≡ ±1 (mod 8)].

    Original. The statement is Mathlib's [legendreSym.at_two]
    (NumberTheory.LegendreSymbol.QuadraticReciprocity, read at
    [56a00585]), with [(−1)^(h − h/2)] for [χ₈ p], and
    [ZMod.exists_sq_eq_two_iff]; the proof through Gauss's lemma is the
    classical one; nothing is copied.

    Contents:
    1. Counting the places from [m] on
    2. The residues of [2k]
    3. The symbol at [2]

    Layer: NumberTheory.
    Dependencies: GaussFold, GaussLemma, Legendre, LegendreEuler,
    IntResidue, IntMod, Totient; Combinatorics Counting, ListSum;
    Algebra IdealGenerated, Divisibility; Numbers Nat, Int; Hierarchy
    Operations, Notations, Monoid, Ring, Power; HoTT Basics, Types,
    Truncations, Spaces.Nat, Spaces.Int, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Int Spaces.Finite.Fin Spaces.Finite.FinNat.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power.
From Quince.Combinatorics Require Import Counting ListSum.
From Quince.Numbers Require Import Nat Int.
From Quince.Algebra Require Import IdealGenerated Divisibility.
From Quince.NumberTheory Require Import IntResidue IntMod Totient Legendre LegendreEuler
  GaussFold GaussLemma.

Local Open Scope hierarchy_scope.

(** * 1. Counting the places from [m] on *)

(** Of the places [0, …, n − 1], [n − m] are at least [m]. *)
Lemma count_from (n m : nat)
  : sum_fin n (indicator (fun x : Fin n => (m <= fin_to_nat x)%nat)) = (n - m)%nat.
Proof.
  revert m. induction n as [| n IH]; intro m. 1: reflexivity.
  change (sum_fin n (indicator (fun x : Fin n => (m <= fin_to_nat x)%nat))
          + indicator (fun x : Fin (S n) => (m <= fin_to_nat x)%nat) (inr tt) = (S n - m)%nat).
  rewrite IH. unfold indicator. destruct (dec (m <= fin_to_nat (n := S n) (inr tt))%nat) as [l | nl].
  - exact (nat_add_comm _ 1 @ (nat_sub_succ_l n m l)^).
  - refine (nat_add_zero_r _ @ _). pose proof (fst gt_iff_not_leq nl) as g.
    exact (equiv_nat_sub_leq (leq_succ_l g) @ (equiv_nat_sub_leq g)^).
Qed.

(** [h < 2(x + 1)] exactly when [h/2 ≤ x]. *)
Lemma lt_double_succ_iff (h x : nat) : (h < 2 * S x)%nat <-> (h / 2 <= x)%nat.
Proof.
  pose proof (nat_div_mod_spec h 2) as e. pose proof (nat_mod_lt_r h 2 _) as l.
  revert e l. generalize (h / 2)%nat (h mod 2)%nat. intros q r e l. destruct e^.
  split.
  - intro b. destruct (dec (q <= x)%nat) as [c | c]. 1: exact c.
    apply Empty_rec. pose proof (nat_mul_l_monotone 2 (fst gt_iff_not_leq c)) as m2.
    exact (lt_irrefl _ (lt_leq_lt_trans (leq_trans m2 (leq_add_r _ _)) b)).
  - intro c. refine (leq_trans _ (nat_mul_l_monotone 2 (leq_succ c))).
    rewrite nat_mul_succ_r, <- nat_add_succ_r. exact (nat_add_l_monotone _ l).
Qed.

(** * 2. The residues of [2k] *)

Section Two.
  Context `{Funext} (p : Prime) (hp : nat_of_prime p <> 2%nat).

  Local Notation P := (int_of_nat (nat_of_prime p)).
  Local Notation h := (nat_of_prime p / 2)%nat.

  Lemma gauss_residue_two (k : nat) (l : (k <= h)%nat) : gauss_residue p 2%int k = (2 * k)%nat.
  Proof.
    unfold gauss_residue. apply (int_residue_unique p (lt_zero_prime p)).
    - rewrite (prime_succ_two_half p hp). exact (leq_succ (nat_mul_l_monotone 2 l)).
    - refine (transport (fun w => multiples_of P (w - int_of_nat (2 * k))) (int_nat_mul 2 k)^ _).
      exact (transport (multiples_of P) (int_add_neg_r _)^ (multiples_of_zero_r P)).
  Qed.

  (** Gauss's count for [a = 2] is [h − h/2]. *)
  Lemma gauss_count_two : gauss_count p 2%int = (h - h / 2)%nat.
  Proof.
    refine (_ @ count_from h (h / 2)). unfold gauss_count.
    apply sum_fin_ext. intro x. apply indicator_iff. intro x'.
    rewrite (gauss_residue_two _ (is_bounded_fin_to_nat x')).
    exact (lt_double_succ_iff h _).
  Qed.

  (** * 3. The symbol at [2] *)

  (** The second supplementary law: [(2/p) = (−1)^(h − h/2)]. *)
  Theorem legendre_two : legendre p 2%int = npow (- 1) (h - h / 2)%nat.
  Proof.
    refine (gauss_lemma p hp 2%int _ @ ap (npow (- 1)) gauss_count_two).
    refine (small_nonmultiple p hp 2%int _ _); first [intro z; discriminate z | exact _].
  Qed.

  (** [2] is a square modulo [p] exactly when [h − h/2] is even. *)
  Corollary two_square_iff
    : merely {y : zmod P & y * y = zmod_class P 2%int} <-> (2 | h - h / 2)%nat.
  Proof.
    refine (iff_compose (iff_inverse (legendre_one_iff p 2%int _)) _).
    1: refine (small_nonmultiple p hp 2%int _ _); first [intro z; discriminate z | exact _].
    refine (iff_compose _ (npow_neg_one_iff_even _)).
    exact (transport (fun w => legendre p 2%int = 1 <-> w = 1) legendre_two (iff_reflexive _)).
  Qed.

End Two.

(** [2] is a square modulo [7] and [17] ([3² ≡ 2], [6² ≡ 2]), not modulo
    [11]; the exponents [h − h/2] are [2], [4] and [3]. *)
Example legendre_two_small
  : (legendre ((7%nat; isprime_7) : Prime) 2%int, legendre ((11%nat; isprime_11) : Prime) 2%int,
     legendre ((17%nat; isprime_17) : Prime) 2%int) = (1%int, (- 1)%int, 1%int) := idpath.
