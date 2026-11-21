(** Factorials of natural numbers: [factorial], its positivity, its
    strict monotonicity from [1] on, and its divisibility: every
    positive [n <= m] divides [factorial m], and a product
    [factorial n * factorial m] divides [factorial (n + m)].

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Nat.Factorial; the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md); its
    proofs are upstream's, over the kernel's Spaces.Nat.Core and
    Combinatorics/NatDivision. The binomial coefficients are
    Combinatorics/BinomialCoefficient.

    Contents:
    1. The definition
    2. Positivity and monotonicity
    3. Divisibility
    4. Examples

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Spaces.Nat.Factorial (factorial,
    nat_factorial_zero to nat_divides_factorial_mul_factorial_add'); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 95 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Spaces.Nat.Core
  Tactics.EvalIn.
From Quince.Combinatorics Require Import NatDivision.

Local Set Universe Minimization ToSet.

Local Open Scope nat_scope.

(** * 1. The definition *)

Fixpoint factorial n :=
  match n with
  | 0 => 1
  | S n => S n * factorial n
  end.

(** The factorial of [0] is [1]. *)
Definition nat_factorial_zero : factorial 0 = 1 := idpath.

(** The factorial of [n + 1] is [n + 1] times the factorial of [n]. *)
Definition nat_factorial_succ n : factorial n.+1 = n.+1 * factorial n
  := idpath.

(** A variant of [nat_factorial_succ] for a positive [n]. *)
Lemma nat_factorial_pred n
  : 0 < n -> factorial n = n * factorial (nat_pred n).
Proof.
  intros []; reflexivity.
Qed.

(** * 2. Positivity and monotonicity *)

(** Every factorial is positive. *)
Instance lt_zero_factorial n : 0 < factorial n.
Proof.
  induction n; exact _.
Qed.

(** Except for [factorial 0 = factorial 1], [factorial] is strictly
    monotone. The successor case is used twice in the general one. *)
Lemma nat_factorial_strictly_monotone_succ n
  : 0 < n -> factorial n < factorial n.+1.
Proof.
  intro H.
  rewrite <- (nat_mul_one_l (factorial n)).
  rapply (nat_mul_r_strictly_monotone _).
Qed.

Instance nat_factorial_strictly_monotone n m
  : 0 < n -> n < m -> factorial n < factorial m.
Proof.
  intros H1 H2; induction H2.
  - rapply nat_factorial_strictly_monotone_succ.
  - apply (lt_trans IHleq).
    rapply nat_factorial_strictly_monotone_succ.
Qed.

(** * 3. Divisibility *)

(** Every positive number at most [m] divides [factorial m]. *)
Instance nat_divides_factorial_factor n m
  : 0 < n -> n <= m -> (n | factorial m).
Proof.
  intros [] H2.
  1: exact _.
  induction H2; exact _.
Defined. (* data: the quotient, a divisibility being a sigma type *)

(** [factorial] is monotone from [<=] to divisibility. *)
Instance nat_divides_factorial_lt n m
  : n <= m -> (factorial n | factorial m).
Proof.
  intros H; induction H; exact _.
Defined. (* data: the quotient, a divisibility being a sigma type *)

(** A product of factorials divides the factorial of the sum. *)
Instance nat_divides_factorial_mul_factorial_add n m
  : (factorial n * factorial m | factorial (n + m)).
Proof.
  remember (n + m) as k eqn:p.
  revert k n m p; snapply nat_ind_strong; hnf; intros k IH n m p.
  destruct k.
  { apply equiv_nat_add_zero in p.
    destruct p as [p q].
    destruct p^, q^.
    exact _. }
  rewrite_refl nat_factorial_succ.
  rewrite <- p.
  rewrite nat_dist_r.
  assert (helper : forall n' m' (p' : n' + m' = k.+1),
           (factorial n' * factorial m' | n' * factorial k)).
  - intros n' m' p'.
    destruct n'; only 1: exact _.
    rewrite nat_factorial_succ.
    rewrite <- nat_mul_assoc.
    rapply nat_divides_mul_monotone.
    rapply IH.
    exact (ap nat_pred p').
  - napply nat_divides_add.
    + apply helper, p.
    + rewrite nat_mul_comm.
      apply helper.
      lhs napply nat_add_comm; exact p.
Defined. (* data: the quotient, a divisibility being a sigma type *)

(** The variant of [nat_divides_factorial_mul_factorial_add] that the
    binomial coefficients use. *)
Instance nat_divides_factorial_mul_factorial_add' n m
  : m <= n -> (factorial m * factorial (n - m) | factorial n).
Proof.
  intros H.
  rewrite <- (ap factorial (nat_add_sub_r_cancel H)).
  apply nat_divides_factorial_mul_factorial_add.
Defined. (* data: the quotient, a divisibility being a sigma type *)

(** * 4. Examples *)

Example factorial_five : factorial 5 = 120 := idpath.

Example factorial_four_lt_five : factorial 4 < factorial 5 := _.

Example factorial_three_divides_six : (factorial 3 | factorial 6) := _.
