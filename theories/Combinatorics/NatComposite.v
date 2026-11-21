(** Composite natural numbers ([IsComposite], decidable, the complement
    of the primes above [1]) and the fundamental theorem of arithmetic:
    every number above [1] has a prime divisor, and every positive
    number is a product of primes (existence only).

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Nat.Division, lines 1206–1341; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); its proofs are upstream's, over the
    kernel's Spaces.Nat.Core. Combinatorics/NatDivision re-exports the
    whole module.

    Contents:
    1. Composite Numbers
    2. Fundamental theorem of arithmetic
    3. Examples

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Spaces.Nat.Division (lines 1206–1341:
    IsComposite to prime_factorization); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 127 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory.
From Quince.Combinatorics Require Import NatDivides NatDivMod NatDivModLaws
  NatPrime.

Local Set Universe Minimization ToSet.

Local Open Scope nat_scope.

(** * 1. Composite Numbers *)

(** A natural number larger than [1] is composite if it has a divisor
    other than [1] and itself. *)
Class IsComposite n : Type0
  := iscomposite : exists a, 1 < a < n /\ (a | n).

Definition gt_1_iscomposite@{} n : IsComposite n -> 1 < n.
Proof.
  intros [a [[H1 H2] H3]].
  exact _.
Qed.
Hint Immediate gt_1_iscomposite : typeclass_instances.

(** Being composite is a decidable property. *)
Instance decidable_iscomposite@{} n : Decidable (IsComposite n).
Proof.
  unfold IsComposite.
  rapply (decidable_exists_nat n).
  intros k c.
  exact (snd (fst c)).
Defined. (* computes: a decision procedure *)

(** For a number larger than [1], being prime is equivalent to not being
    composite. *)
Definition isprime_iff_not_iscomposite@{} n
  : IsPrime n <-> 1 < n /\ ~ IsComposite n.
Proof.
  split.
  - intros H.
    split; only 1: exact _.
    intros [a [[H2 H3] H4]].
    apply isprime in H4.
    destruct H4 as [H4|H4]; destruct H4; exact (lt_irrefl _ _).
  - intros [H1 H].
    rapply Build_IsPrime.
    intros m d.
    destruct (dec (1 < d.1)) as [H2|H2].
    + pose proof (divides_divisor _ _ d) as d'.
      apply leq_divides in d'.
      2: exact _.
      apply equiv_leq_lt_or_eq in d'.
      destruct d' as [d'|d'].
      * assert (H' : IsComposite n).
        { exists d.1.
          split; only 1: split; exact _. }
          contradiction H.
      * destruct d as [d r].
        simpl in *.
        destruct d'.
         left.
         rewrite <- nat_div_cancel with d.
         2: exact _.
         rewrite <- nat_div_mul_cancel_l with d m.
         2: exact _.
         by apply (ap (fun x => x / d)).
    + apply geq_iff_not_lt in H2.
      destruct d as [d r].
      simpl in *; hnf in H2.
      destruct d.
      { rewrite nat_mul_zero_l in r.
        destruct n.
        1: contradiction (not_lt_zero_r _ H1).
        contradiction (neq_nat_zero_succ _ r). }
      destruct d.
      { rewrite nat_mul_one_l in r.
        by right. }
      apply leq_pred' in H2.
      contradiction (not_lt_zero_r d).
Defined. (* data: primality carries its divisor test *)

(** And since [IsComposite] is decidable, we can show that being not
    prime is equivalent to being composite. *)
Definition not_isprime_iff_iscomposite@{} n
  : 1 < n /\ ~ IsPrime n <-> IsComposite n.
Proof.
  napply iff_compose.
  - napply iff_functor_prod.
    1: exact iff_refl.
    napply iff_compose.
    + apply iff_not.
      rapply isprime_iff_not_iscomposite.
    + rapply iff_not_prod.
  - napply iff_compose.
    1: napply sum_distrib_l.
    napply iff_compose.
    + napply iff_functor_sum.
      1: apply iff_contradiction.
      napply iff_functor_prod.
      1: exact iff_refl.
      rapply iff_stable.
    + napply iff_compose.
      1: rapply sum_empty_l.
      split; only 1: exact snd.
      intros H; split; only 2: exact H.
      exact _.
Defined. (* data: primality carries its divisor test *)

(** * 2. Fundamental theorem of arithmetic *)

(** Every natural number greater than [1] has a prime divisor. *)
Definition exists_prime_divisor@{} n
  : 1 < n -> exists (p : Prime), (p | n).
Proof.
  revert n; snapply nat_ind_strong; hnf; intros n IHn H.
  destruct (dec (IsPrime n)) as [x|x].
  1: exists (_; x); exact _.
  pose (r := (H, x)).
  apply not_isprime_iff_iscomposite in r.
  destruct r as [d [[H1 H2] H3]].
  destruct (IHn d _ _) as [p r].
  exists p.
  exact _.
Defined. (* data: a divisibility carries its quotient *)

(** Any natural number can either be written as a product of primes or
    is zero. *)
Definition prime_factorization@{} n
  : 0 < n
    -> exists (l : list Prime),
      n = fold_right (fun (p : Prime) n => nat_mul p n) 1 l.
Proof.
  revert n; snapply nat_ind_strong; hnf; intros n IHn H.
  destruct H as [|n IH].
  1: exists nil; reflexivity.
  destruct (exists_prime_divisor n.+1 _) as [p d].
  pose proof (l := lt_divides d.1 n.+1 _ _ _).
  destruct d as [k H].
  destruct (IHn k l) as [f r].
  { destruct H, k.
    1: contradiction (lt_irrefl 0).
    exact _. }
  exists (p :: f)%list.
  simpl; destruct r.
  symmetry.
  lhs napply nat_mul_comm.
  exact H.
Defined. (* data: a prime *)

(** TODO: show that any two prime factorizations are unique up to
    permutation of the lists. *)

(** * 3. Examples *)

Example iscomposite_nine : IsComposite 9 := ltac:(decide).

Example not_iscomposite_seven : ~ IsComposite 7 := ltac:(decide).
