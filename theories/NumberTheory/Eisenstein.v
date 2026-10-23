(** Eisenstein's lemma. Let [p = 2h + 1] be an odd prime and [a] an odd
    natural number that [p] does not divide. Then
    [(a/p) = (−1)^T] with [T = Σ_{k=1}^{h} ⌊ak/p⌋]. For [k] in
    [1, …, h] write [ak = p⌊ak/p⌋ + r(k)] and let [f(k)] be the fold of
    [r(k)] in Gauss's lemma, so [r(k) + 2f(k) = f(k) + p] when
    [r(k) > h] and [r(k) = f(k)] otherwise. Summing over [k], and using
    that the folds permute [1, …, h],
    [aS + 2B = pT + S + μp] with [S = Σ k] and [μ] Gauss's count. As [a]
    and [p] are odd, [T + μ] is even, and Gauss's lemma gives the claim.

    Original. The statement is Mathlib's [ZMod.eisenstein_lemma]
    (NumberTheory.LegendreSymbol.GaussEisensteinLemmas, read at
    [56a00585]), whose proof reduces modulo [2] the same identity
    ([eisenstein_lemma_aux₁]); nothing is copied.

    Contents:
    1. Parity
    2. The terms
    3. The sum
    4. Eisenstein's lemma

    Layer: NumberTheory.
    Dependencies: FloorSum, GaussFold, GaussLemma, Legendre,
    LegendreEuler, IntResidue, IntMod; Combinatorics Counting, ListSum,
    FinSumPermute; Algebra IdealGenerated, CRingTactic; Numbers Nat, Int;
    Hierarchy Operations, Notations, Monoid, Ring, Power; HoTT Basics,
    Types, Spaces.Nat, Spaces.Int, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int
  Spaces.Finite.Fin Spaces.Finite.FinNat.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power.
From Quince.Combinatorics Require Import Counting ListSum FiniteSum FinSumPermute.
From Quince.Numbers Require Import Nat Int.
From Quince.Algebra Require Import IdealGenerated CRingTactic.
From Quince.NumberTheory Require Import IntResidue IntMod Legendre LegendreEuler GaussFold
  GaussLemma FloorSum.

Local Open Scope hierarchy_scope.

(** * 1. Parity *)

(** When [t + m] is even, [(−1)^t = (−1)^m]. *)
Lemma npow_neg_one_even_sum (t m : nat) (d : (2 | t + m)%nat)
  : npow (- 1 : Int) t = npow (- 1) m.
Proof.
  assert (e1 : npow (- 1 : Int) t * npow (- 1) m = 1)
    by exact ((npow_add _ t m)^ @ snd (npow_neg_one_iff_even _) d).
  assert (e2 : npow (- 1 : Int) m * npow (- 1) m = 1).
  { refine ((npow_add _ m m)^ @ snd (npow_neg_one_iff_even _) _). exists m. nat_cring. }
  refine ((monoid_unit_r _)^ @ ap (fun w => _ * w) e2^ @ _ @ ap (fun w => w * _) e1
          @ monoid_unit_l _).
  cring_paths.
Qed.

(** From [aS + 2B = pT + S + μp] with [a] and [p] odd, [T + μ] is even. *)
Lemma odd_identity_even (a p s b t m : nat) (ha : a = S (2 * (a / 2))) (hp : p = S (2 * (p / 2)))
  (e : (a * s + 2 * b = p * t + s + m * p)%nat) : (2 | t + m)%nat.
Proof.
  revert ha hp e. generalize (a / 2)%nat (p / 2)%nat. intros a' h ha hp e. destruct ha^, hp^.
  assert (e' : (2 * (a' * s + b) + s = (2 * (h * t + h * m) + (t + m)) + s)%nat).
  { refine (_ @ e @ _); nat_cring. }
  pose proof (isinj_nat_add_r s _ _ e') as e''.
  exact (nat_divides_add_r 2 _ _ (nat_divides_mul_l' 2 _)
           (transport (fun w => (2 | w)%nat) e'' (nat_divides_mul_l' 2 _))).
Qed.

(** * 2. The terms *)

Lemma fold_big_identity (r d n : nat) (e : n = (d + r)%nat) : (r + 2 * (1 * d) = d + 1 * n)%nat.
Proof. destruct e^. nat_cring. Qed.

Lemma fold_small_identity (r n : nat) : (r + 2 * (0 * r) = r + 0 * n)%nat.
Proof. nat_cring. Qed.

Lemma add_identity (x y z w v u : nat) (e1 : x = (y + z)%nat) (e2 : (z + w = v + u)%nat)
  : (x + w = y + v + u)%nat.
Proof. destruct e1^. rewrite <- nat_add_assoc, e2. apply nat_add_assoc. Qed.

Lemma sum_fin_nat_plus (n : nat) (f g : Fin n -> nat)
  : sum_fin n (fun x => (f x + g x)%nat) = (sum_fin n f + sum_fin n g)%nat.
Proof. exact (sum_fin_plus n f g). Qed.

Lemma sum_fin_nat_mul_l (c n : nat) (f : Fin n -> nat)
  : sum_fin n (fun x => (c * f x)%nat) = (c * sum_fin n f)%nat.
Proof. exact (sum_fin_hom (fun y => (c * y)%nat) (nat_mul_zero_r c) (nat_dist_l c) n f)^. Qed.

Lemma sum_fin_nat_mul_r (c n : nat) (f : Fin n -> nat)
  : sum_fin n (fun x => (f x * c)%nat) = (sum_fin n f * c)%nat.
Proof. exact (sum_fin_hom (fun y => (y * c)%nat) idpath (fun y z => nat_dist_r y z c) n f)^. Qed.

Section Eisenstein.
  Context `{Funext} (p : Prime) (hp : nat_of_prime p <> 2%nat) (a : nat)
    (na : ~ multiples_of (int_of_nat (nat_of_prime p)) (int_of_nat a)).

  Local Notation h := (nat_of_prime p / 2)%nat.
  Local Notation K x := (S (fin_to_nat x)).
  Local Notation R x := (gauss_residue p (int_of_nat a) (K x)).
  Local Notation F x := (gauss_fold p (int_of_nat a) (K x)).
  Local Notation I x
    := (indicator (fun y : Fin h => (h < gauss_residue p (int_of_nat a) (K y))%nat) x).

  (** The residue of [ak] is [ak mod p]. *)
  Lemma gauss_residue_nat (k : nat) : gauss_residue p (int_of_nat a) k = ((a * k) mod p)%nat.
  Proof.
    refine (ap (int_residue p) (int_nat_mul a k) @ _).
    apply (int_residue_unique p (lt_zero_prime p)).
    - exact (nat_mod_lt_r _ _ (lt_zero_prime p)).
    - exact (nat_residue_spec p (a * k)).
  Qed.

  Lemma term_split (x : Fin h) : (a * K x = p * ((a * K x) / p) + R x)%nat.
  Proof. rewrite gauss_residue_nat. exact (nat_div_mod_spec _ _). Qed.

  (** [r(k) + 2f(k) = f(k) + p] when [r(k) > h], and [r(k) = f(k)]
      otherwise. *)
  Lemma fold_term (x : Fin h) : (R x + 2 * (I x * F x) = F x + I x * p)%nat.
  Proof.
    unfold indicator, gauss_fold. destruct (dec (h < R x)%nat) as [b | nb].
    - apply fold_big_identity.
      exact (nat_add_sub_l_cancel (leq_lt (residue_lt_prime p (int_of_nat a) x)))^.
    - apply fold_small_identity.
  Qed.

  Lemma term_identity (x : Fin h)
    : (a * K x + 2 * (I x * F x) = p * ((a * K x) / p) + F x + I x * p)%nat.
  Proof. exact (add_identity _ _ _ _ _ _ (term_split x) (fold_term x)). Qed.

  (** * 3. The sum *)

  (** [aS + 2B = pT + S + μp]. *)
  Lemma sum_identity
    : (a * sum_fin h (fun x => K x) + 2 * sum_fin h (fun x => (I x * F x)%nat)
       = p * floor_sum p a + sum_fin h (fun x => K x) + gauss_count p (int_of_nat a) * p)%nat.
  Proof.
    pose proof (sum_fin_ext h _ _ term_identity) as E.
    rewrite (sum_fin_nat_plus h (fun x => (a * K x)%nat) (fun x => (2 * (I x * F x))%nat)),
      (sum_fin_nat_plus h (fun x => (p * ((a * K x) / p) + F x)%nat) (fun x => (I x * p)%nat)),
      (sum_fin_nat_plus h (fun x => (p * ((a * K x) / p))%nat) (fun x => F x)),
      !sum_fin_nat_mul_l, sum_fin_nat_mul_r in E.
    refine (E @ _). apply (ap (fun w => (w + _)%nat)). apply (ap (fun w => (_ + w)%nat)).
    destruct (fold_perm p hp (int_of_nat a) na) as [e ke].
    exact (sum_fin_ext h _ _ (fun x => (ke x)^) @ sum_fin_equiv h e (fun x => K x)).
  Qed.

  (** * 4. Eisenstein's lemma *)

  (** Eisenstein's lemma: for odd [a], [(a/p) = (−1)^T] with
      [T = Σ_{k=1}^{p/2} ⌊ak/p⌋]. *)
  Theorem eisenstein_lemma (ha : a = S (2 * (a / 2))%nat)
    : legendre p (int_of_nat a) = npow (- 1) (floor_sum p a).
  Proof.
    refine (gauss_lemma p hp (int_of_nat a) na @ _). symmetry. apply npow_neg_one_even_sum.
    exact (odd_identity_even a p _ _ _ _ ha (prime_succ_two_half p hp) sum_identity).
  Qed.

End Eisenstein.

(** Modulo [11]: [⌊7k/11⌋] for [k = 1, …, 5] sum to [7], and [7] is not
    a square modulo [11]. *)
Example eisenstein_7_mod_11
  : (floor_sum 11 7, legendre ((11%nat; isprime_11) : Prime) 7%int) = (7%nat, (- 1)%int)
  := idpath.
