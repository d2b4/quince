(** Gauss's lemma. Let [p] be an odd prime, [h = p/2], and let [p] not
    divide [a]. Multiply the congruences [ak ≡ ±f(k)] of [GaussFold]
    over [k = 1, …, h]: the left side is [aʰ · h!], and since the fold
    [f] permutes [1, …, h] the right side is [(−1)^μ · h!]. The factor
    [h!] is not zero modulo [p], so [aʰ ≡ (−1)^μ], and by Euler's
    criterion ([LegendreEuler]) [(a/p) = (−1)^μ].

    Original. The statement is Mathlib's [ZMod.gauss_lemma]
    (NumberTheory.LegendreSymbol.GaussEisensteinLemmas, read at
    [56a00585]); the product argument is Gauss's; nothing is copied.

    Contents:
    1. Products over [Fin n]
    2. Gauss's lemma

    Layer: NumberTheory.
    Dependencies: GaussFold, Legendre, LegendreEuler, IntMod,
    IntModField, Euler, WilsonResidues; Combinatorics Counting, ListSum,
    FiniteSum, FinSumPermute; Algebra IdealGenerated, CRingTactic;
    Numbers Nat, Int; Hierarchy Operations, Notations, Monoid, Ring,
    Field, Power; HoTT Basics, Types, Spaces.Nat, Spaces.Int,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Nat.Division Spaces.Int
  Spaces.Finite.Fin Spaces.Finite.FinNat.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field Power.
From Quince.Combinatorics Require Import Counting ListSum FiniteSum FinSumPermute.
From Quince.Numbers Require Import Nat Int.
From Quince.Algebra Require Import IdealGenerated CRingTactic.
From Quince.NumberTheory Require Import IntMod IntModField Euler WilsonResidues Legendre
  LegendreEuler GaussFold.

Local Open Scope hierarchy_scope.

Section Gauss.
  Context `{Funext} (p : Prime) (hp : nat_of_prime p <> 2%nat).

  Local Notation P := (int_of_nat (nat_of_prime p)).
  Local Notation h := (nat_of_prime p / 2)%nat.
  Local Notation cls k := (zmod_class P (int_of_nat k)).
  Local Notation K x := (S (fin_to_nat x)).
  Local Notation prod n f := (@sum_fin (zmod P) mult one n f).

  Local Instance iscommutativemonoid_mult_zmod : IsCommutativeMonoid (A := zmod P) mult one
    := iscommutativemonoid_mult_iscommutativering.

  (** * 1. Products over [Fin n] *)

  Lemma prod_npow_sum (c : zmod P) (n : nat) (g : Fin n -> nat)
    : prod n (fun x => npow c (g x)) = npow c (sum_fin n g).
  Proof.
    induction n as [| n IH]. 1: reflexivity.
    exact (ap (fun w => w * _) (IH _) @ (npow_add c _ _)^).
  Qed.

  Lemma prod_nonzero (n : nat) (g : Fin n -> zmod P) (hg : forall x, g x <> 0) : prod n g <> 0.
  Proof.
    induction n as [| n IH]. 1: exact (zmod_nontrivial p).
    intro z. destruct (decfield_zero_product_dec _ _ z) as [z1 | z2].
    - exact (IH _ (fun x => hg (inl x)) z1).
    - exact (hg _ z2).
  Qed.

  Lemma zmod_mult_cancel_r (x y c : zmod P) (nc : c <> 0) (e : x * c = y * c) : x = y.
  Proof.
    assert (z : (x - y) * c = 0).
    { refine (_ @ ap (fun w => w - y * c) e @ group_inv_r (op := plus) _). cring_paths. }
    destruct (decfield_zero_product_dec _ _ z) as [z1 | z2]. 2: elim (nc z2).
    refine ((_ : x = (x - y) + y) @ ap (fun w => w + y) z1 @ monoid_unit_l _). cring_paths.
  Qed.

  (** * 2. Gauss's lemma *)

  Context (a : Int) (na : ~ multiples_of P a).

  (** [aʰ ≡ (−1)^μ] modulo [p]. *)
  Lemma gauss_product : npow (zmod_class P a) h = npow (- one) (gauss_count p a).
  Proof.
    destruct (fold_perm p hp a na) as [e he].
    apply (zmod_mult_cancel_r _ _ (prod h (fun x => cls (K x)))).
    1: exact (prod_nonzero h _ (fun x => zmod_class_nonzero p _ _ (lt_half_prime p hp _
                                                 (is_bounded_fin_to_nat x)))).
    refine (ap (fun w => w * _) (sum_fin_const_npow (A := zmod P) h (zmod_class P a))^ @ _).
    refine ((@sum_fin_plus (zmod P) mult one _ h (fun _ => zmod_class P a)
               (fun x => cls (K x)))^ @ _).
    refine (@sum_fin_ext (zmod P) mult one h _ _ (class_fold p a) @ _).
    refine (@sum_fin_plus (zmod P) mult one _ h
              (fun x => npow (- one) (indicator (fun y : Fin h =>
                                                   (h < gauss_residue p a (K y))%nat) x))
              (fun x => cls (gauss_fold p a (K x))) @ _).
    refine (ap011 mult (prod_npow_sum (- one) h _) _).
    refine (@sum_fin_ext (zmod P) mult one h _ (fun x => cls (K (e x)))
              (fun x => ap (fun k => cls k) (he x)^) @ _).
    exact (@sum_fin_equiv (zmod P) mult one _ h e (fun x => cls (K x))).
  Qed.

  (** Gauss's lemma: [(a/p) = (−1)^μ]. *)
  Theorem gauss_lemma : legendre p a = npow (- 1) (gauss_count p a).
  Proof.
    apply (sign_class_inj p hp); [apply issign_legendre | apply issign_npow_neg_one |].
    exact (legendre_euler p hp a @ gauss_product @ (zmod_class_npow P (- 1) _)^).
  Qed.

End Gauss.

(** Modulo [11]: [5·1, …, 5·5] leave [5, 10, 4, 9, 3], two above [5],
    and [5 ≡ 4²] is a square. *)
Example gauss_lemma_5_mod_11
  : (gauss_count ((11%nat; isprime_11) : Prime) 5%int,
     legendre ((11%nat; isprime_11) : Prime) 5%int) = (2%nat, 1%int) := idpath.
