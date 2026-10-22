(** The ring and order laws of finite sums. In a ring a constant factor
    comes out of a sum on either side, a sum of negatives is the negative
    of the sum, a difference of sums is the sum of the differences, and
    a sum of a constant is the constant times the number of terms
    ([of_nat]; the commutative-monoid form, with [npow], is
    [FiniteSum]'s [sum_fin_const_npow]). In an ordered ring sums are monotone, a sum of non-negative terms is
    non-negative, bounds each of its terms, and is zero only when each
    term is. Each holds for [sum_fin]
    by induction on the length, and for [fsum] at an enumeration.

    Original; the statement shapes are Mathlib's [Finset.mul_sum],
    [Finset.sum_mul], [Finset.sum_neg_distrib], [Finset.sum_sub_distrib],
    [Finset.sum_const],
    [Finset.sum_le_sum], [Finset.sum_nonneg],
    [Finset.single_le_sum] and [Finset.sum_eq_zero_iff_of_nonneg].

    Contents:
    1. Sums over [Fin n]
    2. Sums over a finite type
    3. Order laws

    Layer: Combinatorics.
    Dependencies: ListSum, FiniteSum; Hierarchy Operations, Notations,
    Orders, Monoid, Ring, OrderedRing, OrderedSquares; HoTT Basics, Types, Truncations,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Group Ring OrderedRing
  OrderedSquares.
From Quince.Combinatorics Require Import ListSum FiniteSum.
Local Open Scope hierarchy_scope.

#[local] Instance iscommutativemonoid_plus_finitesumring {A : Type} `{IsRing A}
  : IsCommutativeMonoid (A := A) plus zero
  := iscommutativemonoid_isabgroup.

Section FiniteSumRing.

  Context {A : Type} `{IsRing A}.

  (** * 1. Sums over [Fin n] *)

  Lemma sum_fin_mult_l (c : A) (n : nat) (u : Fin n -> A)
    : c * sum_fin n u = sum_fin n (fun k => c * u k).
  Proof.
    induction n as [| n IH].
    - exact (ring_mult_0_r c).
    - exact (ring_distr_l _ _ _ @ ap (fun w => w + _) (IH _)).
  Qed.

  Lemma sum_fin_mult_r (c : A) (n : nat) (u : Fin n -> A)
    : sum_fin n u * c = sum_fin n (fun k => u k * c).
  Proof.
    induction n as [| n IH].
    - exact (ring_mult_0_l c).
    - exact (ring_distr_r _ _ _ @ ap (fun w => w + _) (IH _)).
  Qed.

  Lemma sum_fin_neg (n : nat) (f : Fin n -> A)
    : sum_fin n (fun k => - f k) = - sum_fin n f.
  Proof.
    induction n as [| n IH].
    - exact (group_inv_unit (op := plus))^.
    - refine (ap (fun w => w + _) (IH _) @ abgroup_comm (op := plus) _ _ @ _).
      exact (group_inv_op (op := plus) _ _)^.
  Qed.

  Lemma sum_fin_minus (n : nat) (a b : Fin n -> A)
    : sum_fin n a - sum_fin n b = sum_fin n (fun i => a i - b i).
  Proof. exact (ap (plus _) (sum_fin_neg n b)^ @ (sum_fin_plus n a _)^). Qed.

  Lemma sum_fin_const (c : A) (n : nat) : sum_fin n (fun _ => c) = of_nat n * c.
  Proof.
    induction n as [| n IH].
    - exact (ring_mult_0_l c)^.
    - refine (ap (fun w => w + c) IH @ _ @ (ring_distr_r _ _ _)^).
      exact (abgroup_comm (op := plus) _ _ @ ap (fun w => w + _) (monoid_unit_l (op := mult) c)^).
  Qed.

  (** * 2. Sums over a finite type *)

  Lemma fsum_mult_l {X : Type} `{Finite X} (c : A) (f : X -> A)
    : c * fsum f = fsum (fun x => c * f x).
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    exact (ap (mult c) (fsum_enum _ e f) @ sum_fin_mult_l c _ _ @ (fsum_enum _ e _)^).
  Qed.

  Lemma fsum_mult_r {X : Type} `{Finite X} (f : X -> A) (c : A)
    : fsum f * c = fsum (fun x => f x * c).
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    exact (ap (fun w => w * c) (fsum_enum _ e f) @ sum_fin_mult_r c _ _ @ (fsum_enum _ e _)^).
  Qed.

  Lemma fsum_neg {X : Type} `{Finite X} (f : X -> A) : fsum (fun x => - f x) = - fsum f.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    exact (fsum_enum _ e _ @ sum_fin_neg _ _ @ ap neg (fsum_enum _ e f)^).
  Qed.

  Lemma fsum_const {X : Type} `{Finite X} (c : A) : fsum (fun _ : X => c) = of_nat (fcard X) * c.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    exact (fsum_enum _ e _ @ sum_fin_const c _).
  Qed.

End FiniteSumRing.

(** * 3. Order laws *)

Section FiniteSumOrder.

  Context {A : Type} `{IsOrderedRing A}.

  Lemma sum_fin_le (n : nat) (f g : Fin n -> A) (h : forall k, f k ≤ g k)
    : sum_fin n f ≤ sum_fin n g.
  Proof.
    induction n as [| n IH].
    - exact (reflexivity 0).
    - exact (ordered_ring_plus_le _ _ _ _ (IH _ _ (fun k => h (inl k))) (h (inr tt))).
  Qed.

  Lemma sum_fin_nonneg (n : nat) (f : Fin n -> A) (h : forall i, 0 ≤ f i) : 0 ≤ sum_fin n f.
  Proof.
    induction n as [| n IH].
    - exact (reflexivity 0).
    - exact (ordered_ring_plus_nonneg _ _ (IH _ (fun i => h (inl i))) (h (inr tt))).
  Qed.

  Lemma sum_fin_term_le (n : nat) (f : Fin n -> A) (h : forall i, 0 ≤ f i) (j : Fin n)
    : f j ≤ sum_fin n f.
  Proof.
    induction n as [| n IH]; [destruct j |].
    destruct j as [j | []].
    - refine (transport (fun w => w ≤ _) (monoid_unit_r (op := plus) _) _).
      exact (ordered_ring_plus_le _ _ _ _ (IH _ (fun i => h (inl i)) j) (h (inr tt))).
    - refine (transport (fun w => w ≤ _) (monoid_unit_l (op := plus) _) _).
      exact (ordered_ring_plus_le _ _ _ _ (sum_fin_nonneg n _ (fun i => h (inl i)))
               (reflexivity _)).
  Qed.

  Lemma sum_fin_nonneg_zero (n : nat) (f : Fin n -> A) (h : forall i, 0 ≤ f i)
    (e : sum_fin n f = 0) (i : Fin n) : f i = 0.
  Proof.
    induction n as [| n IH]; [destruct i |].
    pose proof (sum_fin_nonneg n _ (fun j => h (inl j))) as hs.
    destruct i as [j | []].
    - exact (IH _ (fun j => h (inl j)) (nonneg_plus_zero_l _ _ hs (h (inr tt)) e) j).
    - exact (nonneg_plus_zero_r _ _ hs (h (inr tt)) e).
  Qed.

  Lemma fsum_le {X : Type} `{Finite X} (f g : X -> A) (h : forall x, f x ≤ g x)
    : fsum f ≤ fsum g.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    rewrite (fsum_enum _ e f), (fsum_enum _ e g). exact (sum_fin_le _ _ _ (fun k => h _)).
  Qed.

  Lemma fsum_nonneg {X : Type} `{Finite X} (f : X -> A) (h : forall x, 0 ≤ f x) : 0 ≤ fsum f.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    rewrite (fsum_enum _ e f). exact (sum_fin_nonneg _ _ (fun k => h _)).
  Qed.

  Lemma fsum_term_le {X : Type} `{Finite X} (f : X -> A) (h : forall x, 0 ≤ f x) (y : X)
    : f y ≤ fsum f.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    rewrite (fsum_enum _ e f). unfold sum_along.
    refine (transport (fun w => f w ≤ _) (eissect e y) _).
    exact (sum_fin_term_le _ (fun k => f (e^-1 k)) (fun k => h _) (e y)).
  Qed.

  Lemma fsum_nonneg_zero {X : Type} `{Finite X} (f : X -> A) (h : forall x, 0 ≤ f x)
    (z : fsum f = 0) (y : X) : f y = 0.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    rewrite (fsum_enum _ e f) in z. unfold sum_along in z.
    refine (ap f (eissect e y)^ @ _).
    exact (sum_fin_nonneg_zero _ (fun k => f (e^-1 k)) (fun k => h _) z (e y)).
  Qed.

End FiniteSumOrder.
