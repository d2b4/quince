(** Finite products of polynomials and of linear factors. If each
    factor [Fₖ] of a product over [Fin n] has degree at most [eₖ], the
    product has degree at most [Σ eₖ]. Multiplying by the linear
    factor [x − a] shifts the coefficients up by one and subtracts [a]
    times them, so the product [Π (x − aᵢ)] of [n] linear factors is
    monic of degree [n] and, for [n ≥ 1], its coefficient at [n − 1]
    is [− Σ aᵢ].

    Original over section 9's polynomials; the statement shapes are
    Mathlib's [Polynomial.natDegree_prod_le], [Polynomial.monic_prod_of_monic]
    and [Polynomial.prod_X_sub_C_coeff_card_pred] (Mathlib, commit
    56a005855ea17e0b0958f73ec801ae140b0a1679,
    [Algebra.Polynomial.BigOperators]).

    Contents:
    1. Degree bounds of products
    2. Multiplying by a linear factor
    3. Products of linear factors

    Layer: LinearAlgebra.
    Dependencies: PermSum; Algebra CRingTactic, Module, Polynomial, PolyRing,
    PolyDegree, PolyRoots; Combinatorics ListSum; Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Spaces.Nat,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import CRingTactic Module Polynomial PolyRing PolyDegree PolyRoots.
From Quince.LinearAlgebra Require Import PermSum.

Local Open Scope hierarchy_scope.

#[local] Instance plus_nat_linear_factors : Plus nat := nat_add.
#[local] Instance zero_nat_linear_factors : Zero nat := O.

Section LinearFactors.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Local Notation P := (poly (R := R)).

  (** * 1. Degree bounds of products *)

  Theorem deg_lt_prod_fin (n : nat) (F : Fin n -> P) (e : Fin n -> nat)
    (h : forall k, deg_lt (F k) (S (e k))) : deg_lt (prod_fin n F) (S (sum_fin n e)).
  Proof.
    induction n as [| n IH].
    - exact (snd ismonicdeg_one).
    - exact (snd (pcoeff_mult_top _ _ _ _ (IH (fun k => F (inl k)) (fun k => e (inl k))
                                              (fun k => h (inl k))) (h (inr tt)))).
  Qed.

  (** * 2. Multiplying by a linear factor *)

  Lemma mult_linear_factor (F : P) (a : R)
    : F * linear_factor a = scalar (- a) F + shift F.
  Proof.
    refine (cring_mult_comm _ _ @ _). unfold linear_factor. rewrite horner_var.
    rewrite ring_distr_r, const_mult. apply ap.
    exact (ap (fun w => w * F) (monoid_unit_r var) @ var_mult F).
  Qed.

  Lemma pcoeff_mult_linear_factor_zero (F : P) (a : R)
    : pcoeff (F * linear_factor a) 0 = - a * pcoeff F 0.
  Proof.
    rewrite mult_linear_factor, pcoeff_plus, pcoeff_scalar, pcoeff_shift_zero.
    exact (monoid_unit_r _).
  Qed.

  Lemma pcoeff_mult_linear_factor_succ (F : P) (a : R) (k : nat)
    : pcoeff (F * linear_factor a) (S k) = pcoeff F k - a * pcoeff F (S k).
  Proof.
    rewrite mult_linear_factor, pcoeff_plus, pcoeff_scalar, pcoeff_shift. cring_paths.
  Qed.

  (** * 3. Products of linear factors *)

  Theorem ismonicdeg_prod_linear_factor (n : nat) (a : Fin n -> R)
    : IsMonicDeg (prod_fin n (fun i => linear_factor (a i))) n.
  Proof.
    induction n as [| n IH]; [exact ismonicdeg_one |].
    destruct (IH (fun k => a (inl k))) as [top bound]. split.
    - change (pcoeff (prod_fin n (fun k => linear_factor (a (inl k))) * linear_factor (a (inr tt)))
                (S n) = 1).
      rewrite pcoeff_mult_linear_factor_succ, top.
      rewrite <- (nat_add_zero_r (S n)), bound. cring_paths.
    - intro k.
      change (pcoeff (prod_fin n (fun k => linear_factor (a (inl k))) * linear_factor (a (inr tt)))
                (S (S n + k)) = 0).
      rewrite pcoeff_mult_linear_factor_succ, bound, <- nat_add_succ_r, bound. cring_paths.
  Qed.

  Theorem pcoeff_prod_linear_factor_next (d : nat) (a : Fin (S d) -> R)
    : pcoeff (prod_fin (S d) (fun i => linear_factor (a i))) d = - sum_fin (S d) a.
  Proof.
    induction d as [| d IH].
    - change (pcoeff (1 * linear_factor (a (inr tt))) 0 = - (0 + a (inr tt))).
      rewrite pcoeff_mult_linear_factor_zero. change (- a (inr tt) * 1 = - (0 + a (inr tt))).
      cring_paths.
    - change (pcoeff (prod_fin (S d) (fun k => linear_factor (a (inl k)))
                      * linear_factor (a (inr tt))) (S d)
              = - (sum_fin (S d) (fun k => a (inl k)) + a (inr tt))).
      rewrite pcoeff_mult_linear_factor_succ, IH,
        (fst (ismonicdeg_prod_linear_factor (S d) (fun k => a (inl k)))).
      cring_paths.
  Qed.

End LinearFactors.
