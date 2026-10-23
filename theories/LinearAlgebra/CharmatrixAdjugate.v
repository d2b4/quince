(** The adjugate of the characteristic matrix, coefficient by
    coefficient. A determinant whose entries are polynomials of degree
    at most one has degree at most [n], each Leibniz term being a
    product of [n] of them; the entries of the adjugate of [x I − A]
    are such determinants, so they have degree at most [n]. Their
    coefficients at [k] form a matrix [Bₖ] over [R]. Multiplying by an
    entry [δ x − a] of [x I − A] shifts coefficients up and subtracts
    [a] times them, so comparing the coefficients of
    [(x I − A) adj (x I − A) = charpoly A · I] (section 11's Adjugate)
    gives [c₀ I = − A B₀] and [cₖ₊₁ I = Bₖ − A Bₖ₊₁], where [cₖ] are the
    coefficients of [charpoly A].

    Original over section 11's CharPoly, LinearFactors and Adjugate;
    Mathlib (commit 56a005855ea17e0b0958f73ec801ae140b0a1679) reaches
    the same identity through [matPolyEquiv] and [Matrix.mul_adjugate],
    [LinearAlgebra.Matrix.Charpoly.Basic], in its proof of
    [Matrix.aeval_self_charpoly]; this file compares coefficients by
    hand.

    Contents:
    1. Degrees of determinants of polynomials
    2. The coefficient matrices
    3. Comparing coefficients
    4. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: PermSum, Determinant, CharPoly, LinearFactors,
    Adjugate; Algebra SymmetricGroup, Sign, Module, FreeModule, Matrix,
    RingHom, Polynomial, PolyRing, PolyDegree, PolyRoots, CRingTactic;
    Combinatorics ListSum, FiniteSum, FiniteSumRing, SimpleGraph,
    FinSubsets; Hierarchy Operations, Notations, Monoid, Ring; HoTT
    Basics, Types, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing SimpleGraph FinSubsets.
From Quince.Algebra Require Import SymmetricGroup Sign Module FreeModule Matrix RingHom Polynomial
  PolyRing PolyDegree PolyRoots CRingTactic.
From Quince.LinearAlgebra Require Import PermSum Determinant CharPoly LinearFactors Adjugate.

Local Open Scope hierarchy_scope.

Section CharmatrixAdjugate.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Local Notation P := (poly (R := R)).

  #[local] Instance iscommutativemonoid_plus_charadj_P : IsCommutativeMonoid (A := P) plus zero
    := iscommutativemonoid_isabgroup.

  (** * 1. Degrees of determinants of polynomials *)

  Theorem deg_lt_det_linear {n : nat} (M : matrix (R := P) n n) (h : forall i j, deg_lt (M i j) 2)
    : deg_lt (det M) (S n).
  Proof.
    intro k. unfold det.
    refine (fsum_hom (fun F => pcoeff F (S n + k)) idpath (fun F G => pcoeff_plus F G _) _ @ _).
    refine (fsum_ext _ (fun _ => 0) _ @ fsum_zero). intro s.
    pose proof (deg_lt_prod_fin n _ (fun _ => 1%nat) (fun i => h i (s i))) as hp.
    change (deg_lt (prod_fin n (fun i => M i (s i))) (S (subset_size (fun _ : Fin n => true))))
      in hp.
    rewrite (subset_size_full n) in hp.
    unfold leibniz_term, sign_ring. destruct (sign s).
    - rewrite ring_neg_mult_l, monoid_unit_l. exact (deg_lt_neg _ _ hp k).
    - rewrite monoid_unit_l. exact (hp k).
  Qed.

  Lemma deg_lt_kronecker_poly (n : nat) (i j : Fin n) : deg_lt (kronecker (R := P) n i j) 2.
  Proof. unfold kronecker. destruct (dec_paths i j); intro k; reflexivity. Qed.

  Lemma deg_lt_charmatrix {n : nat} (A : matrix (R := R) n n) (i j : Fin n)
    : deg_lt (charmatrix A i j) 2.
  Proof.
    destruct (dec_paths i j) as [e | q].
    - destruct e. rewrite charmatrix_diag. exact (snd (ismonicdeg_linear_factor _)).
    - rewrite (charmatrix_off A i j q). exact (deg_lt_mono _ 1 1 (deg_lt_neg _ _ (deg_lt_const _))).
  Qed.

  Theorem deg_lt_adjugate_charmatrix {n : nat} (A : matrix (R := R) n n) (i j : Fin n)
    : deg_lt (adjugate (charmatrix A) i j) (S n).
  Proof.
    apply deg_lt_det_linear. intros k l. unfold update_row.
    destruct (dec_paths k j); [apply deg_lt_kronecker_poly | apply deg_lt_charmatrix].
  Qed.

  (** * 2. The coefficient matrices *)

  Definition adj_coeff {n : nat} (A : matrix (R := R) n n) (k : nat) : matrix (R := R) n n
    := fun i j => pcoeff (adjugate (charmatrix A) i j) k.

  Lemma adj_coeff_top {n : nat} (A : matrix (R := R) n n) : adj_coeff A (S n) = 0.
  Proof.
    funext i j. exact (deg_lt_pcoeff _ _ _ (deg_lt_adjugate_charmatrix A i j) (leq_refl _)).
  Qed.

  (** * 3. Comparing coefficients *)

  Lemma kronecker_poly (n : nat) (i j : Fin n)
    : kronecker (R := P) n i j = const (kronecker n i j).
  Proof.
    unfold kronecker. destruct (dec_paths i j); [reflexivity | exact (ringhom_zero const)^].
  Qed.

  Lemma charmatrix_mult {n : nat} (A : matrix (R := R) n n) (i l : Fin n) (Q : P)
    : charmatrix A i l * Q = scalar (kronecker (R := R) n i l) (shift Q) - scalar (A i l) Q.
  Proof.
    unfold charmatrix. rewrite kronecker_poly, ring_distr_r, ring_neg_mult_l.
    rewrite <- (sg_assoc (op := mult)), var_mult, !const_mult. reflexivity.
  Qed.

  Lemma pcoeff_charmatrix_mult_zero {n : nat} (A : matrix (R := R) n n) (i l : Fin n) (Q : P)
    : pcoeff (charmatrix A i l * Q) 0 = - (A i l * pcoeff Q 0).
  Proof.
    rewrite charmatrix_mult, pcoeff_plus, pcoeff_neg, !pcoeff_scalar, pcoeff_shift_zero.
    cring_paths.
  Qed.

  Lemma pcoeff_charmatrix_mult_succ {n : nat} (A : matrix (R := R) n n) (i l : Fin n) (Q : P)
    (k : nat)
    : pcoeff (charmatrix A i l * Q) (S k) = kronecker n i l * pcoeff Q k - A i l * pcoeff Q (S k).
  Proof.
    rewrite charmatrix_mult, pcoeff_plus, pcoeff_neg, !pcoeff_scalar, pcoeff_shift. reflexivity.
  Qed.

  (** The coefficient at [m] of an entry of [(x I − A) adj (x I − A)]. *)
  Lemma pcoeff_charmatrix_adjugate {n : nat} (A : matrix (R := R) n n) (i j : Fin n) (m : nat)
    : sum_fin n (fun l => pcoeff (charmatrix A i l * adjugate (charmatrix A) l j) m)
      = pcoeff (charpoly A) m * kronecker n i j.
  Proof.
    refine ((sum_fin_hom (fun F => pcoeff F m) idpath (fun F G => pcoeff_plus F G m) n _)^ @ _).
    pose proof (ap10 (ap10 (mul_adjugate (charmatrix A)) i) j) as e.
    change (sum_fin n (fun k => charmatrix A i k * adjugate (charmatrix A) k j)
            = charpoly A * kronecker (R := P) n i j) in e.
    refine (ap (fun F => pcoeff F m) (e @ ap (mult (charpoly A)) (kronecker_poly n i j)) @ _).
    refine (ap (fun F => pcoeff F m) (cring_mult_comm _ _ @ const_mult _ _) @ _).
    exact (pcoeff_scalar _ _ _ @ cring_mult_comm _ _).
  Qed.

  Theorem charpoly_coeff_zero_identity {n : nat} (A : matrix (R := R) n n)
    : scalar (pcoeff (charpoly A) 0) (identity_matrix n) = - matrix_mult A (adj_coeff A 0).
  Proof.
    funext i j. refine ((pcoeff_charmatrix_adjugate A i j 0)^ @ _).
    refine (sum_fin_ext n _ _ (fun l => pcoeff_charmatrix_mult_zero A i l _) @ _).
    exact (sum_fin_neg n _).
  Qed.

  Theorem charpoly_coeff_succ_identity {n : nat} (A : matrix (R := R) n n) (k : nat)
    : scalar (pcoeff (charpoly A) (S k)) (identity_matrix n)
      = adj_coeff A k - matrix_mult A (adj_coeff A (S k)).
  Proof.
    funext i j. refine ((pcoeff_charmatrix_adjugate A i j (S k))^ @ _).
    refine (sum_fin_ext n _ _ (fun l => pcoeff_charmatrix_mult_succ A i l _ k) @ _).
    refine ((sum_fin_minus n _ _)^ @ _).
    exact (ap (fun w => w - _) (ap10 (ap10 (matrix_mult_identity_l (adj_coeff A k)) i) j)).
  Qed.

End CharmatrixAdjugate.

(** * 4. Over the two-element field

    Over the two-element field [x I − A] for [A = [[1, 1], [1, 0]]] is
    [[x + 1, 1], [1, x]], whose adjugate [[x, 1], [1, x + 1]] has
    [B₁ = I]. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool
    iscommutativering_bool.

  Local Definition fib_matrix : matrix (R := Bool) 2 2
    := fun i j => match i, j with inr _, inr _ => false | _, _ => true end.

  Example adj_coeff_bool `{Funext}
    : (adj_coeff fib_matrix 1 fin_zero fin_zero, adj_coeff fib_matrix 1 fin_zero fin_last,
       adj_coeff fib_matrix 0 fin_last fin_last)
      = (true, false, true)
    := idpath.

End Bool.
