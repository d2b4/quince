(** The characteristic polynomial of a square matrix over a
    commutative ring [R]: the characteristic matrix [x I − A] has
    entries in the commutative ring of polynomials over [R], and
    [charpoly A] is its determinant. Evaluation at [t] is a ring
    homomorphism, so it passes through the determinant
    (section 11's DetMap) and [charpoly A] at [t] is [det (t I − A)];
    at [0] this is [det (− A) = (− 1)ⁿ det A], the constant
    coefficient. The characteristic matrix of the transpose is the
    transpose of the characteristic matrix, so the two have one
    characteristic polynomial. The characteristic matrix of an upper
    triangular matrix is upper triangular, so its characteristic
    polynomial is the product of the linear factors [x − Uᵢᵢ].

    Original over section 11's Determinant, DetMap and DetInvertible
    and section 9's polynomials; the statement shapes are Mathlib's
    [Matrix.charmatrix], [Matrix.charpoly], [Matrix.eval_charpoly],
    [Matrix.charpoly_transpose], [Matrix.charpoly_of_isUpperTriangular]
    and [Matrix.det_eq_sign_charpoly_coeff] (Mathlib, commit
    56a005855ea17e0b0958f73ec801ae140b0a1679,
    [LinearAlgebra.Matrix.Charpoly.Basic] and [Coeff]).

    Contents:
    1. The characteristic polynomial
    2. Evaluation and the constant coefficient
    3. The transpose
    4. Triangular matrices
    5. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: PermSum, Determinant, DetMap, DetInvertible; Algebra
    RingHom, FreeModule, Matrix, MatrixTranspose, CRingTactic,
    Polynomial, PolyRing, PolyEval, PolyRoots; Hierarchy Operations,
    Notations, Monoid, Ring, Power; HoTT Basics, Types, Spaces.Nat,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power.
From Quince.Algebra Require Import RingHom FreeModule Matrix MatrixTranspose CRingTactic
  Polynomial PolyRing PolyEval PolyRoots.
From Quince.LinearAlgebra Require Import PermSum Determinant DetMap DetInvertible.

Local Open Scope hierarchy_scope.

Section CharPoly.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Local Notation P := (poly (R := R)).

  (** * 1. The characteristic polynomial *)

  Definition charmatrix {n : nat} (A : matrix (R := R) n n) : matrix (R := P) n n
    := fun i j => kronecker n i j * var - const (A i j).

  Definition charpoly {n : nat} (A : matrix (R := R) n n) : P := det (charmatrix A).

  Example charmatrix_at {n : nat} (A : matrix (R := R) n n) (i j : Fin n)
    : charmatrix A i j = kronecker n i j * var - const (A i j)
    := idpath.

  Lemma charmatrix_diag {n : nat} (A : matrix (R := R) n n) (i : Fin n)
    : charmatrix A i i = linear_factor (A i i).
  Proof.
    unfold charmatrix. rewrite kronecker_refl. refine (ap (fun w => w - _) (monoid_unit_l _) @ _).
    apply poly_path. intros [| [| k]]; rewrite pcoeff_plus, pcoeff_neg; simpl; cring_paths.
  Qed.

  Lemma charmatrix_off {n : nat} (A : matrix (R := R) n n) (i j : Fin n) (q : i <> j)
    : charmatrix A i j = - const (A i j).
  Proof.
    unfold charmatrix. rewrite (kronecker_neq n i j q). exact (ap (fun w => w - _) (ring_mult_0_l _)
                                                          @ monoid_unit_l _).
  Qed.

  (** * 2. Evaluation and the constant coefficient *)

  Lemma eval_kronecker (n : nat) (i j : Fin n) (t : R)
    : eval (kronecker (R := P) n i j) t = kronecker n i j.
  Proof.
    unfold kronecker. destruct (dec_paths i j).
    - exact (ringhom_one (peval idmap t)).
    - exact (ringhom_zero (peval idmap t)).
  Qed.

  Theorem eval_charpoly {n : nat} (A : matrix (R := R) n n) (t : R)
    : eval (charpoly A) t = det (fun i j => kronecker n i j * t - A i j).
  Proof.
    unfold charpoly. refine (det_map (fun F => eval F t) (charmatrix A) @ _).
    apply ap. funext i j. unfold charmatrix.
    rewrite eval_plus, eval_mult, eval_kronecker, eval_var.
    exact (ap (plus _) (ringhom_neg (peval idmap t) _ @ ap neg (eval_const _ _))).
  Qed.

  Theorem charpoly_coeff_zero {n : nat} (A : matrix (R := R) n n)
    : pcoeff (charpoly A) 0 = npow (- 1) n * det A.
  Proof.
    refine (pcoeff_zero_eval _ @ eval_charpoly A 0 @ _ @ det_neg A).
    apply ap. funext i j. refine (ap (fun w => w - _) (ring_mult_0_r _) @ monoid_unit_l _).
  Qed.

  (** * 3. The transpose *)

  Theorem charpoly_transpose {n : nat} (A : matrix (R := R) n n)
    : charpoly (fun i j => A j i) = charpoly A.
  Proof.
    unfold charpoly. refine (_ @ det_transpose (charmatrix A)). apply ap.
    funext i j. unfold charmatrix. exact (ap (fun w => w * _ - _) (kronecker_symm n i j)).
  Qed.

  (** * 4. Triangular matrices *)

  Theorem charpoly_upper_triangular {n : nat} (U : matrix (R := R) n n)
    (u : forall i j : Fin n, (fin_to_nat j < fin_to_nat i)%nat -> U i j = 0)
    : charpoly U = prod_fin n (fun i => linear_factor (U i i)).
  Proof.
    unfold charpoly. refine (det_upper_triangular _ _ @ prod_fin_ext n _ _ (charmatrix_diag U)).
    intros i j q. refine (charmatrix_off U i j _ @ _).
    - intro e. destruct e. exact (lt_irrefl _ q).
    - rewrite (u i j q). refine (ap neg (ringhom_zero const) @ _). cring_paths.
  Qed.

End CharPoly.

(** * 5. Over the two-element field

    The characteristic polynomial computes: [[1, 1], [1, 0]] over the
    two-element field has [x² + x + 1], since [x² − x − 1] is that
    modulo two. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool
    iscommutativering_bool.

  Local Definition fib_matrix : matrix (R := Bool) 2 2
    := fun i j => match i, j with inr _, inr _ => false | _, _ => true end.

  Example charpoly_bool `{Funext}
    : (pcoeff (charpoly fib_matrix) 0, pcoeff (charpoly fib_matrix) 1,
       pcoeff (charpoly fib_matrix) 2, pcoeff (charpoly fib_matrix) 3)
      = (true, true, true, false)
    := idpath.

End Bool.
