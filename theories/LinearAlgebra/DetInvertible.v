(** Determinants of triangular and of invertible matrices. A
    permutation of [Fin n] other than the identity moves some index
    down, since an injective map moving none down is the identity. So
    in the Leibniz sum of an upper triangular matrix every term but the
    identity's has a factor below the diagonal, and the determinant is
    the product of the diagonal; through the transpose the same holds
    for a lower triangular matrix. Over a field with decidable paths a
    matrix is invertible exactly when its determinant is non-zero. An
    inverse [B] gives [det A · det B = det 1 = 1]. Without one,
    elimination brings [A] by an invertible [E] to a form with a zero
    row, so [det E · det A = 0], and [det E] has an inverse. The
    decision computes.

    Original over section 11's Determinant, DetMult and Invertible; the
    statement shapes are Mathlib's [Matrix.det_of_upperTriangular],
    [Matrix.det_of_lowerTriangular], [Matrix.isUnit_iff_isUnit_det]
    and [Matrix.det_nonsing_inv].

    Contents:
    1. Permutations that move an index down
    2. Triangular matrices
    3. Invertibility and the determinant
    4. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: LinearMap, Echelon, ClearColumn, Elimination,
    BackSubstitution, Invertible, PermSum, Determinant, DetMult;
    Algebra SymmetricGroup, Sign, Matrix, MatrixRing; Combinatorics
    FiniteSum, FinInjective; Hierarchy Operations, Notations, Monoid,
    Ring, Field, DecField; HoTT Basics, Types, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field DecField.
From Quince.Combinatorics Require Import FiniteSum FinInjective.
From Quince.Algebra Require Import SymmetricGroup Sign Matrix MatrixRing.
From Quince.LinearAlgebra Require Import LinearMap Echelon ClearColumn Elimination
  BackSubstitution Invertible PermSum Determinant DetMult.

Local Open Scope hierarchy_scope.

(** * 1. Permutations that move an index down *)

Definition perm_moves_down `{Funext} {n : nat} (s : perm (Fin n)) (ne : s <> perm_id)
  : {i : Fin n & (fin_to_nat (s i) < fin_to_nat i)%nat}.
Proof.
  destruct (fin_forall_dec (fun i => (fin_to_nat i <= fin_to_nat (s i))%nat) (fun i => _))
    as [a | [i q]].
  - elim (ne (path_perm (g := perm_id) (fin_injective_ge_id s (fun x y p => equiv_inj s p) a))).
  - exact (i; fst lt_iff_not_geq q).
Defined. (* data: its value is computed with *)

(** The transposition of the two places of [Fin 2] moves the second down. *)
Example perm_moves_down_swap `{Funext} (ne : swap (fin_zero : Fin 2) fin_last <> perm_id)
  : fin_to_nat (perm_moves_down _ ne).1 = 1%nat
  := idpath.

(** * 2. Triangular matrices *)

Section Triangular.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  #[local] Instance iscommutativemonoid_plus_detinv : IsCommutativeMonoid (A := R) plus zero
    := iscommutativemonoid_isabgroup.

  Theorem det_upper_triangular {n : nat} (U : matrix (R := R) n n)
    (u : forall i j : Fin n, (fin_to_nat j < fin_to_nat i)%nat -> U i j = 0)
    : det U = prod_fin n (fun i => U i i).
  Proof.
    unfold det. refine (fsum_single _ perm_id _ @ _).
    - intros s ne. unfold leibniz_term. destruct (perm_moves_down s ne) as [i q].
      exact (ap (mult _) (prod_fin_zero n _ i (u i (s i) q)) @ ring_mult_0_r _).
    - unfold leibniz_term, sign_ring. rewrite sign_id. exact (monoid_unit_l (op := mult) _).
  Qed.

  Corollary det_lower_triangular {n : nat} (L : matrix (R := R) n n)
    (l : forall i j : Fin n, (fin_to_nat i < fin_to_nat j)%nat -> L i j = 0)
    : det L = prod_fin n (fun i => L i i).
  Proof. exact ((det_transpose L)^ @ det_upper_triangular _ (fun i j q => l j i q)). Qed.

  Lemma det_right_inverse {n : nat} (A B : matrix (R := R) n n)
    (e : matrix_mult A B = identity_matrix n) : det A * det B = 1.
  Proof. exact ((det_mult A B)^ @ ap det e @ det_identity n). Qed.

End Triangular.

(** * 3. Invertibility and the determinant *)

Section Invertibility.

  Context `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}.

  Lemma det_right_inverse_nonzero {n : nat} (A B : matrix (R := F) n n)
    (e : matrix_mult A B = identity_matrix n) : det A <> 0.
  Proof.
    intro z. apply decfield_nontrivial.
    exact ((det_right_inverse A B e)^ @ ap (fun w => w * det B) z @ ring_mult_0_l _).
  Qed.

  Definition det_zero_or_invertible {n : nat} (A : matrix (R := F) n n)
    : (det A = 0) + {B : matrix n n & matrix_inverse A B}.
  Proof.
    destruct (elimination_pivoted A) as [E [[E' e] [p hp]]].
    destruct (leq_dichotomy n p) as [h | h].
    - right. refine (matrix_mult (matrix_of_hom (back_sub (matrix_mult E A))) E; _).
      destruct (pivoted_full_upper (matrix_mult E A) p h) as [u d].
      refine (transport (fun X => matrix_inverse X _) _
                (matrix_inverse_mult _ _ E' E (upper_triangular_inverse _ u d) (snd e, fst e))).
      exact (matrix_mult_assoc _ _ _ @ ap (fun X => matrix_mult X A) (snd e)
               @ matrix_mult_identity_l A).
    - left.
      assert (z : det (matrix_mult E A) = 0).
      { exact (det_zero_row _ (fin_of_nat p h)
                 (pivoted_zero _ (transport (fun t => (p <= t)%nat) (fin_of_nat_to_nat p h)^
                                    (leq_refl p)))). }
      refine ((monoid_unit_l (op := mult) _)^ @ _).
      refine (ap (fun w => w * det A) (det_right_inverse E' E (snd e))^ @ _).
      refine ((sg_assoc (op := mult) _ _ _)^ @ _).
      exact (ap (mult _) ((det_mult E A)^ @ z) @ ring_mult_0_r _).
  Defined. (* data: its value is computed with *)

  Theorem invertible_iff_det_nonzero {n : nat} (A : matrix (R := F) n n)
    : {B : matrix n n & matrix_inverse A B} <-> det A <> 0.
  Proof.
    split.
    - intros [B b]. exact (det_right_inverse_nonzero A B (fst b)).
    - intro d. destruct (det_zero_or_invertible A) as [z | i]; [elim (d z) | exact i].
  Qed.

  Theorem det_matrix_inverse {n : nat} (A B : matrix (R := F) n n) (b : matrix_inverse A B)
    : det B = 1 / det A.
  Proof.
    exact (decfield_div_unique _ _ _ (det_right_inverse_nonzero A B (fst b))
             (det_right_inverse A B (fst b))).
  Qed.

End Invertibility.

(** * 4. Over the two-element field

    The matrix of ones has determinant [0] and no inverse; the decision
    finds an inverse for [[1, 1], [0, 1]], whose determinant is the
    product of its diagonal. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool inv_bool
    isdecfield_bool.

  Example det_zero_or_invertible_ones `{Funext}
    : match det_zero_or_invertible (fun (_ _ : Fin 2) => true) with
      | inl _ => true | inr _ => false end = true
    := idpath.

  Example det_zero_or_invertible_unipotent `{Funext}
    : match det_zero_or_invertible unipotent_bool with
      | inl _ => false | inr s => s.1 (inl (inr tt)) (inr tt) end = true
    := idpath.

  Example det_upper_triangular_unipotent `{Funext}
    : det unipotent_bool = prod_fin 2 (fun i => unipotent_bool i i)
    := idpath.

End Bool.
