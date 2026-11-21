(** The transpose, the trace and diagonal matrices. The transpose of
    an [m × n] matrix exchanges rows and columns; transposing twice,
    and transposing sums, negatives, scalars and the zero matrix, are
    the identity on the nose, while the identity matrix is its own
    transpose because the Kronecker delta is symmetric. Over a
    commutative ring the transpose of a product is the product of the
    transposes in the other order. The trace of a square matrix sums
    its diagonal; it is additive, commutes with scalars and the
    transpose, and over a commutative ring the trace of [A B] equals
    that of [B A]. A vector gives the diagonal matrix with it on the
    diagonal; diagonal matrices add and multiply entrywise.

    Re-proved from Coq-HoTT Algebra.Rings.Matrix
    ([matrix_transpose], [matrix_transpose_transpose],
    [matrix_transpose_plus], [matrix_transpose_lact],
    [matrix_transpose_negate], [matrix_transpose_zero],
    [matrix_transpose_mult_comm], [matrix_transpose_identity],
    [matrix_trace], [matrix_trace_plus], [matrix_trace_lact],
    [matrix_trace_mult], [trace_transpose], [matrix_diag],
    [matrix_diag_plus], [matrix_diag_mult], [matrix_transpose_diag];
    the module names no author)
    onto the Quince tower, over the matrices of [Matrix]. The transpose
    of a product is upstream's commutative case
    [matrix_transpose_mult_comm]; its [matrix_transpose_mult], over any
    ring with the product of the opposite ring, is left out, as are the
    predicate [IsDiagonal] and the ring of diagonal matrices, the
    triangular, symmetric and skew-symmetric matrices, and minors.

    Contents:
    1. The transpose
    2. The trace
    3. Diagonal matrices

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Rings.Matrix; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 1049 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import GroupHom IntPower PairSums Module FreeModule Matrix.

Local Open Scope hierarchy_scope.

Section Transpose.

  Context {R : Type} `{IsRing R}.

  (** * 1. The transpose *)

  Definition matrix_transpose {m n : nat} (A : matrix (R := R) m n) : matrix (R := R) n m
    := fun i j => A j i.

  Example matrix_transpose_at {m n : nat} (A : matrix (R := R) m n) (i : Fin n) (j : Fin m)
    : matrix_transpose A i j = A j i := idpath.

  Definition matrix_transpose_transpose {m n : nat} (A : matrix (R := R) m n)
    : matrix_transpose (matrix_transpose A) = A := idpath.

  Definition matrix_transpose_plus {m n : nat} (A B : matrix (R := R) m n)
    : matrix_transpose (A + B) = matrix_transpose A + matrix_transpose B := idpath.

  Definition matrix_transpose_neg {m n : nat} (A : matrix (R := R) m n)
    : matrix_transpose (- A) = - matrix_transpose A := idpath.

  Definition matrix_transpose_scalar {m n : nat} (r : R) (A : matrix (R := R) m n)
    : matrix_transpose (scalar r A) = scalar r (matrix_transpose A) := idpath.

  Definition matrix_transpose_zero {m n : nat}
    : matrix_transpose (0 : matrix (R := R) m n) = 0 := idpath.

  Lemma kronecker_symm (n : nat) (i j : Fin n) : kronecker (R := R) n i j = kronecker n j i.
  Proof.
    unfold kronecker. destruct (dec_paths i j) as [p | q], (dec_paths j i) as [p' | q'].
    - reflexivity.
    - destruct (q' p^).
    - destruct (q p'^).
    - reflexivity.
  Qed.

  Theorem matrix_transpose_identity `{Funext} (n : nat)
    : matrix_transpose (identity_matrix (R := R) n) = identity_matrix n.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j. exact (kronecker_symm n j i).
  Qed.

  (** * 2. The trace *)

  Definition matrix_trace {n : nat} (A : matrix (R := R) n n) : R := sum_fin n (fun i => A i i).

  Example matrix_trace_at {n : nat} (A : matrix (R := R) n n)
    : matrix_trace A = sum_fin n (fun i => A i i)
    := idpath.

  Lemma matrix_trace_plus {n : nat} (A B : matrix (R := R) n n)
    : matrix_trace (A + B) = matrix_trace A + matrix_trace B.
  Proof. exact (sum_fin_plus n _ _). Qed.

  Lemma matrix_trace_scalar {n : nat} (r : R) (A : matrix (R := R) n n)
    : matrix_trace (scalar r A) = r * matrix_trace A.
  Proof. exact (sum_fin_mult_l r n _)^. Qed.

  Definition matrix_trace_transpose {n : nat} (A : matrix (R := R) n n)
    : matrix_trace (matrix_transpose A) = matrix_trace A
    := idpath.

  (** * 3. Diagonal matrices *)

  Definition matrix_diag {n : nat} (v : fvec (R := R) n) : matrix (R := R) n n
    := fun i j => v i * kronecker n i j.

  Example matrix_diag_at {n : nat} (v : fvec (R := R) n) (i : Fin n)
    : matrix_diag v i i = v i * kronecker n i i := idpath.

  Context `{Funext}.

  Lemma matrix_diag_plus {n : nat} (v w : fvec (R := R) n)
    : matrix_diag (v + w) = matrix_diag v + matrix_diag w.
  Proof. apply path_forall; intro i; apply path_forall; intro j. exact (ring_distr_r _ _ _). Qed.

  Lemma matrix_diag_mult {n : nat} (v w : fvec (R := R) n)
    : matrix_mult (matrix_diag v) (matrix_diag w) = matrix_diag (fun i => v i * w i).
  Proof.
    apply path_forall; intro i; apply path_forall; intro j. unfold matrix_mult, matrix_diag.
    refine (sum_fin_single n _ i _ @ _).
    - intros l q. rewrite (kronecker_neq n i l (fun p => q p^)), ring_mult_0_r.
      exact (ring_mult_0_l _).
    - rewrite kronecker_refl, (monoid_unit_r (op := mult) (v i)).
      exact (sg_assoc (op := mult) _ _ _).
  Qed.

  Lemma matrix_diag_transpose {n : nat} (v : fvec (R := R) n)
    : matrix_transpose (matrix_diag v) = matrix_diag v.
  Proof.
    apply path_forall; intro i; apply path_forall; intro j. unfold matrix_transpose, matrix_diag.
    rewrite (kronecker_symm n j i). unfold kronecker.
    destruct (dec_paths i j) as [p | q]; [destruct p; reflexivity |].
    exact (ring_mult_0_r _ @ (ring_mult_0_r _)^).
  Qed.

End Transpose.

Section Commutative.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Theorem matrix_transpose_mult {m n k : nat} (A : matrix (R := R) m n) (B : matrix (R := R) n k)
    : matrix_transpose (matrix_mult A B) = matrix_mult (matrix_transpose B) (matrix_transpose A).
  Proof.
    apply path_forall; intro i; apply path_forall; intro j.
    exact (sum_fin_ext n _ _ (fun l => cring_mult_comm _ _)).
  Qed.

  Theorem matrix_trace_mult {m n : nat} (A : matrix (R := R) m n) (B : matrix (R := R) n m)
    : matrix_trace (matrix_mult A B) = matrix_trace (matrix_mult B A).
  Proof.
    unfold matrix_trace, matrix_mult. refine (sum_fin_swap m n _ @ _).
    exact (sum_fin_ext n _ _ (fun l => sum_fin_ext m _ _ (fun i => cring_mult_comm _ _))).
  Qed.

End Commutative.
