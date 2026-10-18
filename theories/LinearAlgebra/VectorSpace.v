(** Vectors over a field. The vectors of length [n] over a field [F]
    are section 9's free module [fvec n] of functions [Fin n -> F]; no
    second type is defined. A family [vs] of [k] vectors gives the
    linear combination [fvec_rec vs c = Σ c j · vs j]; the span of [vs]
    is the image of this map, a submodule containing each [vs j] and
    contained in every submodule that contains them. The family is
    linearly independent when only the zero combination vanishes. The
    standard basis spans and is independent. Over a decidable field a
    non-zero scalar cancels, so a single non-zero vector is independent
    once paths in [F] are decidable. A matrix applied to a vector is
    the combination of its columns with the vector's entries, so the
    image of a matrix is the span of its columns.

    Original over section 9's FreeModule, FreeModuleRec and MatrixRing,
    with Mathlib [Submodule.span], [LinearIndependent],
    [Pi.basisFun] and [Matrix.mulVec] as the statement list only.

    Contents:
    1. The span
    2. Linear independence
    3. Scalars over a decidable field
    4. Columns

    Layer: LinearAlgebra.
    Dependencies: Algebra GroupHom, IntPower, KernelImage, Subgroup,
    Module, ModuleHom, Submodule, FreeModule, FreeModuleRec, Matrix,
    MatrixRing, CRingTactic; Combinatorics ListSum; Hierarchy
    Operations, Notations, Monoid, Ring, Field; HoTT Basics, Types,
    Truncations, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import GroupHom IntPower KernelImage Subgroup Module ModuleHom
  Submodule FreeModule FreeModuleRec Matrix MatrixRing CRingTactic.

Local Open Scope hierarchy_scope.

(** * 1. The span *)

Section Span.

  Context {R : Type} `{IsRing R} {M : Type} `{Plus M, Zero M, Neg M, Scalar R M}
    `{!IsLeftModule R M}.

  Definition span {k : nat} (vs : Fin k -> M) : M -> Type := image (fvec_rec k vs).

  Example span_combination {k : nat} (vs : Fin k -> M) (c : fvec k)
    : span vs (fvec_rec k vs c) := tr (c; idpath).

  Global Instance issubmodule_span `{Funext} {k : nat} (vs : Fin k -> M)
    : IsSubmodule (R := R) (span vs)
    := issubmodule_image (fvec_rec k vs).

  Lemma span_in {k : nat} (vs : Fin k -> M) (j : Fin k) : span vs (vs j).
  Proof. exact (tr (fbasis k j; fvec_rec_basis k vs j)). Defined.

  Lemma submodule_sum_fin (P : M -> Type) `{!IsSubmodule (R := R) P} (k : nat) (u : Fin k -> M)
    (h : forall j, P (u j)) : P (sum_fin k u).
  Proof.
    induction k as [| k IH].
    - exact (subgroup_unit P).
    - exact (subgroup_op P _ _ (IH (fun j => u (inl j)) (fun j => h (inl j))) (h (inr tt))).
  Defined.

  (** The span is the least submodule containing the family. *)
  Theorem span_least (P : M -> Type) `{!IsSubmodule (R := R) P} {k : nat} (vs : Fin k -> M)
    (h : forall j, P (vs j)) (m : M) : span vs m -> P m.
  Proof.
    unfold span, image. refine (Trunc_rec _). intros [c p]. destruct p.
    exact (submodule_sum_fin P k _ (fun j => submodule_scalar P (c j) (vs j) (h j))).
  Defined.

  (** * 2. Linear independence *)

  Definition lin_indep {k : nat} (vs : Fin k -> M) : Type
    := forall c : fvec k, fvec_rec k vs c = 0 -> c = 0.

  Global Instance ishprop_lin_indep `{Funext} {k : nat} (vs : Fin k -> M) : IsHProp (lin_indep vs)
    := _.

  Example lin_indep_empty (vs : Fin 0 -> M) `{Funext} : lin_indep vs
    := fun c _ => path_forall _ _ (fun i => Empty_rec i).

End Span.

Section StandardBasis.

  Context `{Funext} {R : Type} `{IsRing R} (n : nat).

  Lemma fvec_rec_fbasis (c : fvec n) : fvec_rec (R := R) (M := fvec n) n (fbasis n) c = c.
  Proof. unfold fvec_rec. symmetry. exact (fvec_decompose n c). Qed.

  Theorem span_fbasis (v : fvec n) : span (M := fvec (R := R) n) (R := R) (fbasis n) v.
  Proof. exact (tr (v; fvec_rec_fbasis v)). Defined.

  Theorem lin_indep_fbasis : lin_indep (M := fvec (R := R) n) (R := R) (fbasis n).
  Proof. intros c p. exact ((fvec_rec_fbasis c)^ @ p). Qed.

End StandardBasis.

(** * 3. Scalars over a decidable field *)

Section DecField.

  Context {F : Type} `{IsDecField F} {M : Type} `{Plus M, Zero M, Neg M, Scalar F M}
    `{!IsLeftModule F M}.

  Lemma scalar_cancel (r : F) (m : M) (nr : r <> 0) (p : scalar r m = 0) : m = 0.
  Proof.
    refine ((scalar_one m)^ @ _).
    refine (ap (fun s => scalar s m) (cring_mult_comm (/ r) r @ decfield_mult_inv r nr)^ @ _).
    exact (scalar_mult (/ r) r m @ ap (scalar (/ r)) p @ scalar_zero_r (/ r)).
  Qed.

  Lemma scalar_inj (r : F) (nr : r <> 0) (m m' : M) (p : scalar r m = scalar r m') : m = m'.
  Proof.
    apply (group_cancel_r (op := plus) (- m')).
    refine (_ @ (group_inv_r (op := plus) m')^).
    apply (scalar_cancel r _ nr).
    refine (scalar_plus_r r m (- m') @ _).
    rewrite (scalar_neg_r r m'), p. exact (group_inv_r (op := plus) _).
  Qed.

  (** A single non-zero vector is independent. *)
  Theorem lin_indep_single `{Funext} `{DecidablePaths F} (m : M) (nm : m <> 0)
    : lin_indep (fun _ : Fin 1 => m).
  Proof.
    intros c p. apply path_forall; intros [i | []]; [elim i |].
    destruct (dec_paths (c (inr tt)) 0) as [q | q]; [exact q |].
    elim (nm (scalar_cancel (c (inr tt)) m q ((monoid_unit_l (op := plus) _)^ @ p))).
  Qed.

End DecField.

(** * 4. Columns *)

Section Columns.

  Context {R : Type} `{IsCommutativeRing R}.

  Definition matrix_col {m n : nat} (A : matrix (R := R) m n) (j : Fin n) : fvec m
    := fun i => A i j.

  Example matrix_col_identity (n : nat) (j : Fin n) : matrix_col (identity_matrix n) j = fbasis n j
    := idpath.

  Context `{Funext}.

  Theorem matrix_apply_columns {m n : nat} (A : matrix (R := R) m n) (v : fvec n)
    : matrix_apply A v = fvec_rec n (matrix_col A) v.
  Proof.
    apply path_forall; intro i. unfold fvec_rec, matrix_apply.
    refine (_ @ (grouphom_sum_fin (e := 0) (inv := neg) (eB := 0) (invB := neg)
                   (fun w : fvec m => w i) n _)^).
    apply sum_fin_ext; intro j. exact (cring_mult_comm _ _).
  Qed.

  (** The image of a matrix is the span of its columns. *)
  Corollary image_matrix_apply {m n : nat} (A : matrix (R := R) m n) (w : fvec m)
    : image (matrix_apply A) w <-> span (matrix_col A) w.
  Proof.
    unfold span, image; split; intro p; strip_truncations; destruct p as [v p]; refine (tr (v; _)).
    - exact ((matrix_apply_columns A v)^ @ p).
    - exact (matrix_apply_columns A v @ p).
  Qed.

End Columns.
