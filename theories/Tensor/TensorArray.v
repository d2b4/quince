(** Tensors as arrays. An array of shape [s] over a ring [R] is a
    function from the indices of [s] to [R]; arrays of one shape form a
    left module pointwise. Every map of indices [idx t -> idx s] pulls
    arrays of shape [s] back to arrays of shape [t], linearly, and three
    operations are such pullbacks: reshaping between shapes of equal
    size, through the lexicographic numbering of the indices of each;
    transposing two adjacent indices at a position; and reading a vector
    or a matrix as an array of shape [[n]] or [[m; n]]. The outer product
    of arrays of shapes [s] and [t] has shape [s ++ t] and is bilinear.

    Original; numpy's [reshape], [transpose] and [outer] for the shapes
    of the statements.

    Contents:
    1. Arrays of a shape
    2. Pulling back along a map of indices
    3. Reshaping and transposing
    4. Vectors and matrices as arrays
    5. The outer product

    Layer: Tensor.
    Dependencies: Shape; Algebra CRingTactic, CRingNormal, Bilinear,
    MatrixTranspose, Matrix, FreeModule, ModuleHom, Module; Hierarchy
    Operations, Notations, Monoid, Ring; HoTT Basics, Types,
    Spaces.Nat.Core, Spaces.List.Core, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import CRingNormal CRingTactic Module ModuleHom Bilinear FreeModule Matrix
  MatrixTranspose.
From Quince.Tensor Require Import Shape.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Arrays of a shape *)

Section TensorArray.

  Context {R : Type} `{IsRing R} (s : shape).

  Definition tensor_array : Type := idx s -> R.

  Global Instance plus_array : Plus tensor_array := fun a b x => a x + b x.
  Global Instance zero_array : Zero tensor_array := fun _ => 0.
  Global Instance neg_array : Neg tensor_array := fun a x => - a x.
  Global Instance scalar_array : Scalar R tensor_array := fun r a x => r * a x.

  Example plus_array_at (a b : tensor_array) (x : idx s) : (a + b) x = a x + b x := idpath.

  Global Instance isleftmodule_array `{Funext} : IsLeftModule R tensor_array.
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _ (Build_IsAbGroup _ _ _ _
      (Build_IsGroup _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _) _ _ _ _).
    1: exact _.
    all: intros; apply path_forall; intro i.
    - exact (sg_assoc (op := plus) _ _ _).
    - exact (monoid_unit_l (op := plus) _).
    - exact (monoid_unit_r (op := plus) _).
    - exact (group_inv_l (op := plus) _).
    - exact (group_inv_r (op := plus) _).
    - exact (abgroup_comm (op := plus) _ _).
    - exact (ring_distr_r _ _ _).
    - exact (ring_distr_l _ _ _).
    - exact (sg_assoc (op := mult) _ _ _)^.
    - exact (monoid_unit_l (op := mult) _).
  Defined.

End TensorArray.

Arguments tensor_array {R} s.

(** * 2. Pulling back along a map of indices *)

Section Reindex.

  Context {R : Type} `{IsRing R}.

  Definition array_reindex {s t : shape} (f : idx t -> idx s) (a : tensor_array (R := R) s)
    : tensor_array (R := R) t
    := fun x => a (f x).

  Global Instance ismodulehom_array_reindex `{Funext} {s t : shape} (f : idx t -> idx s)
    : IsModuleHom (R := R) (array_reindex f).
  Proof. constructor; intros; reflexivity. Defined.

  Example array_reindex_compose {s t u : shape} (f : idx t -> idx s) (g : idx u -> idx t)
    (a : tensor_array (R := R) s)
    : array_reindex g (array_reindex f a) = array_reindex (fun x => f (g x)) a := idpath.

  (** * 3. Reshaping and transposing *)

  Definition idx_reshape {s t : shape} (p : shape_size s = shape_size t) (x : idx t) : idx s
    := (equiv_idx_fin s)^-1 (transport Fin p^ (equiv_idx_fin t x)).

  Definition array_reshape {s t : shape} (p : shape_size s = shape_size t)
    : tensor_array (R := R) s -> tensor_array (R := R) t
    := array_reindex (idx_reshape p).

  Theorem array_reshape_idpath `{Funext} {s : shape} (a : tensor_array (R := R) s)
    : array_reshape idpath a = a.
  Proof.
    apply path_forall; intro x. exact (ap a (eissect (equiv_idx_fin s) x)).
  Qed.

  Theorem array_reshape_reshape `{Funext} {s t u : shape} (p : shape_size s = shape_size t)
    (q : shape_size t = shape_size u) (a : tensor_array (R := R) s)
    : array_reshape q (array_reshape p a) = array_reshape (p @ q) a.
  Proof.
    apply path_forall; intro x. unfold array_reshape, array_reindex, idx_reshape.
    rewrite eisretr, inv_pp, transport_pp. reflexivity.
  Qed.

  Definition equiv_array_reshape `{Funext} {s t : shape} (p : shape_size s = shape_size t)
    : tensor_array (R := R) s <~> tensor_array (R := R) t.
  Proof.
    refine (equiv_adjointify (array_reshape p) (array_reshape p^) (fun b => _) (fun a => _)).
    - rewrite array_reshape_reshape, concat_Vp. apply array_reshape_idpath.
    - rewrite array_reshape_reshape, concat_pV. apply array_reshape_idpath.
  Defined.

  Definition array_transpose_at (n m : nat) (t s : shape)
    : tensor_array (R := R) (s ++ m :: n :: t) -> tensor_array (R := R) (s ++ n :: m :: t)
    := array_reindex (idx_swap n m t s).

  Theorem array_transpose_at_involutive `{Funext} (n m : nat) (t s : shape)
    (a : tensor_array (R := R) (s ++ m :: n :: t))
    : array_transpose_at m n t s (array_transpose_at n m t s a) = a.
  Proof. apply path_forall; intro x. exact (ap a (idx_swap_swap m n t s x)). Qed.

  (** * 4. Vectors and matrices as arrays *)

  Definition array_of_fvec {n : nat} (v : fvec (R := R) n) : tensor_array (R := R) (n :: nil)
    := fun x => v (fst x).

  Definition array_of_matrix {m n : nat} (A : matrix (R := R) m n)
    : tensor_array (R := R) (m :: n :: nil)
    := fun x => A (fst x) (fst (snd x)).

  Definition fvec_of_array {n : nat} (a : tensor_array (R := R) (n :: nil)) : fvec (R := R) n
    := fun i => a (i, tt).

  Definition matrix_of_array {m n : nat} (a : tensor_array (R := R) (m :: n :: nil))
    : matrix (R := R) m n
    := fun i j => a (i, (j, tt)).

  Example fvec_of_array_of_fvec {n : nat} (v : fvec (R := R) n) : fvec_of_array (array_of_fvec v) = v
    := idpath.

  Example matrix_of_array_of_matrix {m n : nat} (A : matrix (R := R) m n)
    : matrix_of_array (array_of_matrix A) = A := idpath.

  (** Transposing the two indices of a matrix's array is the transpose. *)
  Example array_transpose_matrix {m n : nat} (A : matrix (R := R) m n)
    : array_transpose_at n m nil nil (array_of_matrix A) = array_of_matrix (matrix_transpose A)
    := idpath.

End Reindex.

(** * 5. The outer product *)

Section Outer.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Definition array_outer {s t : shape} (a : tensor_array (R := R) s) (b : tensor_array (R := R) t)
    : tensor_array (R := R) (s ++ t)
    := fun x => a (fst (equiv_idx_app s t x)) * b (snd (equiv_idx_app s t x)).

  Theorem array_outer_at {s t : shape} (a : tensor_array (R := R) s) (b : tensor_array (R := R) t)
    (x : idx s) (y : idx t)
    : array_outer a b ((equiv_idx_app s t)^-1 (x, y)) = a x * b y.
  Proof. unfold array_outer. rewrite eisretr. reflexivity. Qed.

  Global Instance isbilinear_array_outer {s t : shape}
    : IsBilinear (R := R) (@array_outer s t).
  Proof.
    constructor; intros; apply path_forall; intro x; unfold array_outer;
      set (y := fst (equiv_idx_app s t x)); set (z := snd (equiv_idx_app s t x)).
    - change ((u y + v y) * w z = u y * w z + v y * w z). cring_paths.
    - change ((r * u y) * w z = r * (u y * w z)). cring_paths.
    - change (u y * (v z + w z) = u y * v z + u y * w z). cring_paths.
    - change (u y * (r * w z) = r * (u y * w z)). cring_paths.
  Qed.

  (** The outer product of two vectors is the matrix [u wᵀ]. *)
  Example array_outer_fvec {m n : nat} (u : fvec (R := R) m) (w : fvec (R := R) n) (i : Fin m)
    (j : Fin n)
    : array_outer (array_of_fvec u) (array_of_fvec w) (i, (j, tt)) = u i * w j := idpath.

End Outer.
