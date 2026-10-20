(** Contraction of arrays, and Einstein summation. Contracting two
    adjacent indices of equal dimension [n] at a position [s] in an array
    of shape [s ++ n :: n :: t] sums its entries along the diagonal of
    those two indices, giving an array of shape [s ++ t]; it is linear.
    With the outer product and the transpositions of [TensorArray], every
    Einstein summation is such a contraction: the matrix product [A B]
    contracts the middle indices of [A ⊗ B], the action of a matrix on a
    vector the last two indices of [A ⊗ v], and the trace the two indices
    of [A]. Arrays of shape [[m; n]] agree with the tensor product of
    [Tensor/TensorFree]: [Rᵐ ⊗ Rⁿ] and those arrays are isomorphic
    modules, by an isomorphism sending [u ⊗ w] to the outer product of
    [u] and [w].

    Original; Einstein's summation convention, and numpy's [einsum] and
    [tensordot] for the shapes of the statements.

    Contents:
    1. Contraction at a position
    2. Einstein summation
    3. Agreement with the tensor product of free modules
    4. Examples

    Layer: Tensor.
    Dependencies: TensorArray, Shape, KroneckerProduct, TensorFree,
    TensorProduct; Algebra MatrixTranspose, MatrixRing, Matrix, PairSums, FreeModule,
    ModuleHom, Module; Combinatorics FinArith, ListSum, FiniteSum, FiniteSumRing; Hierarchy
    Operations, Notations, Monoid, Ring; HoTT Basics, Types,
    Spaces.Nat.Core, Spaces.List.Core, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FinArith FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module ModuleHom PairSums FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.Tensor Require Import TensorProduct TensorFree KroneckerProduct Shape TensorArray.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Contraction at a position *)

Section Contraction.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Definition array_contract_at (n : nat) (t s : shape) (a : tensor_array (R := R) (s ++ n :: n :: t))
    : tensor_array (R := R) (s ++ t)
    := fun x => sum_fin n (fun k => a (idx_repeat n t s x k)).

  Global Instance ismodulehom_array_contract_at (n : nat) (t s : shape)
    : IsModuleHom (R := R) (array_contract_at n t s).
  Proof.
    constructor; intros; apply path_forall; intro x; unfold array_contract_at.
    - exact (sum_fin_plus n _ _).
    - exact (sum_fin_mult_l _ n _)^.
  Defined.

  (** * 2. Einstein summation *)

  (** [(A B)ᵢⱼ = Aᵢₖ Bₖⱼ]: the matrix product contracts the middle
      indices of the outer product. *)
  Theorem matrix_mult_contract {m n p : nat} (A : matrix (R := R) m n) (B : matrix (R := R) n p)
    : matrix_of_array (array_contract_at n (p :: nil) (m :: nil)
                         (array_outer (array_of_matrix A) (array_of_matrix B)))
      = matrix_mult A B.
  Proof. reflexivity. Qed.

  (** [(A v)ᵢ = Aᵢₖ vₖ]. *)
  Theorem matrix_apply_contract {m n : nat} (A : matrix (R := R) m n) (v : fvec (R := R) n)
    : fvec_of_array (array_contract_at n nil (m :: nil) (array_outer (array_of_matrix A) (array_of_fvec v)))
      = matrix_apply A v.
  Proof. reflexivity. Qed.

  (** [tr A = Aₖₖ]. *)
  Theorem matrix_trace_contract {n : nat} (A : matrix (R := R) n n)
    : array_contract_at n nil nil (array_of_matrix A) tt = matrix_trace A.
  Proof. reflexivity. Qed.

  (** * 3. Agreement with the tensor product of free modules *)

  Definition idx_pair (m n : nat) : idx (m :: n :: nil) <~> Fin (m * n)
    := equiv_fin_mul m n oE equiv_functor_prod_l (prod_unit_r (Fin n)).

  Definition array_of_tensor (m n : nat)
    (x : tensor_carrier (R := R) (fvec (R := R) m) (fvec (R := R) n))
    : tensor_array (R := R) (m :: n :: nil)
    := fun y => tensor_fvec_equiv m n x (idx_pair m n y).

  Global Instance ismodulehom_array_of_tensor (m n : nat)
    : IsModuleHom (R := R) (array_of_tensor m n).
  Proof.
    constructor; intros; apply path_forall; intro y; unfold array_of_tensor.
    - exact (ap10 (modulehom_plus (tensor_fvec_equiv m n) _ _) (idx_pair m n y)).
    - exact (ap10 (modulehom_scalar (tensor_fvec_equiv m n) _ _) (idx_pair m n y)).
  Defined.

  Definition tensor_of_array (m n : nat) (a : tensor_array (R := R) (m :: n :: nil))
    : tensor_carrier (R := R) (fvec (R := R) m) (fvec (R := R) n)
    := tensor_fvec_of m n (fun k => a ((idx_pair m n)^-1 k)).

  Theorem array_of_tensor_of_array (m n : nat) (a : tensor_array (R := R) (m :: n :: nil))
    : array_of_tensor m n (tensor_of_array m n a) = a.
  Proof.
    apply path_forall; intro y. unfold array_of_tensor, tensor_of_array.
    exact (ap10 (tensor_fvec_to_of m n _) (idx_pair m n y) @ ap a (eissect (idx_pair m n) y)).
  Qed.

  Theorem tensor_of_array_of_tensor (m n : nat)
    (x : tensor_carrier (R := R) (fvec (R := R) m) (fvec (R := R) n))
    : tensor_of_array m n (array_of_tensor m n x) = x.
  Proof.
    unfold tensor_of_array, array_of_tensor.
    refine (_ @ tensor_fvec_of_to m n x). apply ap. apply path_forall; intro k.
    exact (ap (tensor_fvec_equiv m n x) (eisretr (idx_pair m n) k)).
  Qed.

  Definition equiv_array_tensor (m n : nat)
    : tensor_carrier (R := R) (fvec (R := R) m) (fvec (R := R) n) <~> tensor_array (R := R) (m :: n :: nil)
    := equiv_adjointify (array_of_tensor m n) (tensor_of_array m n)
         (array_of_tensor_of_array m n) (tensor_of_array_of_tensor m n).

  Theorem array_of_tensor_tmul {m n : nat} (u : fvec (R := R) m) (w : fvec (R := R) n)
    : array_of_tensor m n (tmul u w) = array_outer (array_of_fvec u) (array_of_fvec w).
  Proof. apply path_forall; intros [i [j []]]. exact (tensor_fvec_tmul_at m n u w i j). Qed.

End Contraction.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Example array_contract_at_entry (n : nat) (a : tensor_array (R := R) (n :: n :: nil))
    : array_contract_at n nil nil a tt = sum_fin n (fun k => a (k, (k, tt))) := idpath.

  Example idx_pair_at (m n : nat) (i : Fin m) (j : Fin n)
    : idx_pair m n (i, (j, tt)) = equiv_fin_mul m n (i, j) := idpath.

  Example tensor_of_array_at (m n : nat) (a : tensor_array (R := R) (m :: n :: nil))
    : tensor_of_array m n a = tensor_fvec_of m n (fun k => a ((idx_pair m n)^-1 k)) := idpath.

  (** An entry of a Kronecker product is an entry of the outer product of
      the two matrices' arrays. *)
  Example matrix_kron_outer {m n p q : nat} (A : matrix (R := R) m n) (B : matrix (R := R) p q)
    (i : Fin m) (j : Fin n) (k : Fin p) (l : Fin q)
    : matrix_kron A B (equiv_fin_mul m p (i, k)) (equiv_fin_mul n q (j, l))
      = array_outer (array_of_matrix A) (array_of_matrix B) (i, (j, (k, (l, tt))))
    := matrix_kron_at A B i j k l.

End Examples.
