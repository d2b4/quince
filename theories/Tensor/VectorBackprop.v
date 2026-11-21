(** Vector expressions over [Rⁿ] and their backward pass. A vector
    expression with values in [Rᵐ] is built from the input [x],
    constant vectors, products [A u] by a constant [m × k] matrix, sums,
    elementwise products [u ⊙ v], elementwise primitives [φ(u)] of
    Tensor/Backprop, and the sum [Σᵢ uᵢ] over the index. Evaluation
    reads it as a map [Rⁿ → Rᵐ].

    The backward pass takes a seed [a ∈ Rᵐ], the adjoint of the value,
    and composes vector-Jacobian products: [A u] passes [aᵀ A] to [u], a
    sum passes [a] to both terms, [u ⊙ v] passes [a ⊙ v(x)] to [u] and
    [a ⊙ u(x)] to [v], [φ(u)] passes [a ⊙ φ'(u(x))] to [u], and [Σᵢ uᵢ]
    passes the constant vector [a] to [u]. The forward pass composes
    Jacobian-vector products in the same way. Each coordinate of a
    vector expression is a scalar expression of Tensor/Backprop, with
    the same value; Tensor/VectorJacobian reads the backward pass off
    the coordinates' gradients.

    Original; Selsam, Liang and Dill, "Developing bug-free machine
    learning systems with formal mathematics" (Certigrad), ICML 2017,
    PMLR 70, section 4.2, equation (3), page 5, for the shape of the
    correctness statement, which Tensor/VectorJacobian proves for these
    expressions without the expectation; this file gives only the
    expressions, their two passes and their coordinates. The paper
    states (3) for scalar values; Certigrad's values are tensors
    (section 4.1, page 5).

    Contents:
    1. Vector expressions
    2. Evaluation, the backward pass and the forward pass
    3. Coordinates as scalar expressions

    Layer: Tensor.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import FinSets Notations.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing.
From Quince.Analysis Require Import Exp.
From Quince.Tensor Require Import TensorArray JacobianArray Backprop.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Vector expressions *)

Inductive vexpr `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : nat -> Type :=
  | vx_input : vexpr n n
  | vx_const {m : nat} : fvec (R := R) m -> vexpr n m
  | vx_matvec {m k : nat} : matrix (R := R) m k -> vexpr n k -> vexpr n m
  | vx_add {m : nat} : vexpr n m -> vexpr n m -> vexpr n m
  | vx_hadamard {m : nat} : vexpr n m -> vexpr n m -> vexpr n m
  | vx_map {m : nat} : Primitive -> vexpr n m -> vexpr n m
  | vx_sum {m : nat} : vexpr n m -> vexpr n 1.

Arguments vx_input {lem ua n}.
Arguments vx_const {lem ua n m} c.
Arguments vx_matvec {lem ua n m k} A u.
Arguments vx_add {lem ua n m} u v.
Arguments vx_hadamard {lem ua n m} u v.
Arguments vx_map {lem ua n m} p u.
Arguments vx_sum {lem ua n m} u.

(** * 2. Evaluation, the backward pass and the forward pass *)

Fixpoint vexpr_eval `{lem : ExcludedMiddle} `{ua : Univalence}
  {n m : nat} (e : vexpr n m) (x : fvec (R := R) n) : fvec (R := R) m :=
  match e in vexpr _ m return fvec m with
  | vx_input => x
  | vx_const _ c => c
  | vx_matvec _ _ A u => matrix_apply A (vexpr_eval u x)
  | vx_add _ u v => vexpr_eval u x + vexpr_eval v x
  | vx_hadamard _ u v => fun i => vexpr_eval u x i * vexpr_eval v x i
  | vx_map _ p u => fun i => prim_fun p (vexpr_eval u x i)
  | vx_sum _ u => fun _ => sum_fin _ (vexpr_eval u x)
  end.

(** The adjoints of the inputs, given the adjoint [a] of the value. *)
Fixpoint vexpr_backward `{lem : ExcludedMiddle} `{ua : Univalence}
  {n m : nat} (e : vexpr n m) (x : fvec (R := R) n)
  : fvec (R := R) m -> fvec (R := R) n :=
  match e in vexpr _ m return fvec m -> fvec n with
  | vx_input => fun a => a
  | vx_const _ _ => fun _ => 0
  | vx_matvec _ _ A u => fun a => vexpr_backward u x (fun l => sum_fin _ (fun i => a i * A i l))
  | vx_add _ u v => fun a => vexpr_backward u x a + vexpr_backward v x a
  | vx_hadamard _ u v => fun a =>
      vexpr_backward u x (fun i => a i * vexpr_eval v x i)
      + vexpr_backward v x (fun i => a i * vexpr_eval u x i)
  | vx_map _ p u => fun a => vexpr_backward u x (fun i => a i * prim_der p (vexpr_eval u x i))
  | vx_sum _ u => fun a => vexpr_backward u x (fun _ => a fin_last)
  end.

(** The derivative along [v], computed alongside the value. *)
Fixpoint vexpr_tangent `{lem : ExcludedMiddle} `{ua : Univalence}
  {n m : nat} (e : vexpr n m) (x v : fvec (R := R) n) : fvec (R := R) m :=
  match e in vexpr _ m return fvec m with
  | vx_input => v
  | vx_const _ _ => 0
  | vx_matvec _ _ A u => matrix_apply A (vexpr_tangent u x v)
  | vx_add _ u w => vexpr_tangent u x v + vexpr_tangent w x v
  | vx_hadamard _ u w => fun i =>
      vexpr_tangent u x v i * vexpr_eval w x i + vexpr_eval u x i * vexpr_tangent w x v i
  | vx_map _ p u => fun i => prim_der p (vexpr_eval u x i) * vexpr_tangent u x v i
  | vx_sum _ u => fun _ => sum_fin _ (vexpr_tangent u x v)
  end.

(** [Σᵢ exp ((A x)ᵢ)], the log-partition's exponent sum of a linear
    layer. *)
Example vexpr_eval_at `{lem : ExcludedMiddle} `{ua : Univalence}
  {n m : nat} (A : matrix (R := R) m n) (x : fvec (R := R) n)
  : vexpr_eval (vx_sum (vx_map prim_exp (vx_matvec A vx_input))) x fin_last
    = sum_fin m (fun i => exp (sum_fin n (fun l => A i l * x l)))
  := idpath.

(** Its gradient, read off the backward pass: [Σᵢ exp ((A x)ᵢ) Aᵢₗ]. *)
Example vexpr_backward_at `{lem : ExcludedMiddle} `{ua : Univalence}
  {n m : nat} (A : matrix (R := R) m n) (x : fvec (R := R) n)
  (l : Fin n)
  : vexpr_backward (vx_sum (vx_map prim_exp (vx_matvec A vx_input))) x (fun _ => 1) l
    = sum_fin m (fun i => 1 * exp (sum_fin n (fun j => A i j * x j)) * A i l)
  := idpath.

(** The step through [A u] is the vector-Jacobian product with [A]. *)
Example vexpr_backward_matvec `{lem : ExcludedMiddle} `{ua : Univalence}
  {n m k : nat} (A : matrix (R := R) m k) (u : vexpr n k)
  (x : fvec (R := R) n) (a : fvec (R := R) m)
  : vexpr_backward (vx_matvec A u) x a
    = vexpr_backward u x (fvec_of_array (array_vjp (array_of_fvec a) (array_of_matrix A)))
  := idpath.

Example vexpr_tangent_at `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (x v : fvec (R := R) n)
  : vexpr_tangent (vx_sum (vx_hadamard vx_input vx_input)) x v fin_last
    = sum_fin n (fun i => v i * x i + x i * v i)
  := idpath.

(** * 3. Coordinates as scalar expressions *)

(** [Σᵢ fᵢ] as a scalar expression. *)
Fixpoint sx_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (k : nat) : (Fin k -> sexpr n) -> sexpr n :=
  match k with
  | O => fun _ => sx_const 0
  | S k => fun f => sx_add (sx_sum_fin k (fun i => f (inl i))) (f (inr tt))
  end.

Example sx_sum_fin_at `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (f : Fin 2 -> sexpr n)
  : sx_sum_fin 2 f = sx_add (sx_add (sx_const 0) (f (inl (inr tt)))) (f (inr tt))
  := idpath.

(** The [i]-th coordinate of a vector expression. *)
Fixpoint vexpr_comp `{lem : ExcludedMiddle} `{ua : Univalence}
  {n m : nat} (e : vexpr n m) : Fin m -> sexpr n :=
  match e in vexpr _ m return Fin m -> sexpr n with
  | vx_input => fun i => sx_var i
  | vx_const _ c => fun i => sx_const (c i)
  | vx_matvec _ _ A u => fun i => sx_sum_fin _ (fun l => sx_mul (sx_const (A i l)) (vexpr_comp u l))
  | vx_add _ u v => fun i => sx_add (vexpr_comp u i) (vexpr_comp v i)
  | vx_hadamard _ u v => fun i => sx_mul (vexpr_comp u i) (vexpr_comp v i)
  | vx_map _ p u => fun i => sx_prim p (vexpr_comp u i)
  | vx_sum _ u => fun _ => sx_sum_fin _ (vexpr_comp u)
  end.

Example vexpr_comp_at `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (p : Primitive) (i : Fin n)
  : vexpr_comp (vx_map p (vx_hadamard vx_input vx_input)) i
    = sx_prim p (sx_mul (sx_var i) (sx_var i))
  := idpath.

Lemma sx_sum_fin_eval `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (k : nat) (f : Fin k -> sexpr n) (x : fvec (R := R) n)
  : sexpr_eval (sx_sum_fin k f) x = sum_fin k (fun i => sexpr_eval (f i) x).
Proof.
  induction k as [| k IH].
  - reflexivity.
  - exact (ap (fun s => s + _) (IH _)).
Qed.

Lemma sx_sum_fin_backward `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (k : nat) (f : Fin k -> sexpr n) (x : fvec (R := R) n)
  (a : R) (j : Fin n)
  : sexpr_backward (sx_sum_fin k f) x a j = sum_fin k (fun i => sexpr_backward (f i) x a j).
Proof.
  induction k as [| k IH].
  - reflexivity.
  - exact (ap (fun s => s + _) (IH _)).
Qed.

Lemma sx_sum_fin_tangent `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (k : nat) (f : Fin k -> sexpr n) (x v : fvec (R := R) n)
  : sexpr_tangent (sx_sum_fin k f) x v = sum_fin k (fun i => sexpr_tangent (f i) x v).
Proof.
  induction k as [| k IH].
  - reflexivity.
  - exact (ap (fun s => s + _) (IH _)).
Qed.

Theorem vexpr_eval_comp `{lem : ExcludedMiddle} `{ua : Univalence}
  {n m : nat} (e : vexpr n m) (x : fvec (R := R) n)
  : forall i, vexpr_eval e x i = sexpr_eval (vexpr_comp e i) x.
Proof.
  induction e as [| m c | m k A u IHu | m u IHu v IHv | m u IHu v IHv | m p u IHu | m u IHu];
    intro i; cbn.
  - reflexivity.
  - reflexivity.
  - rewrite sx_sum_fin_eval. apply sum_fin_ext; intro l. cbn. rewrite IHu. reflexivity.
  - change (vexpr_eval u x i + vexpr_eval v x i
            = sexpr_eval (vexpr_comp u i) x + sexpr_eval (vexpr_comp v i) x).
    rewrite IHu, IHv. reflexivity.
  - rewrite IHu, IHv. reflexivity.
  - rewrite IHu. reflexivity.
  - rewrite sx_sum_fin_eval. apply sum_fin_ext; intro l. exact (IHu l).
Qed.
