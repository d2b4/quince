(** The backward pass of a vector expression (Tensor/VectorBackprop)
    as a vector-Jacobian product. By induction, the backward pass at
    seed [a] weighs the gradients of the coordinates, scalar expressions
    of Tensor/Backprop, by [a]: it is the vector-Jacobian product of [a]
    with the array of those gradients. That array has the partial
    derivatives as entries, so it is the Jacobian array of
    Tensor/JacobianArray of any derivative of the evaluation. Seeded
    with [a], the backward pass is the gradient of [y ↦ a · e(y)], as
    each coordinate's backward pass is its gradient; the forward pass is
    the Jacobian-vector product, and the two are transposes.

    Original; Selsam, Liang and Dill, "Developing bug-free machine
    learning systems with formal mathematics" (Certigrad), ICML 2017,
    PMLR 70, section 4.2, equation (3), page 5, for the shape of the
    correctness statement (section 5 here), without the expectation and
    for expression trees with vector values rather than stochastic
    graphs with scalar values.

    Contents:
    4. The backward pass is the vector-Jacobian product with the Jacobian
    5. The backward pass computes the gradient of [a · e]
    6. The forward pass and the transpose

    The sections continue Tensor/VectorBackprop's numbering.

    Layer: Tensor.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import List FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives FrechetDerivative DirectionalDerivative Gradient
  GradientProduct Exp.
From Quince.Tensor Require Import TensorArray JacobianArray Backprop
  VectorBackprop.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 4. The backward pass is the vector-Jacobian product with the Jacobian *)

(** The backward pass weighs the coordinates' gradients by the seed. *)
Theorem vexpr_backward_comp `{lem : ExcludedMiddle} `{ua : Univalence}
    {n m : nat} (e : vexpr n m) (x : fvec (R := R) n)
  : forall (a : fvec (R := R) m) (j : Fin n),
    vexpr_backward e x a j = sum_fin m (fun i => a i * sexpr_gradient (vexpr_comp e i) x j).
Proof.
  unfold sexpr_gradient.
  induction e as [| m c | m k A u IHu | m u IHu v IHv | m u IHu v IHv | m p u IHu | m u IHu];
    intros a j; cbn.
  - refine ((sum_kronecker n a j)^ @ _). apply sum_fin_ext; intro i.
    change (a i * kronecker n j i = a i * (1 * kronecker n j i)). cring_paths.
  - refine (_ @ sum_fin_ext m (fun _ => 0) _ (fun i => _)).
    + exact (sum_fin_zero m)^.
    + change (0 = a i * 0). cring_paths.
  - (* [aᵀ A] against the gradients of [u], or [a] against those of [A u] *)
    rewrite IHu.
    transitivity (sum_fin m (fun i => a i * sum_fin k (fun l =>
                    A i l * sexpr_backward (vexpr_comp u l) x 1 j))).
    2: { apply sum_fin_ext; intro i. apply ap. rewrite sx_sum_fin_backward.
         apply sum_fin_ext; intro l.
         change (A i l * sexpr_backward (vexpr_comp u l) x 1 j
                 = 0 + sexpr_backward (vexpr_comp u l) x (1 * A i l) j).
         rewrite (sexpr_backward_seed (vexpr_comp u l) x (1 * A i l) j).
         unfold sexpr_gradient. cring_paths. }
    refine (sum_fin_ext k _ _ (fun l => sum_fin_mult_r _ m _) @ _).
    refine (sum_fin_swap k m _ @ _).
    apply sum_fin_ext; intro i. refine (_ @ (sum_fin_mult_l _ k _)^).
    apply sum_fin_ext; intro l. cring_paths.
  - change (vexpr_backward u x a j + vexpr_backward v x a j
            = sum_fin m (fun i => a i * (sexpr_backward (vexpr_comp u i) x 1 j
                                        + sexpr_backward (vexpr_comp v i) x 1 j))).
    rewrite IHu, IHv, <- sum_fin_plus. apply sum_fin_ext; intro i. cring_paths.
  - change (vexpr_backward u x (fun i => a i * vexpr_eval v x i) j
            + vexpr_backward v x (fun i => a i * vexpr_eval u x i) j
            = sum_fin m (fun i => a i *
                (sexpr_backward (vexpr_comp u i) x (1 * sexpr_eval (vexpr_comp v i) x) j
                 + sexpr_backward (vexpr_comp v i) x (1 * sexpr_eval (vexpr_comp u i) x) j))).
    rewrite IHu, IHv, <- sum_fin_plus. apply sum_fin_ext; intro i.
    rewrite (sexpr_backward_seed (vexpr_comp u i) x (1 * _)),
      (sexpr_backward_seed (vexpr_comp v i) x (1 * _)), (vexpr_eval_comp u x i),
      (vexpr_eval_comp v x i).
    unfold sexpr_gradient. cring_paths.
  - rewrite IHu. apply sum_fin_ext; intro i.
    rewrite (sexpr_backward_seed (vexpr_comp u i) x (1 * _)), (vexpr_eval_comp u x i).
    unfold sexpr_gradient. cring_paths.
  - rewrite IHu, sx_sum_fin_backward, sum_fin_mult_l.
    set (s := sum_fin m _). cring_paths.
Qed.

(** The array of the coordinates' gradients at [x]. *)
Definition vexpr_jacobian `{lem : ExcludedMiddle} `{ua : Univalence}
    {n m : nat} (e : vexpr n m) (x : fvec (R := R) n)
  : tensor_array (R := R) (m :: n :: nil)
  := array_of_matrix (fun i j => sexpr_gradient (vexpr_comp e i) x j).

Example vexpr_jacobian_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n m : nat} (e : vexpr n m) (x : fvec (R := R) n) (i : Fin m)
  (j : Fin n)
  : vexpr_jacobian e x (i, (j, tt)) = sexpr_gradient (vexpr_comp e i) x j
  := idpath.

Theorem vexpr_backward_vjp `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n m : nat} (e : vexpr n m) (x : fvec (R := R) n)
  (a : fvec (R := R) m)
  : vexpr_backward e x a = fvec_of_array (array_vjp (array_of_fvec a) (vexpr_jacobian e x)).
Proof. apply path_forall; intro j. exact (vexpr_backward_comp e x a j). Qed.

Section Jacobian.

  (** Its entries are the partial derivatives of the evaluation. *)
  Theorem vexpr_jacobian_partial `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (e : vexpr n m) (x : fvec (R := R) n)
    (i : Fin m) (j : Fin n)
    : partial (vexpr_eval e) x j i (vexpr_jacobian e x (i, (j, tt))).
  Proof.
    pose proof (grad_partial _ x _ (sexpr_gradient_correct (vexpr_comp e i) x) j) as h.
    exact (transport (fun f => derivable_pt_lim f 0 (vexpr_jacobian e x (i, (j, tt))))
             (path_forall _ _ (fun t => (vexpr_eval_comp e (x + scalar t (fbasis n j)) i)^)) h).
  Qed.

  (** So it is the Jacobian array of any derivative of the evaluation. *)
  Theorem vexpr_jacobian_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (e : vexpr n m) (x : fvec (R := R) n)
    (L : fvec n -> fvec m) (hf : HasDerivativeAt (vexpr_eval e) x L)
    : vexpr_jacobian e x = jacobian_array L.
  Proof. exact (jacobian_array_unique _ x L hf _ (vexpr_jacobian_partial e x)). Qed.

  (** The backward pass is the vector-Jacobian product with the
      Jacobian of the evaluation. *)
  Corollary vexpr_backward_jacobian `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (e : vexpr n m) (x : fvec (R := R) n)
    (L : fvec n -> fvec m) (hf : HasDerivativeAt (vexpr_eval e) x L) (a : fvec m)
    : vexpr_backward e x a = fvec_of_array (array_vjp (array_of_fvec a) (jacobian_array L)).
  Proof. rewrite <- (vexpr_jacobian_unique e x L hf). exact (vexpr_backward_vjp e x a). Qed.

  (** * 5. The backward pass computes the gradient of [a · e] *)

  Theorem vexpr_backward_correct `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (e : vexpr n m) (x : fvec (R := R) n)
    (a : fvec (R := R) m)
    : HasGradientAt (fun y => dot a (vexpr_eval e y)) x (vexpr_backward e x a).
  Proof.
    refine (grad_gradient_ext _ x _ _ (fun j => (vexpr_backward_comp e x a j)^) _).
    refine (grad_sum_fin m (fun i y => a i * vexpr_eval e y i) x _ (fun i => _)).
    refine (grad_ext _ _ x _ (fun y => ap (fun r => a i * r) (vexpr_eval_comp e y i)^) _).
    exact (grad_scal (a i) _ x _ (sexpr_gradient_correct (vexpr_comp e i) x)).
  Qed.

  (** For a scalar expression, seed [1] gives the gradient. *)
  Corollary vexpr_gradient_correct `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (e : vexpr n 1) (x : fvec (R := R) n)
    : HasGradientAt (fun y => vexpr_eval e y fin_last) x (vexpr_backward e x (fun _ => 1)).
  Proof.
    refine (grad_ext _ _ x _ (fun y => _) (vexpr_backward_correct e x (fun _ => 1))).
    rewrite dot_vec1. cring_paths.
  Qed.

  (** * 6. The forward pass and the transpose *)

  Theorem vexpr_tangent_comp `{lem : ExcludedMiddle} `{ua : Univalence}
      {n m : nat} (e : vexpr n m) (x v : fvec (R := R) n)
    : forall i, vexpr_tangent e x v i = sexpr_tangent (vexpr_comp e i) x v.
  Proof.
    induction e as [| m c | m k A u IHu | m u IHu w IHw | m u IHu w IHw | m p u IHu | m u IHu];
      intro i; cbn.
    - reflexivity.
    - reflexivity.
    - rewrite sx_sum_fin_tangent. apply sum_fin_ext; intro l. cbn. rewrite IHu. cring_paths.
    - change (vexpr_tangent u x v i + vexpr_tangent w x v i
              = sexpr_tangent (vexpr_comp u i) x v + sexpr_tangent (vexpr_comp w i) x v).
      rewrite IHu, IHw. reflexivity.
    - rewrite IHu, IHw, (vexpr_eval_comp u x i), (vexpr_eval_comp w x i). reflexivity.
    - rewrite IHu, (vexpr_eval_comp u x i). reflexivity.
    - rewrite sx_sum_fin_tangent. apply sum_fin_ext; intro l. exact (IHu l).
  Qed.

  (** The forward pass is the Jacobian-vector product. *)
  Theorem vexpr_tangent_jvp `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (e : vexpr n m) (x v : fvec (R := R) n)
    : vexpr_tangent e x v = fvec_of_array (array_jvp (vexpr_jacobian e x) (array_of_fvec v)).
  Proof.
    apply path_forall; intro i.
    rewrite vexpr_tangent_comp, sexpr_tangent_gradient. reflexivity.
  Qed.

  (** Reverse mode transposes forward mode: [⟨backward e x a, v⟩ = a · tangent e x v]. *)
  Theorem vexpr_backward_tangent `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (e : vexpr n m) (x v : fvec (R := R) n)
    (a : fvec (R := R) m)
    : dot (vexpr_backward e x a) v = dot a (vexpr_tangent e x v).
  Proof.
    rewrite vexpr_backward_vjp, vexpr_tangent_jvp.
    exact (dot_array_vjp (vexpr_jacobian e x) v a)^.
  Qed.


End Jacobian.
