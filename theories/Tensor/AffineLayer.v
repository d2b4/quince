(** The gradient of a loss through an affine layer [x ↦ W x + b], with
    [W] an [m × n] matrix. Two affine maps compose to the affine map
    with weights [W₂ W₁] and bias [W₂ b₁ + b₂]. Let [ℓ : Rᵐ → R] have
    gradient [δ] at [W x + b]. Then in the input the gradient is [Wᵀ δ], in the bias it
    is [δ], and in the weights, an array of shape [[m; n]] differentiated
    as in Tensor/ArrayGradient, it is the outer product [δ xᵀ], with
    entry [δᵢ xⱼ] at [(i, j)]. Each is the gradient of [ℓ] composed with
    an affine map, so its entries are [δ · M eₖ] for the map's linear
    part [M]; for the weights, [M eₖ] is [x] read at the column of the
    entry [k] and placed in its row, so only the term of that entry
    survives the sum. When the loss is a vector expression of
    Tensor/VectorBackprop, [δ] is its backward pass at seed [1]. A
    gradient-descent step on the weights with step [η] is
    [Wᵢⱼ - η δᵢ xⱼ].

    Original; Selsam, Liang and Dill, "Developing bug-free machine
    learning systems with formal mathematics" (Certigrad), ICML 2017,
    PMLR 70, section 4.2, equation (3), page 5, for the shape of the
    correctness statement, here without the expectation, for a loss
    through one affine layer with the weights as the parameter
    (section 4).

    Contents:
    1. The affine layer
    2. The gradients in the input and the bias
    3. The gradient in the weights
    4. Losses given by expressions, and the descent step

    Layer: Tensor.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import List FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Gradient GradientProduct.
From Quince.Tensor Require Import Shape TensorArray ArrayGradient VectorBackprop VectorJacobian.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The affine layer *)

Definition affine {m n : nat} (W : matrix (R := R) m n) (b : fvec (R := R) m)
  (x : fvec (R := R) n) : fvec (R := R) m
  := matrix_apply W x + b.

Example affine_at {m n : nat} (W : matrix (R := R) m n) (b : fvec (R := R) m)
  (x : fvec (R := R) n) (i : Fin m)
  : affine W b x i = sum_fin n (fun j => W i j * x j) + b i
  := idpath.

(** The weights, flattened, act on a fixed input [x]. *)
Definition affine_weights_map {m n : nat} (x : fvec (R := R) n)
  (theta : fvec (R := R) (shape_size (m :: n :: nil))) : fvec (R := R) m
  := matrix_apply (matrix_of_array (array_unflat theta)) x.

Example affine_weights_map_at {m n : nat} (x : fvec (R := R) n)
  (theta : fvec (R := R) (shape_size (m :: n :: nil))) (i : Fin m)
  : affine_weights_map x theta i
    = sum_fin n (fun j => theta (equiv_idx_fin (m :: n :: nil) (i, (j, tt))) * x j)
  := idpath.

Section Layer.

  Context `{Funext}.

  (** Two affine maps compose to one: [W₂ (W₁ x + b₁) + b₂ = (W₂ W₁) x + (W₂ b₁ + b₂)]. *)
  Lemma affine_affine `{ua : Univalence}
      {n k m : nat} (W1 : matrix (R := R) k n) (b1 : fvec (R := R) k)
    (W2 : matrix (R := R) m k) (b2 : fvec (R := R) m) (x : fvec (R := R) n)
    : affine W2 b2 (affine W1 b1 x) = affine (matrix_mult W2 W1) (matrix_apply W2 b1 + b2) x.
  Proof.
    unfold affine. rewrite matrix_apply_plus, matrix_apply_mult.
    apply path_forall; intro i.
    change (matrix_apply W2 (matrix_apply W1 x) i + matrix_apply W2 b1 i + b2 i
            = matrix_apply W2 (matrix_apply W1 x) i + (matrix_apply W2 b1 i + b2 i)).
    cring_paths.
  Qed.

  (** * 2. The gradients in the input and the bias *)

  Theorem affine_grad_input `{lem : ExcludedMiddle} `{ua : Univalence}
      {m n : nat} (W : matrix (R := R) m n) (b : fvec (R := R) m)
    (x : fvec (R := R) n) (l : fvec m -> R) (delta : fvec m)
    (hl : HasGradientAt l (affine W b x) delta)
    : HasGradientAt (fun y => l (affine W b y)) x (matrix_apply (matrix_transpose W) delta).
  Proof.
    refine (grad_gradient_ext _ x _ _ (fun j => _)
              (grad_compose_affine (matrix_apply W) b l x delta hl)).
    rewrite dot_comm, dot_matrix_apply, dot_comm. exact (dot_fbasis_r _ j).
  Qed.

  Theorem affine_grad_bias `{lem : ExcludedMiddle} `{ua : Univalence}
      {m n : nat} (W : matrix (R := R) m n) (b : fvec (R := R) m)
    (x : fvec (R := R) n) (l : fvec m -> R) (delta : fvec m)
    (hl : HasGradientAt l (affine W b x) delta)
    : HasGradientAt (fun c => l (affine W c x)) b delta.
  Proof.
    assert (e : forall c, c + matrix_apply W x = affine W c x).
    { intro c. apply path_forall; intro i. change (c i + matrix_apply W x i = matrix_apply W x i + c i). cring_paths. }
    pose proof (grad_compose_affine idmap (matrix_apply W x) l b delta
                  (transport (fun z => HasGradientAt l z delta) (e b)^ hl)) as h.
    refine (grad_ext _ _ b _ (fun c => ap l (e c)) (grad_gradient_ext _ b _ _ (fun k => _) h)).
    exact (dot_fbasis_r delta k).
  Qed.

  (** * 3. The gradient in the weights *)

  Global Instance ismodulehom_affine_weights_map `{ua : Univalence}
      {m n : nat} (x : fvec (R := R) n)
    : IsModuleHom (R := R) (affine_weights_map (m := m) x).
  Proof.
    constructor.
    - intros t t'. apply path_forall; intro i.
      refine (_ @ sum_fin_plus n _ _). apply sum_fin_ext; intro j.
      change ((t (equiv_idx_fin (m :: n :: nil) (i, (j, tt))) + t' (equiv_idx_fin (m :: n :: nil) (i, (j, tt)))) * x j
              = t (equiv_idx_fin (m :: n :: nil) (i, (j, tt))) * x j + t' (equiv_idx_fin (m :: n :: nil) (i, (j, tt))) * x j).
      cring_paths.
    - intros r t. apply path_forall; intro i.
      refine (_ @ (sum_fin_mult_l r n _)^). apply sum_fin_ext; intro j.
      change ((r * t (equiv_idx_fin (m :: n :: nil) (i, (j, tt)))) * x j
              = r * (t (equiv_idx_fin (m :: n :: nil) (i, (j, tt))) * x j)).
      cring_paths.
  Qed.

  (** [M eₖ] for the entry [k = (i₀, j₀)]: only the row [i₀] and the
      column [j₀] meet it. *)
  Lemma affine_weights_basis `{ua : Univalence}
      {m n : nat} (x : fvec (R := R) n) (delta : fvec (R := R) m)
    (i0 : Fin m) (j0 : Fin n)
    : dot delta (affine_weights_map x
                   (fbasis _ (equiv_idx_fin (m :: n :: nil) (i0, (j0, tt)))))
      = delta i0 * x j0.
  Proof.
    set (e := equiv_idx_fin (m :: n :: nil)).
    refine (sum_fin_single m _ i0 (fun i q => _) @ _).
    - refine (ap (fun r => delta i * r) (sum_fin_ext n _ (fun _ => 0) (fun j => _)
                                          @ sum_fin_zero n) @ _).
      + change (kronecker _ (e (i, (j, tt))) (e (i0, (j0, tt))) * x j = 0).
        rewrite (kronecker_neq _ _ _ (fun p : e (i, (j, tt)) = e (i0, (j0, tt)) =>
                                        q (ap fst (equiv_inj e p)))). cring_paths.
      + cring_paths.
    - refine (ap (fun r => delta i0 * r) (sum_fin_single n _ j0 (fun j q => _)) @ _).
      + change (kronecker _ (e (i0, (j, tt))) (e (i0, (j0, tt))) * x j = 0).
        rewrite (kronecker_neq _ _ _ (fun p : e (i0, (j, tt)) = e (i0, (j0, tt)) =>
                                        q (ap (fun z => fst (snd z)) (equiv_inj e p)))).
        cring_paths.
      + change (delta i0 * (kronecker _ (e (i0, (j0, tt))) (e (i0, (j0, tt))) * x j0)
                = delta i0 * x j0).
        rewrite kronecker_refl. cring_paths.
  Qed.

  (** In the weights the gradient is the outer product [δ xᵀ]. *)
  Theorem affine_grad_weights `{lem : ExcludedMiddle} `{ua : Univalence}
      {m n : nat} (W : tensor_array (R := R) (m :: n :: nil))
    (b : fvec (R := R) m) (x : fvec (R := R) n) (l : fvec m -> R) (delta : fvec m)
    (hl : HasGradientAt l (affine (matrix_of_array W) b x) delta)
    : HasArrayGradientAt (fun V => l (affine (matrix_of_array V) b x)) W
        (array_outer (array_of_fvec delta) (array_of_fvec x)).
  Proof.
    refine (array_grad_of_flat _ W _ _ (grad_compose_affine (affine_weights_map x) b l
              (array_flat W) delta _) _).
    - unfold affine_weights_map. rewrite array_unflat_flat. exact hl.
    - intros [i [j []]]. exact (affine_weights_basis x delta i j).
  Qed.

  (** * 4. Losses given by expressions, and the descent step *)

  (** For a loss given by a vector expression [e], [δ] is its backward
      pass at seed [1]. *)
  Corollary affine_grad_weights_vexpr `{lem : ExcludedMiddle} `{ua : Univalence}
      {m n : nat} (W : tensor_array (R := R) (m :: n :: nil))
    (b : fvec (R := R) m) (x : fvec (R := R) n) (e : vexpr m 1)
    : HasArrayGradientAt (fun V => vexpr_eval e (affine (matrix_of_array V) b x) fin_last) W
        (array_outer (array_of_fvec (vexpr_backward e (affine (matrix_of_array W) b x)
                                       (fun _ => 1)))
           (array_of_fvec x)).
  Proof. exact (affine_grad_weights W b x _ _ (vexpr_gradient_correct e _)). Qed.

  (** The descent step on the weights: [Wᵢⱼ - η δᵢ xⱼ]. *)
  Corollary affine_descent_step {m n : nat} (W : tensor_array (R := R) (m :: n :: nil))
    (delta : fvec (R := R) m) (x : fvec (R := R) n) (eta : R)
    : matrix_of_array (array_unflat (array_flat W
        - scalar eta (array_flat (array_outer (array_of_fvec delta) (array_of_fvec x)))))
      = (fun i j => matrix_of_array W i j - eta * (delta i * x j)).
  Proof. rewrite array_descent_step. reflexivity. Qed.

End Layer.
