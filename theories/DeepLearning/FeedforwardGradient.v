(** Gradients of a feedforward network by reverse mode. For a
    differentiable activation, a [Primitive] of Tensor/Backprop, a
    network of DeepLearning/Feedforward is a vector expression of
    Tensor/VectorBackprop: each affine map is a matrix-vector product
    plus a constant, and each activation layer is the primitive mapped
    over the coordinates. The expression computes the network, so its
    backward pass at a seed [a] is the gradient of [y ↦ a · N(y)] in the
    input. The backward pass of a network fed by an expression [u] is
    the backward pass of [u] at the network's own backward pass, which
    places the network's first layer apart from the rest: in the first
    layer's weights the gradient is the outer product [δ xᵀ], with
    [δᵢ] the backward pass of the rest of the network at the activated
    layer, times the activation's derivative at the pre-activation
    [(W x + b)ᵢ].

    Original; Telgarsky, *Deep learning theory lecture notes*, version
    2021-10-27 v0.0-e7150f2d, "Basic setup", eq. (1), p. 4, for the
    networks; Selsam, Liang and Dill, "Developing bug-free machine
    learning systems with formal mathematics" (Certigrad), ICML 2017,
    PMLR 70, section 4.2, eq. (3), p. 5, for the shape of the
    correctness statement. The statements here are deterministic: the
    backward pass is the gradient at a point, where eq. (3) equates
    expectations over a stochastic computation graph and differentiates
    in one scalar parameter (section 16's absent row Reverse-mode
    automatic differentiation (d)). The networks are those of
    DeepLearning/Feedforward, which says how they differ from eq. (1).

    Contents:
    1. Networks as vector expressions
    2. The gradient in the input
    3. The gradient in the first layer's weights

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import List FinSets Operations Notations Monoid.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule Matrix.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Gradient GradientProduct.
From Quince.Tensor Require Import Backprop TensorArray ArrayGradient VectorBackprop
  VectorJacobian AffineLayer.
From Quince.DeepLearning Require Import Feedforward.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Networks as vector expressions *)

(** The network [N] fed by the expression [u]. *)
Fixpoint ffnet_vexpr_on `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : Primitive) {n k m : nat} (N : ffnet k m)
  : vexpr n k -> vexpr n m
  := match N in ffnet k' m' return vexpr n k' -> vexpr n m' with
     | @ffnet_affine _ _ W b => fun u => vx_add (vx_matvec W u) (vx_const b)
     | @ffnet_layer _ _ _ W b N' => fun u =>
         ffnet_vexpr_on p N' (vx_map p (vx_add (vx_matvec W u) (vx_const b)))
     end.

Definition ffnet_vexpr `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : Primitive) {n m : nat} (N : ffnet n m) : vexpr n m
  := ffnet_vexpr_on p N (vx_input (n := n)).

Example ffnet_vexpr_layer `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : Primitive) {n h m : nat} (W : matrix (R := R) h n)
  (b : fvec (R := R) h) (V : matrix (R := R) m h) (c : fvec (R := R) m)
  : ffnet_vexpr p (ffnet_layer W b (ffnet_affine V c))
    = vx_add (vx_matvec V (vx_map p (vx_add (vx_matvec W vx_input) (vx_const b)))) (vx_const c)
  := idpath.

Lemma ffnet_vexpr_on_eval `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : Primitive) {n k m : nat} (N : ffnet k m) (u : vexpr n k)
  (x : fvec (R := R) n)
  : vexpr_eval (ffnet_vexpr_on p N u) x = ffnet_eval (prim_fun p) N (vexpr_eval u x).
Proof.
  revert u. induction N as [k m W b | k h m W b N IH]; intro u.
  - reflexivity.
  - exact (IH _).
Qed.

(** The expression computes the network. *)
Corollary ffnet_vexpr_eval `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : Primitive) {n m : nat} (N : ffnet n m) (x : fvec (R := R) n)
  : vexpr_eval (ffnet_vexpr p N) x = ffnet_eval (prim_fun p) N x.
Proof. exact (ffnet_vexpr_on_eval p N vx_input x). Qed.

Section Gradients.

  Context `{Funext}.

  (** The backward pass through a network fed by [u] is [u]'s backward
      pass at the network's own. *)
  Lemma ffnet_vexpr_on_backward `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : Primitive) {n k m : nat} (N : ffnet k m)
    (u : vexpr n k) (x : fvec (R := R) n) (a : fvec (R := R) m)
    : vexpr_backward (ffnet_vexpr_on p N u) x a
      = vexpr_backward u x (vexpr_backward (ffnet_vexpr p N) (vexpr_eval u x) a).
  Proof.
    revert n u x a.
    induction N as [k m W b | k h m W b N IH]; intros n u x a.
    - cbn. rewrite (monoid_unit_r (A := fvec n) (op := plus)), (monoid_unit_r (A := fvec k) (op := plus)).
      reflexivity.
    - cbn. rewrite (IH _ _ _ _). unfold ffnet_vexpr. cbn.
      rewrite (IH _ (vx_map p (vx_add (vx_matvec W vx_input) (vx_const b)))). cbn.
      rewrite (monoid_unit_r (A := fvec n) (op := plus)), (monoid_unit_r (A := fvec k) (op := plus)).
      reflexivity.
  Qed.

  (** * 2. The gradient in the input *)

  Theorem ffnet_grad_input `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : Primitive) {n m : nat} (N : ffnet n m) (x : fvec (R := R) n)
    (a : fvec (R := R) m)
    : HasGradientAt (fun y => dot a (ffnet_eval (prim_fun p) N y)) x
        (vexpr_backward (ffnet_vexpr p N) x a).
  Proof.
    refine (grad_ext _ _ x _ (fun y => ap (dot a) (ffnet_vexpr_eval p N y)) _).
    exact (vexpr_backward_correct (ffnet_vexpr p N) x a).
  Qed.

  (** * 3. The gradient in the first layer's weights *)

  (** [δᵢ]: the backward pass of the rest of the network at the activated
      layer, times the activation's derivative at the pre-activation. *)
  Definition ffnet_delta `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : Primitive) {n h m : nat} (W : matrix (R := R) h n)
    (b : fvec (R := R) h) (N : ffnet h m) (x : fvec (R := R) n) (a : fvec (R := R) m)
    : fvec (R := R) h
    := fun i => vexpr_backward (ffnet_vexpr p N) (act_vec (prim_fun p) (affine W b x)) a i
                * prim_der p (affine W b x i).

  Example ffnet_delta_affine `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : Primitive) {n h m : nat} (W : matrix (R := R) h n)
    (b : fvec (R := R) h) (V : matrix (R := R) m h) (c : fvec (R := R) m)
    (x : fvec (R := R) n) (a : fvec (R := R) m) (i : Fin h)
    : ffnet_delta p W b (ffnet_affine V c) x a i
      = (sum_fin m (fun j => a j * V j i) + 0) * prim_der p (affine W b x i)
    := idpath.

  Theorem ffnet_grad_weights `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : Primitive) {n h m : nat}
    (W : tensor_array (R := R) (h :: n :: nil)) (b : fvec (R := R) h) (N : ffnet h m)
    (x : fvec (R := R) n) (a : fvec (R := R) m)
    : HasArrayGradientAt
        (fun V => dot a (ffnet_eval (prim_fun p) (ffnet_layer (matrix_of_array V) b N) x)) W
        (array_outer (array_of_fvec (ffnet_delta p (matrix_of_array W) b N x a))
           (array_of_fvec x)).
  Proof.
    refine (affine_grad_weights W b x
              (fun z => dot a (ffnet_eval (prim_fun p) N (act_vec (prim_fun p) z))) _ _).
    set (e := ffnet_vexpr_on p N (vx_map p (vx_input (n := h)))).
    refine (grad_ext (fun z => dot a (vexpr_eval e z)) _ _ _
              (fun z => ap (dot a) (ffnet_vexpr_on_eval p N _ z)) _).
    pose proof (vexpr_backward_correct e (affine (matrix_of_array W) b x) a) as g.
    unfold e in g. rewrite ffnet_vexpr_on_backward in g. exact g.
  Qed.

End Gradients.
