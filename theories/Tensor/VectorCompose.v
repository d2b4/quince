(** Composing vector expressions (Tensor/VectorBackprop). The backward
    pass is additive in its seed and vanishes at [0], as it weighs the
    coordinates' gradients by the seed (Tensor/VectorJacobian).
    Substituting one expression [u] for the input of another [e] gives
    [e ∘ u], and the backward pass of the composite runs the backward
    pass of [e] at [u(x)] and then that of [u]: vector-Jacobian products
    compose in the reverse order of evaluation, which is
    back-propagation through a stack of layers.

    Original; Selsam, Liang and Dill, "Developing bug-free machine
    learning systems with formal mathematics" (Certigrad), ICML 2017,
    PMLR 70, section 4.2, equation (3), page 5, for the shape of the
    correctness statement, here without the expectation and for the
    composite of two expressions (section 8).

    Contents:
    7. Linearity in the seed
    8. Composition

    The sections continue Tensor/VectorJacobian's numbering.

    Layer: Tensor.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Gradient GradientProduct.
From Quince.Tensor Require Import Backprop VectorBackprop VectorJacobian.

Local Open Scope hierarchy_scope.

(** * 7. Linearity in the seed *)

Section Linearity.

  Context `{Funext}.

  (** The backward pass is additive in its seed and vanishes at [0]. *)
  Theorem vexpr_backward_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {n m : nat} (e : vexpr n m) (x : fvec (R := R) n)
    (a b : fvec (R := R) m)
    : vexpr_backward e x (a + b) = vexpr_backward e x a + vexpr_backward e x b.
  Proof.
    apply path_forall; intro j.
    change (vexpr_backward e x (a + b) j = vexpr_backward e x a j + vexpr_backward e x b j).
    rewrite !vexpr_backward_comp, <- sum_fin_plus. apply sum_fin_ext; intro i.
    change ((a i + b i) * sexpr_gradient (vexpr_comp e i) x j
            = a i * sexpr_gradient (vexpr_comp e i) x j + b i * sexpr_gradient (vexpr_comp e i) x j).
    cring_paths.
  Qed.

  Theorem vexpr_backward_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {n m : nat} (e : vexpr n m) (x : fvec (R := R) n)
    : vexpr_backward e x 0 = 0.
  Proof.
    apply path_forall; intro j. rewrite vexpr_backward_comp.
    refine (sum_fin_ext m _ (fun _ => 0) (fun i => _) @ sum_fin_zero m).
    change (0 * sexpr_gradient (vexpr_comp e i) x j = 0). cring_paths.
  Qed.


End Linearity.

(** * 8. Composition *)

(** [e ∘ u]: the expression [u] substituted for the input of [e]. *)
Fixpoint vexpr_subst `{lem : ExcludedMiddle} `{ua : Univalence}
    {n k m : nat} (e : vexpr k m) (u : vexpr n k) : vexpr n m :=
  match e in vexpr _ m return vexpr n m with
  | vx_input => u
  | vx_const _ c => vx_const c
  | vx_matvec _ _ A w => vx_matvec A (vexpr_subst w u)
  | vx_add _ w w' => vx_add (vexpr_subst w u) (vexpr_subst w' u)
  | vx_hadamard _ w w' => vx_hadamard (vexpr_subst w u) (vexpr_subst w' u)
  | vx_map _ p w => vx_map p (vexpr_subst w u)
  | vx_sum _ w => vx_sum (vexpr_subst w u)
  end.

(** A layer [φ(A x)] followed by the sum of its outputs. *)
Example vexpr_subst_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n m : nat} (A : matrix (R := R) m n) (p : Primitive)
  : vexpr_subst (vx_sum vx_input) (vx_map p (vx_matvec A vx_input))
    = vx_sum (vx_map p (vx_matvec A (vx_input (n := n))))
  := idpath.

Section Composition.

  Context `{Funext}.

  Theorem vexpr_eval_subst `{lem : ExcludedMiddle} `{ua : Univalence}
      {n k m : nat} (e : vexpr k m) (u : vexpr n k) (x : fvec (R := R) n)
    : vexpr_eval (vexpr_subst e u) x = vexpr_eval e (vexpr_eval u x).
  Proof.
    induction e as [| m c | m l A w IHw | m w IHw w' IHw' | m w IHw w' IHw' | m p w IHw
                   | m w IHw]; cbn.
    - reflexivity.
    - reflexivity.
    - rewrite IHw. reflexivity.
    - rewrite IHw, IHw'. reflexivity.
    - rewrite IHw, IHw'. reflexivity.
    - rewrite IHw. reflexivity.
    - rewrite IHw. reflexivity.
  Qed.

  (** Back-propagation through [e ∘ u] runs the backward pass of [e] at
      [u(x)], then that of [u]: vector-Jacobian products compose in the
      reverse order of evaluation. *)
  Theorem vexpr_backward_subst `{lem : ExcludedMiddle} `{ua : Univalence}
      {n k m : nat} (e : vexpr k m) (u : vexpr n k)
    (x : fvec (R := R) n)
    : forall a, vexpr_backward (vexpr_subst e u) x a
                = vexpr_backward u x (vexpr_backward e (vexpr_eval u x) a).
  Proof.
    induction e as [| m c | m l A w IHw | m w IHw w' IHw' | m w IHw w' IHw' | m p w IHw
                   | m w IHw]; intro a; cbn.
    - reflexivity.
    - exact (vexpr_backward_zero u x)^.
    - exact (IHw _).
    - rewrite IHw, IHw'. exact (vexpr_backward_plus u x _ _)^.
    - rewrite IHw, IHw', !vexpr_eval_subst. exact (vexpr_backward_plus u x _ _)^.
    - rewrite IHw, vexpr_eval_subst. reflexivity.
    - exact (IHw _).
  Qed.

  (** The gradient of [y ↦ a · e(u(y))], by the two backward passes. *)
  Corollary vexpr_backward_subst_correct `{lem : ExcludedMiddle} `{ua : Univalence}
      {n k m : nat} (e : vexpr k m) (u : vexpr n k)
    (x : fvec (R := R) n) (a : fvec (R := R) m)
    : HasGradientAt (fun y => dot a (vexpr_eval e (vexpr_eval u y))) x
        (vexpr_backward u x (vexpr_backward e (vexpr_eval u x) a)).
  Proof.
    rewrite <- vexpr_backward_subst.
    refine (grad_ext _ _ x _ (fun y => _) (vexpr_backward_correct (vexpr_subst e u) x a)).
    rewrite vexpr_eval_subst. reflexivity.
  Qed.

End Composition.
