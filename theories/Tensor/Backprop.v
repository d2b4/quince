(** Reverse-mode differentiation of scalar expressions over [Rⁿ]. An
    expression is built from the coordinates [xᵢ], real constants, sums,
    products and differentiable primitives [φ] of one variable, each
    carrying its derivative [φ'] and a proof that it is one. Evaluation
    reads an expression as a map [Rⁿ → R].

    The backward pass takes an expression, a point [x] and a seed [a],
    the adjoint of the expression's value, and returns the vector of
    adjoints of the inputs: a coordinate [xᵢ] receives [a eᵢ], a sum
    passes [a] to both summands, a product [u v] passes [a v(x)] to [u]
    and [a u(x)] to [v], and a primitive [φ(u)] passes [a φ'(u(x))] to
    [u]. Its value at seed [1] is the gradient: it is linear in the seed,
    and by induction, with the sum, product and chain rules for
    gradients, the evaluation has it as gradient at [x]. The forward
    pass computes the tangent [Dₓ e (v)] along a direction [v], and the
    two are adjoint: [⟨backward e x a, v⟩ = a · tangent e x v], the
    statement that reverse mode transposes forward mode. Expressions
    here are trees, so a subexpression used twice is evaluated and
    differentiated twice; the shared intermediates of a tape are the
    next node, which inlines a tape into an expression by substituting
    expressions for variables.

    Original; Selsam, Liang and Dill, "Developing bug-free machine
    learning systems with formal mathematics" (Certigrad), ICML 2017,
    PMLR 70, section 4.2, equation (3), page 5, for the shape of the
    correctness statement, here without the expectation.

    Contents:
    1. Primitives and expressions
    2. Evaluation, the backward pass and the forward pass
    3. The backward pass is linear in its seed
    4. The backward pass computes the gradient
    5. Reverse mode transposes forward mode
    6. Substitution

    Layer: Tensor.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives FrechetDerivative Gradient GradientProduct
  Exp ExpDerivative.

Local Open Scope hierarchy_scope.

(** * 1. Primitives and expressions *)

(** A real function of one variable with its derivative. *)
Record Primitive `{lem : ExcludedMiddle} `{ua : Univalence} : Type := {
  prim_fun : R -> R;
  prim_der : R -> R;
  prim_deriv : forall a, derivable_pt_lim prim_fun a (prim_der a) }.

Arguments Build_Primitive {lem ua} prim_fun prim_der prim_deriv.

Definition prim_exp `{lem : ExcludedMiddle} `{ua : Univalence}
  : Primitive := {| prim_deriv := derivable_pt_lim_exp |}.

Example prim_exp_der `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) : prim_der prim_exp a = exp a := idpath.

Inductive sexpr `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : Type :=
  | sx_var : Fin n -> sexpr n
  | sx_const : R -> sexpr n
  | sx_add : sexpr n -> sexpr n -> sexpr n
  | sx_mul : sexpr n -> sexpr n -> sexpr n
  | sx_prim : Primitive -> sexpr n -> sexpr n.

#[global] Arguments sx_var {lem ua n} i.
#[global] Arguments sx_const {lem ua n} c.
#[global] Arguments sx_add {lem ua n} u v.
#[global] Arguments sx_mul {lem ua n} u v.
#[global] Arguments sx_prim {lem ua n} p u.

(** * 2. Evaluation, the backward pass and the forward pass *)

Fixpoint sexpr_eval `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (e : sexpr n) (x : fvec (R := R) n) : R :=
  match e with
  | sx_var i => x i
  | sx_const c => c
  | sx_add u v => sexpr_eval u x + sexpr_eval v x
  | sx_mul u v => sexpr_eval u x * sexpr_eval v x
  | sx_prim p u => prim_fun p (sexpr_eval u x)
  end.

(** The adjoints of the inputs, given the adjoint [a] of the value. *)
Fixpoint sexpr_backward `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (e : sexpr n) (x : fvec (R := R) n) (a : R) : fvec (R := R) n :=
  match e with
  | sx_var i => scalar a (fbasis n i)
  | sx_const _ => 0
  | sx_add u v => sexpr_backward u x a + sexpr_backward v x a
  | sx_mul u v => sexpr_backward u x (a * sexpr_eval v x) + sexpr_backward v x (a * sexpr_eval u x)
  | sx_prim p u => sexpr_backward u x (a * prim_der p (sexpr_eval u x))
  end.

Definition sexpr_gradient `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (e : sexpr n) (x : fvec (R := R) n) : fvec (R := R) n
  := sexpr_backward e x 1.

(** The derivative along [v], computed alongside the value. *)
Fixpoint sexpr_tangent `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (e : sexpr n) (x v : fvec (R := R) n) : R :=
  match e with
  | sx_var i => v i
  | sx_const _ => 0
  | sx_add u w => sexpr_tangent u x v + sexpr_tangent w x v
  | sx_mul u w => sexpr_tangent u x v * sexpr_eval w x + sexpr_eval u x * sexpr_tangent w x v
  | sx_prim p u => prim_der p (sexpr_eval u x) * sexpr_tangent u x v
  end.

Example sexpr_eval_at `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (i j : Fin n) (x : fvec (R := R) n)
  : sexpr_eval (sx_prim prim_exp (sx_mul (sx_var i) (sx_var j))) x = exp (x i * x j)
  := idpath.

(** The gradient of [exp (xᵢ xⱼ)], read off the backward pass. *)
Example sexpr_gradient_at `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (i j : Fin n) (x : fvec (R := R) n)
  : sexpr_gradient (sx_prim prim_exp (sx_mul (sx_var i) (sx_var j))) x
    = scalar (1 * exp (x i * x j) * x j) (fbasis n i)
      + scalar (1 * exp (x i * x j) * x i) (fbasis n j)
  := idpath.

Example sexpr_tangent_at `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (i j : Fin n) (x v : fvec (R := R) n)
  : sexpr_tangent (sx_mul (sx_var i) (sx_var j)) x v = v i * x j + x i * v j
  := idpath.

(** * 3. The backward pass is linear in its seed *)

Theorem sexpr_backward_seed `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (e : sexpr n) (x : fvec (R := R) n) (a : R) (j : Fin n)
  : sexpr_backward e x a j = a * sexpr_gradient e x j.
Proof.
  unfold sexpr_gradient. revert a.
  induction e as [i | c | u IHu v IHv | u IHu v IHv | p u IHu]; intro a; cbn.
  - change (a * fbasis n i j = a * (1 * fbasis n i j)). cring_paths.
  - change (0 = a * 0). cring_paths.
  - change (sexpr_backward u x a j + sexpr_backward v x a j
            = a * (sexpr_backward u x 1 j + sexpr_backward v x 1 j)).
    rewrite (IHu a), (IHu 1), (IHv a), (IHv 1). cring_paths.
  - change (sexpr_backward u x (a * sexpr_eval v x) j + sexpr_backward v x (a * sexpr_eval u x) j
            = a * (sexpr_backward u x (1 * sexpr_eval v x) j
                   + sexpr_backward v x (1 * sexpr_eval u x) j)).
    rewrite (IHu (a * _)), (IHu (1 * _)), (IHv (a * _)), (IHv (1 * _)). cring_paths.
  - rewrite (IHu (a * _)), (IHu (1 * _)). cring_paths.
Qed.

Section Gradient.

  Context `{Funext}.

  Corollary sexpr_backward_scalar `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (e : sexpr n) (x : fvec (R := R) n) (a : R)
    : sexpr_backward e x a = scalar a (sexpr_gradient e x).
  Proof. apply path_forall; intro j. exact (sexpr_backward_seed e x a j). Qed.

  (** * 4. The backward pass computes the gradient *)

  Theorem sexpr_gradient_correct `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (e : sexpr n) (x : fvec (R := R) n)
    : HasGradientAt (sexpr_eval e) x (sexpr_gradient e x).
  Proof.
    induction e as [i | c | u IHu v IHv | u IHu v IHv | p u IHu].
    - refine (grad_gradient_ext _ x _ _ (fun j => _) (grad_coord i x)).
      change (fbasis n i j = 1 * fbasis n i j). cring_paths.
    - exact (grad_const c x).
    - exact (grad_plus _ _ x _ _ IHu IHv).
    - refine (grad_gradient_ext _ x _ _ (fun j => _) (grad_mult _ _ x _ _ IHu IHv)).
      change (sexpr_eval u x * sexpr_gradient v x j + sexpr_eval v x * sexpr_gradient u x j
              = sexpr_backward u x (1 * sexpr_eval v x) j
                + sexpr_backward v x (1 * sexpr_eval u x) j).
      rewrite (sexpr_backward_seed u x (1 * _) j), (sexpr_backward_seed v x (1 * _) j).
      cring_paths.
    - refine (grad_gradient_ext _ x _ _ (fun j => _)
                (grad_compose (prim_fun p) _ x _ _ IHu (prim_deriv p (sexpr_eval u x)))).
      change (prim_der p (sexpr_eval u x) * sexpr_gradient u x j
              = sexpr_backward u x (1 * prim_der p (sexpr_eval u x)) j).
      rewrite (sexpr_backward_seed u x (1 * _) j). cring_paths.
  Qed.

  (** Seeded with [a], the backward pass is the gradient of [a e]. *)
  Corollary sexpr_backward_correct `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (e : sexpr n) (x : fvec (R := R) n) (a : R)
    : HasGradientAt (fun y => a * sexpr_eval e y) x (sexpr_backward e x a).
  Proof.
    rewrite sexpr_backward_scalar. exact (grad_scal a _ x _ (sexpr_gradient_correct e x)).
  Qed.

  (** * 5. Reverse mode transposes forward mode *)

  Theorem sexpr_backward_tangent `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (e : sexpr n) (x v : fvec (R := R) n) (a : R)
    : dot (sexpr_backward e x a) v = a * sexpr_tangent e x v.
  Proof.
    revert a.
    induction e as [i | c | u IHu w IHw | u IHu w IHw | p u IHu]; intro a; cbn.
    - rewrite dot_scalar_l, dot_comm, dot_fbasis_r. reflexivity.
    - rewrite dot_zero_l. cring_paths.
    - rewrite dot_plus_l, IHu, IHw. cring_paths.
    - rewrite dot_plus_l, IHu, IHw. cring_paths.
    - rewrite IHu. cring_paths.
  Qed.

  (** The tangent is the derivative of the evaluation along [v]. *)
  Corollary sexpr_tangent_gradient `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (e : sexpr n) (x v : fvec (R := R) n)
    : sexpr_tangent e x v = dot (sexpr_gradient e x) v.
  Proof.
    unfold sexpr_gradient. rewrite sexpr_backward_tangent. cring_paths.
  Qed.

End Gradient.

(** * 6. Substitution *)

(** Substituting expressions over [k] slots for the [m] variables. *)
Fixpoint sexpr_subst `{lem : ExcludedMiddle} `{ua : Univalence}
  {m k : nat} (e : sexpr m) (sigma : Fin m -> sexpr k) : sexpr k :=
  match e with
  | sx_var i => sigma i
  | sx_const c => sx_const c
  | sx_add u v => sx_add (sexpr_subst u sigma) (sexpr_subst v sigma)
  | sx_mul u v => sx_mul (sexpr_subst u sigma) (sexpr_subst v sigma)
  | sx_prim p u => sx_prim p (sexpr_subst u sigma)
  end.

Example sexpr_subst_at `{lem : ExcludedMiddle} `{ua : Univalence}
  {m k : nat} (i j : Fin m) (sigma : Fin m -> sexpr k)
  : sexpr_subst (sx_mul (sx_var i) (sx_var j)) sigma = sx_mul (sigma i) (sigma j)
  := idpath.

Theorem sexpr_eval_subst `{lem : ExcludedMiddle} `{ua : Univalence}
  {m k : nat} (e : sexpr m) (sigma : Fin m -> sexpr k)
  (x : fvec (R := R) k)
  : sexpr_eval (sexpr_subst e sigma) x = sexpr_eval e (fun i => sexpr_eval (sigma i) x).
Proof.
  induction e as [i | c | u IHu v IHv | u IHu v IHv | p u IHu]; cbn.
  - reflexivity.
  - reflexivity.
  - rewrite IHu, IHv. reflexivity.
  - rewrite IHu, IHv. reflexivity.
  - rewrite IHu. reflexivity.
Qed.
