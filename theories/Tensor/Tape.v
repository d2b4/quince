(** Reverse-mode differentiation over a tape. A tape over [k] slots is
    a sequence of steps, each a scalar expression of Tensor/Backprop over
    the slots so far, whose value fills the next slot, ending by naming
    the output slot. The first [k] slots hold the inputs. A step's value
    is computed once and may be read by any later step, so the tape
    shares intermediates that an expression tree would repeat.

    Evaluation runs the steps forward, extending the vector of slots by
    [fjoin]. The reverse sweep runs them backward: after the later steps
    the slots carry adjoints, and a step pushes the adjoint of its own
    slot through its expression's backward pass onto the earlier slots,
    adding it to what they already carry, so a slot read twice collects
    both contributions. The sweep is linear in its seed, and at seed [1]
    it is the gradient of the evaluation: a step composes the rest of
    the tape with [y ↦ fjoin y (s y)], whose gradient rule is section 2.
    Substituting each step's expression for its slot inlines a tape into
    one expression with the same value, so by uniqueness of gradients
    the backward pass of the inlined tree agrees with the sweep.

    Original; Selsam, Liang and Dill, "Developing bug-free machine
    learning systems with formal mathematics" (Certigrad), ICML 2017,
    PMLR 70, section 4.2, equation (3), page 5, for the shape of the
    correctness statement, here without the expectation.

    Contents:
    1. Tapes
    2. The gradient through an appended coordinate
    3. Evaluation and the reverse sweep
    4. The sweep computes the gradient
    5. Inlining a tape into an expression

    Layer: Tensor.
    Dependencies: Backprop, MultilinearExpand; Analysis GradientProduct,
    Gradient, VecChainRule, FrechetDerivative, Exp; LinearAlgebra
    DotProduct; Algebra Module, ModuleHom, FreeModule; Reals Axioms,
    Ring; Hierarchy Operations, Notations, Monoid, Ring, Field,
    OrderedRing, OrderedField; HoTT Basics, Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field OrderedRing OrderedField.
From Quince.Reals Require Import Axioms Ring.
From Quince.Algebra Require Import Module ModuleHom FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import FrechetDerivative VecChainRule Gradient GradientProduct Exp.
From Quince.Tensor Require Import MultilinearExpand Backprop.

Local Open Scope hierarchy_scope.

(** * 1. Tapes *)

(** Steps over [k] slots, then the output slot. *)
Inductive tape (k : nat) : Type :=
  | tp_out : Fin k -> tape k
  | tp_step : sexpr k -> tape k.+1 -> tape k.

Arguments tp_out {k} i.
Arguments tp_step {k} s t.

Section Tape.

  Context `{Funext}.

  (** * 2. The gradient through an appended coordinate *)

  (** [v ↦ fjoin v (g · v)] is linear. *)
  Local Instance ismodulehom_fjoin_dot {k : nat} (g : fvec (R := R) k)
    : IsModuleHom (R := R) (fun v : fvec (R := R) k => fjoin v (dot g v)).
  Proof.
    constructor.
    - intros u v. apply path_forall; intros [j | []].
      + reflexivity.
      + exact (dot_plus_r g u v).
    - intros r v. apply path_forall; intros [j | []].
      + reflexivity.
      + exact (dot_scalar_r r g v).
  Qed.

  (** If [φ] has gradient [g] at [x] and [F] has gradient [G] at
      [fjoin x (φ x)], then [y ↦ F (fjoin y (φ y))] has gradient
      [Gⱼ + G_last gⱼ]. *)
  Theorem grad_fjoin_compose {k : nat} (phi : fvec (R := R) k -> R)
    (F : fvec (R := R) k.+1 -> R) (x g : fvec (R := R) k) (G : fvec (R := R) k.+1)
    (hp : HasGradientAt phi x g) (hF : HasGradientAt F (fjoin x (phi x)) G)
    : HasGradientAt (fun y => F (fjoin y (phi y))) x (fun j => G (inl j) + G (inr tt) * g j).
  Proof.
    (* [y ↦ fjoin y (φ y)] is [y ↦ fjoin y 0] plus [φ] placed in the last slot *)
    set (L := fun w : fvec (R := R) 1 => fjoin (0 : fvec (R := R) k) (w fin_last)).
    assert (hL : IsModuleHom (R := R) L).
    { constructor.
      - intros u w. apply path_forall; intros [j | []]; cbn.
        + change (0 = 0 + 0 :> R). ring_paths.
        + reflexivity.
      - intros r w. apply path_forall; intros [j | []]; cbn.
        + change (0 = r * 0 :> R). ring_paths.
        + reflexivity. }
    pose proof (deriv_compose _ L x _ _ hp (deriv_linear L _)) as d2.
    pose proof (deriv_plus _ _ x _ _ (deriv_linear (fun v => fjoin v (dot 0 v)) x) d2) as d3.
    assert (hE : HasDerivativeAt (fun y => fjoin y (phi y)) x (fun v => fjoin v (dot g v))).
    { refine (transport (fun f => HasDerivativeAt f x _) _ (transport (HasDerivativeAt _ x) _ d3)).
      - apply path_forall; intro y; apply path_forall; intros [j | []]; cbn.
        + change (y j + 0 = y j). ring_paths.
        + change (dot 0 y + phi y = phi y). rewrite dot_zero_l. ring_paths.
      - apply path_forall; intro v; apply path_forall; intros [j | []]; cbn.
        + change (v j + 0 = v j). ring_paths.
        + change (dot 0 v + dot g v = dot g v). rewrite dot_zero_l. ring_paths. }
    pose proof (deriv_compose _ (as_vec1 F) x _ _ hE hF) as d.
    refine (transport (HasDerivativeAt _ x) _ d).
    apply path_forall; intro v; apply path_vec1.
    change (dot (fun j => G (inl j)) v + G (inr tt) * dot g v
            = dot ((fun j => G (inl j)) + scalar (G (inr tt)) g) v).
    rewrite dot_plus_l, dot_scalar_l. reflexivity.
  Qed.

  (** * 3. Evaluation and the reverse sweep *)

  (** Each step fills the next slot; the output is read off at the end. *)
  Fixpoint tape_eval {k : nat} (t : tape k) : fvec (R := R) k -> R :=
    match t with
    | tp_out i => fun x => x i
    | tp_step s t' => fun x => tape_eval t' (fjoin x (sexpr_eval s x))
    end.

  (** The adjoints of the slots, given the adjoint [a] of the output: a
      step's slot passes its adjoint back through the step's expression,
      onto the slots it reads. *)
  Fixpoint tape_backward {k : nat} (t : tape k) : fvec (R := R) k -> R -> fvec (R := R) k :=
    match t with
    | tp_out i => fun x a => scalar a (fbasis _ i)
    | tp_step s t' => fun x a =>
        let b := tape_backward t' (fjoin x (sexpr_eval s x)) a in
        (fun j => b (inl j)) + sexpr_backward s x (b (inr tt))
    end.

  Definition tape_gradient {k : nat} (t : tape k) (x : fvec (R := R) k) : fvec (R := R) k
    := tape_backward t x 1.

  (** [u = xᵢ xⱼ] computed once and read twice: the output [exp u · u]. *)
  Definition tape_shared {k : nat} (i j : Fin k) : tape k
    := tp_step (sx_mul (sx_var i) (sx_var j))
         (tp_step (sx_mul (sx_prim prim_exp (sx_var fin_last)) (sx_var fin_last))
            (tp_out fin_last)).

  Example tape_shared_eval {k : nat} (i j : Fin k) (x : fvec (R := R) k)
    : tape_eval (tape_shared i j) x = exp (x i * x j) * (x i * x j)
    := idpath.

  Example tape_backward_out {k : nat} (i : Fin k) (x : fvec (R := R) k) (a : R)
    : tape_backward (tp_out i) x a = scalar a (fbasis k i)
    := idpath.

  (** A step adds its slot's adjoint, passed back through [s], to the
      adjoints the earlier slots already carry. *)
  Example tape_backward_step {k : nat} (s : sexpr k) (t' : tape k.+1) (x : fvec (R := R) k) (a : R)
    : tape_backward (tp_step s t') x a
      = (fun j => tape_backward t' (fjoin x (sexpr_eval s x)) a (inl j))
        + sexpr_backward s x (tape_backward t' (fjoin x (sexpr_eval s x)) a (inr tt))
    := idpath.

  (** * 4. The sweep computes the gradient *)

  Theorem tape_backward_seed {k : nat} (t : tape k) (x : fvec (R := R) k) (a : R) (j : Fin k)
    : tape_backward t x a j = a * tape_gradient t x j.
  Proof.
    unfold tape_gradient. revert x a j.
    induction t as [k i | k s t' IH]; intros x a j.
    - change (a * fbasis k i j = a * (1 * fbasis k i j)). ring_paths.
    - set (y := fjoin x (sexpr_eval s x)).
      change (tape_backward t' y a (inl j) + sexpr_backward s x (tape_backward t' y a (inr tt)) j
              = a * (tape_backward t' y 1 (inl j)
                     + sexpr_backward s x (tape_backward t' y 1 (inr tt)) j)).
      rewrite (IH y a (inl j)), (IH y a (inr tt)), !sexpr_backward_seed.
      ring_paths.
  Qed.

  Theorem tape_gradient_correct {k : nat} (t : tape k) (x : fvec (R := R) k)
    : HasGradientAt (tape_eval t) x (tape_gradient t x).
  Proof.
    revert x. induction t as [k i | k s t' IH]; intro x.
    - refine (grad_gradient_ext _ x _ _ (fun j => _) (grad_coord i x)).
      change (fbasis k i j = 1 * fbasis k i j). ring_paths.
    - refine (grad_gradient_ext _ x _ _ (fun j => _)
                (grad_fjoin_compose _ _ x _ _ (sexpr_gradient_correct s x) (IH _))).
      set (y := fjoin x (sexpr_eval s x)).
      change (tape_gradient t' y (inl j) + tape_gradient t' y (inr tt) * sexpr_gradient s x j
              = tape_gradient t' y (inl j) + sexpr_backward s x (tape_gradient t' y (inr tt)) j).
      rewrite (sexpr_backward_seed s x). reflexivity.
  Qed.

  (** * 5. Inlining a tape into an expression *)

  Fixpoint tape_inline {k : nat} (t : tape k) : sexpr k :=
    match t with
    | tp_out i => sx_var i
    | tp_step s t' => sexpr_subst (tape_inline t') (fjoin sx_var s)
    end.

  Example tape_inline_shared {k : nat} (i j : Fin k)
    : tape_inline (tape_shared i j)
      = sx_mul (sx_prim prim_exp (sx_mul (sx_var i) (sx_var j))) (sx_mul (sx_var i) (sx_var j))
    := idpath.

  Theorem tape_inline_eval {k : nat} (t : tape k) (x : fvec (R := R) k)
    : sexpr_eval (tape_inline t) x = tape_eval t x.
  Proof.
    revert x. induction t as [k i | k s t' IH]; intro x.
    - reflexivity.
    - cbn. rewrite sexpr_eval_subst, <- IH. apply ap.
      apply path_forall; intros [j | []]; reflexivity.
  Qed.

  (** The backward pass of the inlined tree, which recomputes shared
      intermediates, agrees with the sweep over the tape. *)
  Corollary tape_inline_gradient {k : nat} (t : tape k) (x : fvec (R := R) k)
    : sexpr_gradient (tape_inline t) x = tape_gradient t x.
  Proof.
    refine (grad_unique (tape_eval t) x _ _ _ (tape_gradient_correct t x)).
    exact (grad_ext _ _ x _ (tape_inline_eval t) (sexpr_gradient_correct (tape_inline t) x)).
  Qed.

End Tape.
