(** The backward pass on the surrogate loss of a stochastic
    computation graph, as a gradient estimator: Certigrad's
    [bprop_spec]. For the graphs of [Tensor/StochasticGraph] with
    weights positive and differentiable at every parameter, and a cost
    differentiable at every parameter, the log-weights and the cost are
    primitives of [Tensor/Backprop] ([prim_log_weight], [prim_cost]),
    and the surrogate of [Tensor/SurrogateLoss] is an expression over
    the one coordinate, the parameter ([surrogate_sexpr]), with the
    same value ([surrogate_sexpr_eval]). Its backward pass at [θ] with
    seed [1] ([graph_bprop]) is the score-function estimator, by
    induction on the history ([graph_bprop_estimator]), so its
    expectation is the derivative of the expected cost
    ([graph_bprop_spec]): the statement of [bprop_spec], with this
    [bprop]. This is the use Schulman, Heess, Weber and Abbeel make of
    their Corollary 1: a deterministic backward pass on the surrogate
    computes the estimator. Examples: the parameter, the primitives'
    derivatives, the expressions of short histories, and the backward
    pass on the empty history.

    Original; Selsam, Liang and Dill, "Developing bug-free machine
    learning systems with formal mathematics" (ICML 2017, PMLR 70),
    section 4.4, [bprop_spec], p. 6, and Figure 5, p. 7; Schulman,
    Heess, Weber and Abbeel, arXiv 1506.05254v3, p. 6, after Corollary
    1, for the statements. Differences: one scalar parameter and one
    cost; Certigrad's graph [SCG n] is the weights and the cost, its
    [bprop] the backward pass of [Tensor/Backprop] on the surrogate;
    the weights and the cost are differentiable at every parameter, as
    primitives of [Backprop] are, where Figure 5's [GradsExist] asks
    for differentiability at [θ]; the weights are positive, for the
    logarithm; the expectations are finite sums, so [IntegralsExist]
    and [CanDiffUnderInts] are not needed, and [WellFormed] holds of
    the representation.

    Contents:
    1. The surrogate as an expression, and its backward pass
    2. Examples

    Layer: Tensor.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets List Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import FreeModule.
From Quince.Analysis Require Import Derivatives Ln LnDerivative.
From Quince.Tensor Require Import StochasticGraph SurrogateLoss Backprop.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section SurrogateBackprop.

  Context `{Funext} {X : Type} `{Finite X}.

  (** * 1. The surrogate as an expression, and its backward pass *)

  (** The one coordinate of [R¹], the parameter. *)
  Definition surrogate_param : Fin 1 := fin_zero.

  Section Backward.

    Context (p p' : R -> list X -> X -> R) (c c' : R -> list X -> R) (hpos : forall t h x, 0 < p t h x).

    (** The logarithm of a node's weight, as a function of the
        parameter, with its derivative [p' / p]. *)
    Definition prim_log_weight `{lem : ExcludedMiddle} `{ua : Univalence}
        (hp : forall t h x, derivable_pt_lim (fun s => p s h x) t (p' t h x))
        (h : list X) (x : X) : Primitive
      := {| prim_fun := fun t => ln (p t h x);
            prim_der := fun t => / p t h x * p' t h x;
            prim_deriv := fun t => derivable_pt_lim_ln_comp _ t _ (hpos t h x) (hp t h x) |}.

    (** The cost of a full history, as a function of the parameter. *)
    Definition prim_cost `{lem : ExcludedMiddle} `{ua : Univalence}
        (hc : forall t h, derivable_pt_lim (fun s => c s h) t (c' t h)) (h : list X) : Primitive
      := {| prim_fun := fun t => c t h; prim_der := fun t => c' t h; prim_deriv := fun t => hc t h |}.

    (** The log-score as an expression over the parameter. *)
    Fixpoint score_sexpr `{lem : ExcludedMiddle} `{ua : Univalence}
        (hp : forall t h x, derivable_pt_lim (fun s => p s h x) t (p' t h x)) (h : list X) : sexpr 1
      := match h with
         | nil => sx_const 0
         | x :: h => sx_add (sx_prim (prim_log_weight hp h x) (sx_var surrogate_param)) (score_sexpr hp h)
         end.

    (** The surrogate of [h] with the sampled cost [ĉ], as an expression. *)
    Definition surrogate_sexpr `{lem : ExcludedMiddle} `{ua : Univalence}
        (hp : forall t h x, derivable_pt_lim (fun s => p s h x) t (p' t h x))
        (hc : forall t h, derivable_pt_lim (fun s => c s h) t (c' t h))
        (chat : R) (h : list X) : sexpr 1
      := sx_add (sx_mul (score_sexpr hp h) (sx_const chat))
           (sx_prim (prim_cost hc h) (sx_var surrogate_param)).

    Lemma surrogate_sexpr_eval `{lem : ExcludedMiddle} `{ua : Univalence}
        (hp : forall t h x, derivable_pt_lim (fun s => p s h x) t (p' t h x))
        (hc : forall t h, derivable_pt_lim (fun s => c s h) t (c' t h))
        (chat : R) (h : list X) (t : R)
      : sexpr_eval (surrogate_sexpr hp hc chat h) (fun _ => t) = graph_surrogate p c chat h t.
    Proof.
      unfold surrogate_sexpr, graph_surrogate. cbn. apply (ap (fun v => v * chat + c t h)).
      induction h as [| x h IH]; [reflexivity |]. cbn. rewrite IH. reflexivity.
    Qed.

    (** The backward pass of [Tensor/Backprop] on the surrogate, seed
        [1], read at the parameter. *)
    Definition graph_bprop `{lem : ExcludedMiddle} `{ua : Univalence}
        (hp : forall t h x, derivable_pt_lim (fun s => p s h x) t (p' t h x))
        (hc : forall t h, derivable_pt_lim (fun s => c s h) t (c' t h)) (θ : R) (h : list X) : R
      := sexpr_gradient (surrogate_sexpr hp hc (c θ h) h) (fun _ => θ) surrogate_param.

    Lemma score_sexpr_backward `{lem : ExcludedMiddle} `{ua : Univalence}
        (hp : forall t h x, derivable_pt_lim (fun s => p s h x) t (p' t h x)) (θ a : R) (h : list X)
      : sexpr_backward (score_sexpr hp h) (fun _ => θ) a surrogate_param
        = a * graph_score (p θ) (p' θ) h.
    Proof.
      revert a; induction h as [| x h IH]; intro a.
      - change (0 = a * 0). cring_paths.
      - change (a * (/ p θ h x * p' θ h x) * fbasis 1 (inr tt) surrogate_param
                + sexpr_backward (score_sexpr hp h) (fun _ => θ) a surrogate_param
                = a * (p' θ h x / p θ h x + graph_score (p θ) (p' θ) h)).
        rewrite IH, fbasis_at. cbn. cring_paths.
    Qed.

    Theorem graph_bprop_estimator `{lem : ExcludedMiddle} `{ua : Univalence}
        (hp : forall t h x, derivable_pt_lim (fun s => p s h x) t (p' t h x))
        (hc : forall t h, derivable_pt_lim (fun s => c s h) t (c' t h)) (θ : R) (h : list X)
      : graph_bprop hp hc θ h = graph_estimator (p θ) (p' θ) (c θ) (c' θ) h.
    Proof.
      unfold graph_bprop, sexpr_gradient, surrogate_sexpr, graph_estimator.
      change (sexpr_backward (score_sexpr hp h) (fun _ => θ) (1 * c θ h) surrogate_param
              + 0 + (1 * c' θ h) * fbasis 1 surrogate_param surrogate_param
              = graph_score (p θ) (p' θ) h * c θ h + c' θ h).
      rewrite (score_sexpr_backward hp).
      change (1 * c θ h * graph_score (p θ) (p' θ) h + 0 + 1 * c' θ h * 1
              = graph_score (p θ) (p' θ) h * c θ h + c' θ h).
      cring_paths.
    Qed.

    (** Certigrad's [bprop_spec] for the backward pass on the surrogate:
        its expectation is the derivative of the expected cost. *)
    Theorem graph_bprop_spec `{lem : ExcludedMiddle} `{ua : Univalence}
        (hp : forall t h x, derivable_pt_lim (fun s => p s h x) t (p' t h x))
        (hc : forall t h, derivable_pt_lim (fun s => c s h) t (c' t h)) (θ : R) (k : nat)
      : derivable_pt_lim (fun t => graph_expect p t k nil (c t)) θ
          (graph_expect p θ k nil (graph_bprop hp hc θ)).
    Proof.
      refine (transport (derivable_pt_lim _ θ) _
                (graph_expect_estimator p (p' θ) c (c' θ) θ (fun h x => Rlt_neq _ (hpos θ h x))
                   (fun h x => hp θ h x) (fun h => hc θ h) k)).
      apply graph_expect_ext; intro h. exact (graph_bprop_estimator hp hc θ h)^.
    Qed.

  End Backward.

End SurrogateBackprop.

(** * 2. Examples *)

Section Examples.

  Context `{Funext} {X : Type} `{Finite X}.

  Example surrogate_param_at : surrogate_param = inr tt := idpath.

  Context (p p' : R -> list X -> X -> R) (c c' : R -> list X -> R) (hpos : forall t h x, 0 < p t h x).

  Example prim_log_weight_der `{lem : ExcludedMiddle} `{ua : Univalence}
      (hp : forall t h x, derivable_pt_lim (fun s => p s h x) t (p' t h x))
      (h : list X) (x : X) (t : R)
    : prim_der (prim_log_weight p p' hpos hp h x) t = / p t h x * p' t h x
    := idpath.

  Example prim_cost_der `{lem : ExcludedMiddle} `{ua : Univalence}
      (hc : forall t h, derivable_pt_lim (fun s => c s h) t (c' t h)) (h : list X) (t : R)
    : prim_der (prim_cost c c' hc h) t = c' t h
    := idpath.

  Example score_sexpr_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (hp : forall t h x, derivable_pt_lim (fun s => p s h x) t (p' t h x)) (x : X)
    : score_sexpr p p' hpos hp (x :: nil)
      = sx_add (sx_prim (prim_log_weight p p' hpos hp nil x) (sx_var surrogate_param))
          (sx_const 0)
    := idpath.

  Example surrogate_sexpr_nil `{lem : ExcludedMiddle} `{ua : Univalence}
      (hp : forall t h x, derivable_pt_lim (fun s => p s h x) t (p' t h x))
      (hc : forall t h, derivable_pt_lim (fun s => c s h) t (c' t h)) (chat : R)
    : surrogate_sexpr p p' c c' hpos hp hc chat nil
      = sx_add (sx_mul (sx_const 0) (sx_const chat))
          (sx_prim (prim_cost c c' hc nil) (sx_var surrogate_param))
    := idpath.

  (** On the empty history only the cost is differentiated. *)
  Example graph_bprop_nil `{lem : ExcludedMiddle} `{ua : Univalence}
      (hp : forall t h x, derivable_pt_lim (fun s => p s h x) t (p' t h x))
      (hc : forall t h, derivable_pt_lim (fun s => c s h) t (c' t h)) (θ : R)
    : graph_bprop p p' c c' hpos hp hc θ nil = c' θ nil.
  Proof.
    unfold graph_bprop, sexpr_gradient.
    change (0 + 0 + 1 * c' θ nil * fbasis 1 surrogate_param surrogate_param
            = c' θ nil).
    rewrite fbasis_at. cbn. cring_paths.
  Qed.

End Examples.
