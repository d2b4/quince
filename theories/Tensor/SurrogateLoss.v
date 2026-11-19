(** The surrogate loss of a stochastic computation graph. For the
    finitely-valued graphs of [Tensor/StochasticGraph], with weights
    [p t h x] and cost [c t h], the log-score of a history adds the
    logarithms of its nodes' weights ([graph_log_score]), and the
    surrogate loss of a history [h] at the parameter [t] is the
    log-score times the sampled cost [ĉ], held fixed, plus the cost
    ([graph_surrogate]). Where the weights at [θ] are positive, its
    derivative at [θ] with [ĉ = c θ h] is the score-function estimator
    of [StochasticGraph] ([graph_surrogate_deriv]), since the derivative
    of [ln p] is [p' / p]. So the expectation of any derivative of the
    surrogate is the derivative of the expected cost
    ([graph_surrogate_unbiased]): Schulman, Heess, Weber and Abbeel's
    Corollary 1. The backward pass on the surrogate is
    [Tensor/SurrogateBackprop]. Examples: the log-score and the
    surrogate of a one-node history unfold to their statements.

    Original; Schulman, Heess, Weber and Abbeel, "Gradient estimation
    using stochastic computation graphs", arXiv 1506.05254v3, Corollary
    1, p. 6. Differences: one scalar parameter and one cost, as in
    [StochasticGraph], so Schulman's [Q̂_w], the sampled costs
    downstream of [w], is the one sampled cost [ĉ] for every node, and
    the logarithms of every node's weight are summed, where Schulman
    sums over the stochastic nodes, the others' terms having derivative
    [0]; the weights at [θ] are asked to be positive, for the logarithm;
    the expectations are finite sums; the corollary's [E[∂L/∂θ]] is
    stated for any [D] that is the surrogate's derivative at [θ], since
    a derivative here is a relation.

    Contents:
    1. The surrogate loss
    2. Corollary 1: its derivative is the estimator
    3. Examples

    Layer: Tensor.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import List Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Analysis Require Import Derivatives Ln LnDerivative.
From Quince.Tensor Require Import StochasticGraph.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section SurrogateLoss.

  Context `{Funext} {X : Type} `{Finite X}.

  (** * 1. The surrogate loss *)

  (** The logarithms of the weights of a history's nodes, summed. *)
  Fixpoint graph_log_score `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : list X -> X -> R) (h : list X) : R
    := match h with
       | nil => 0
       | x :: h => ln (p h x) + graph_log_score p h
       end.

  (** Schulman et al.'s [L(Θ, S)] for one cost: the log-score at [t]
      times the sampled cost [ĉ], plus the cost at [t]. *)
  Definition graph_surrogate `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : R -> list X -> X -> R) (c : R -> list X -> R) (chat : R)
    (h : list X) (t : R) : R
    := graph_log_score (p t) h * chat + c t h.

  (** * 2. Corollary 1: its derivative is the estimator *)

  Section Deriv.

    Context (p : R -> list X -> X -> R) (p' : list X -> X -> R) (c : R -> list X -> R) (c' : list X -> R)
      (θ : R) (hpos : forall h x, 0 < p θ h x).

    Lemma graph_log_score_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
        (hp : forall h x, derivable_pt_lim (fun t => p t h x) θ (p' h x)) (h : list X)
      : derivable_pt_lim (fun t => graph_log_score (p t) h) θ (graph_score (p θ) p' h).
    Proof.
      induction h as [| x h IH].
      - exact (derivable_pt_lim_const 0 θ).
      - refine (transport (derivable_pt_lim _ θ) _
                  (derivable_pt_lim_plus _ _ θ _ _
                     (derivable_pt_lim_ln_comp _ θ _ (hpos h x) (hp h x)) IH)).
        cbn. cring_paths.
    Qed.

    (** With the sampled cost [ĉ = c θ h] held fixed, the surrogate's
        derivative at [θ] is the score-function estimator. *)
    Theorem graph_surrogate_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
        (hp : forall h x, derivable_pt_lim (fun t => p t h x) θ (p' h x))
        (hc : forall h, derivable_pt_lim (fun t => c t h) θ (c' h)) (h : list X)
      : derivable_pt_lim (graph_surrogate p c (c θ h) h) θ
          (graph_estimator (p θ) p' (c θ) c' h).
    Proof.
      refine (transport (derivable_pt_lim _ θ) _
                (derivable_pt_lim_plus _ _ θ _ _
                   (derivable_pt_lim_mult _ _ θ _ _ (graph_log_score_deriv hp h)
                      (derivable_pt_lim_const (c θ h) θ))
                   (hc h))).
      unfold graph_estimator. cring_paths.
    Qed.

    (** Schulman et al.'s Corollary 1, finitely many values: whatever
        [D h] is the derivative at [θ] of the surrogate of [h], its
        expectation is the derivative of the expected cost. *)
    Theorem graph_surrogate_unbiased `{lem : ExcludedMiddle} `{ua : Univalence}
        (hp : forall h x, derivable_pt_lim (fun t => p t h x) θ (p' h x))
        (hc : forall h, derivable_pt_lim (fun t => c t h) θ (c' h)) (k : nat) (D : list X -> R)
      (hD : forall h, derivable_pt_lim (graph_surrogate p c (c θ h) h) θ (D h))
      : derivable_pt_lim (fun t => graph_expect p t k nil (c t)) θ (graph_expect p θ k nil D).
    Proof.
      refine (transport (derivable_pt_lim _ θ) _
                (graph_expect_estimator p p' c c' θ (fun h x => Rlt_neq _ (hpos h x)) hp hc k)).
      apply graph_expect_ext; intro h.
      exact (uniqueness_limite _ θ _ _ (graph_surrogate_deriv hp hc h) (hD h)).
    Qed.

  End Deriv.

End SurrogateLoss.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} {X : Type} `{Finite X}.

  Example graph_log_score_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : list X -> X -> R) (x : X)
    : graph_log_score p (x :: nil) = ln (p nil x) + 0
    := idpath.

  Example graph_surrogate_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : R -> list X -> X -> R) (c : R -> list X -> R)
    (chat t : R) (x : X)
    : graph_surrogate p c chat (x :: nil) t = (ln (p t nil x) + 0) * chat + c t (x :: nil)
    := idpath.

End Examples.
