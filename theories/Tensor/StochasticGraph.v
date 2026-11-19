(** Stochastic computation graphs with finitely many values, and the
    score-function gradient estimator. A graph of [k] stochastic nodes
    with values in a finite type [X] is given in topological order by
    the conditional weight [p t h x] of the next node taking the value
    [x], given the parameter [t] and the history [h] of the earlier
    nodes' values, the latest first. A deterministic node is a function
    of the history and is folded into the weights after it and into the
    cost; a node's dependence on only some earlier nodes is a weight
    that ignores the others. The expectation of [F] over the graph,
    from a history [h], sums the weights node by node
    ([graph_expect]); for weights that form distributions
    ([IsGraphDist]) it is the expectation of [F] at the end of a run,
    and that of a constant is the constant ([graph_expect_const]). The
    cost [c t h] of a full history depends on the parameter too.

    With [p' h x] the derivative of [t ↦ p t h x] at [θ] and [c' h] that
    of [t ↦ c t h], the score of a history adds [p' / p] over its nodes
    ([graph_score]), and the estimator of a full history is
    [score · c θ + c'] ([graph_estimator]). Where every weight at [θ] is
    nonzero, its expectation is the derivative at [θ] of the expected
    cost ([graph_expect_estimator]): Schulman, Heess, Weber and Abbeel's
    Theorem 1 for one cost node in the form of their (9), and the
    statement of Certigrad's equation (3), with the estimator as
    [bprop]. The proof is the product rule node by node: the expectation
    is linear in [F] ([graph_expect_linear]), and a node's weight
    [p] times [p' / p] is [p']. Examples: the expectation over one node,
    the score of a one-value history, the estimator and the predicate
    unfold to their statements.

    Original; Schulman, Heess, Weber and Abbeel, "Gradient estimation
    using stochastic computation graphs", arXiv 1506.05254v3, Theorem 1,
    (5), p. 6, and its proof in Appendix A, (7) to (10), p. 10, with the
    integrals sums, as that proof says of discrete variables; Selsam,
    Liang and Dill, "Developing bug-free machine learning systems with
    formal mathematics" (ICML 2017, PMLR 70), section 4.2, equation (3),
    p. 5, and section 4.4, p. 6 ([bprop_spec]), for the statements.
    Differences: one scalar parameter and one cost, the sum of
    Schulman's costs; the score sums [p' / p] over every stochastic
    node, where Schulman sums [∂ log p] over the nodes [θ] influences
    deterministically, whose other terms are [0]; the weights at [θ]
    are asked to be nonzero, since the score divides by them; the
    values lie in a finite type, so the expectations are finite sums and
    Certigrad's integrability and differentiation-under-the-integral
    preconditions are not needed. The surrogate loss (Schulman's
    Corollary 1) is [Tensor/SurrogateLoss], and the backward pass on it
    [Tensor/SurrogateBackprop]; densities against a measure are
    [DeepLearning/StochasticGraphDensity].

    Contents:
    1. Graphs, expectations and distributions
    2. The score and the estimator
    3. The expectation of the estimator
    4. Examples

    Layer: Tensor.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Analysis Require Import Derivatives LineDerivative.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section StochasticGraph.

  Context `{Funext} {X : Type} `{Finite X}.

  (** * 1. Graphs, expectations and distributions *)

  (** The expectation of [F] over [k] more nodes after the history [h],
      with the weights [p] at the parameter [t]. *)
  Fixpoint graph_expect `{ua : Univalence}
      (p : R -> list X -> X -> R) (t : R) (k : nat) (h : list X)
    (F : list X -> R) : R
    := match k with
       | O => F h
       | S k => fsum (fun x => p t h x * graph_expect p t k (x :: h) F)
       end.

  Lemma graph_expect_succ `{ua : Univalence}
      (p : R -> list X -> X -> R) (t : R) (k : nat) (h : list X)
    (F : list X -> R)
    : graph_expect p t (S k) h F = fsum (fun x => p t h x * graph_expect p t k (x :: h) F).
  Proof. reflexivity. Qed.

  (** The weights at [t] form distributions: each is nonnegative and
      sums to 1. *)
  Definition IsGraphDist `{ua : Univalence} (p : R -> list X -> X -> R) (t : R) : Type
    := forall h, (forall x, 0 ≤ p t h x) * (fsum (p t h) = 1).

  Lemma graph_expect_ext `{ua : Univalence}
      (p : R -> list X -> X -> R) (t : R) (k : nat) (h : list X)
    (F G : list X -> R) (e : forall h', F h' = G h')
    : graph_expect p t k h F = graph_expect p t k h G.
  Proof. exact (ap (graph_expect p t k h) (path_forall _ _ e)). Qed.

  Lemma graph_expect_const `{ua : Univalence}
      (p : R -> list X -> X -> R) (t : R) (hd : IsGraphDist p t)
    (a : R) (k : nat) (h : list X)
    : graph_expect p t k h (fun _ => a) = a.
  Proof.
    revert h; induction k as [| k IH]; intro h; [reflexivity |].
    rewrite graph_expect_succ. refine (fsum_ext _ (fun x => a * p t h x) (fun x => _) @ _).
    - rewrite IH. cring_paths.
    - rewrite <- fsum_mult_l, (snd (hd h)). cring_paths.
  Qed.

  Lemma graph_expect_linear `{ua : Univalence}
      (p : R -> list X -> X -> R) (t : R) (k : nat) (h : list X)
    (F G : list X -> R) (a : R)
    : graph_expect p t k h (fun h' => F h' + a * G h')
      = graph_expect p t k h F + a * graph_expect p t k h G.
  Proof.
    revert h; induction k as [| k IH]; intro h; [reflexivity |].
    rewrite !graph_expect_succ, fsum_mult_l, <- fsum_plus. apply fsum_ext; intro x.
    rewrite IH. cring_paths.
  Qed.

  (** * 2. The score and the estimator *)

  (** The score of a history: [p' h x / p h x] summed over its nodes,
      with [p] and [p'] the weights and their derivatives at [θ]. *)
  Fixpoint graph_score `{lem : ExcludedMiddle} `{ua : Univalence}
      (p p' : list X -> X -> R) (h : list X) : R
    := match h with
       | nil => 0
       | x :: h => p' h x / p h x + graph_score p p' h
       end.

  (** The estimator of a full history: the score times the cost, plus
      the cost's own derivative. *)
  Definition graph_estimator `{lem : ExcludedMiddle} `{ua : Univalence}
      (p p' : list X -> X -> R) (c c' : list X -> R) (h : list X) : R
    := graph_score p p' h * c h + c' h.

  (** * 3. The expectation of the estimator *)

  Section Deriv.

    Context (p : R -> list X -> X -> R) (p' : list X -> X -> R) (c : R -> list X -> R) (c' : list X -> R)
      (θ : R) (hp0 : forall h x, p θ h x <> 0).

    (** From a history [h], the score is counted after [h]. *)
    Lemma graph_expect_deriv_from `{lem : ExcludedMiddle} `{ua : Univalence}
        (hp : forall h x, derivable_pt_lim (fun t => p t h x) θ (p' h x))
        (hc : forall h, derivable_pt_lim (fun t => c t h) θ (c' h)) (k : nat) (h : list X)
      : derivable_pt_lim (fun t => graph_expect p t k h (c t)) θ
          (graph_expect p θ k h (fun h' => (graph_score (p θ) p' h' - graph_score (p θ) p' h)
                                           * c θ h' + c' h')).
    Proof.
      revert h; induction k as [| k IH]; intro h.
      - cbn. refine (transport (derivable_pt_lim _ θ) _ (hc h)). cring_paths.
      - rewrite graph_expect_succ.
        refine (transport (derivable_pt_lim _ θ) _
                       (derivable_pt_lim_fsum _ _ θ (fun x =>
                          derivable_pt_lim_mult _ _ θ _ _ (hp h x) (IH (x :: h))))).
        apply fsum_ext; intro x.
        refine (_ @ ap (fun v => p θ h x * v)
                  (graph_expect_ext _ _ _ _ _
                     (fun h' => ((graph_score (p θ) p' h' - graph_score (p θ) p' (x :: h))
                                 * c θ h' + c' h') + (p' h x / p θ h x) * c θ h') _)^).
        + rewrite graph_expect_linear. cbn. cfield_paths.
          intro e. destruct (hp0 h x e).
        + intro h'. cbn. cring_paths.
    Qed.

    (** Schulman et al.'s Theorem 1 in the form of their (9), finitely
        many values: the expectation of the estimator is the derivative
        of the expected cost. *)
    Theorem graph_expect_estimator `{lem : ExcludedMiddle} `{ua : Univalence}
        (hp : forall h x, derivable_pt_lim (fun t => p t h x) θ (p' h x))
        (hc : forall h, derivable_pt_lim (fun t => c t h) θ (c' h)) (k : nat)
      : derivable_pt_lim (fun t => graph_expect p t k nil (c t)) θ
          (graph_expect p θ k nil (graph_estimator (p θ) p' (c θ) c')).
    Proof.
      refine (transport (derivable_pt_lim _ θ) _ (graph_expect_deriv_from hp hc k nil)).
      apply graph_expect_ext; intro h'. unfold graph_estimator. cbn. cring_paths.
    Qed.

  End Deriv.

End StochasticGraph.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} {X : Type} `{Finite X}.

  Example graph_expect_one `{ua : Univalence} (p : R -> list X -> X -> R) (t : R) (F : list X -> R)
    : graph_expect p t 1 nil F = fsum (fun x => p t nil x * F (x :: nil))
    := idpath.

  Example isgraphdist_at `{ua : Univalence} (p : R -> list X -> X -> R) (t : R)
    : IsGraphDist p t = forall h, (forall x, 0 ≤ p t h x) * (fsum (p t h) = 1)
    := idpath.

  Example graph_score_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (p p' : list X -> X -> R) (x : X)
    : graph_score p p' (x :: nil) = p' nil x / p nil x + 0
    := idpath.

  Example graph_estimator_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (p p' : list X -> X -> R) (c c' : list X -> R) (h : list X)
    : graph_estimator p p' c c' h = graph_score p p' h * c h + c' h
    := idpath.

End Examples.
