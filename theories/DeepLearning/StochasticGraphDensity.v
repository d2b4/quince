(** Stochastic computation graphs with densities, and the
    score-function estimator under the integral. The graphs of
    [Tensor/StochasticGraph] are given by conditional weights [p t h x];
    here the next node's value lies in a measure space [(X, μ)] and
    [p t h x] is its density against [μ], so the expectation of [F] over
    [k] more nodes after the history [h] is an iterated integral
    ([density_expect]). Certigrad's preconditions become hypotheses:
    [GraphIntegralsExist] asks every integrand of the iterated integral
    to be integrable, and [GraphCanDiffUnderInts] asks the derivative of
    every integrand, by the product rule ([density_expect_deriv]), to be
    dominated near each parameter by an integrable function.

    With the weights and the cost derivable at every parameter, the
    expected cost is derivable with derivative [density_expect_deriv]
    ([density_expect_derivable]), by differentiation under the integral
    ([Measure/DerivableIntegral]) node by node. Where the densities at
    [θ] are nonzero and the cost and the estimator of [StochasticGraph]
    ([graph_estimator]) satisfy [GraphIntegralsExist] at [θ], that
    derivative is the expectation of the estimator
    ([density_expect_estimator]): Schulman, Heess, Weber and Abbeel's
    Theorem 1 for one cost node in the form of their (9), with
    integrals, and the statement of Certigrad's [bprop_spec] with its
    preconditions. Examples: the expectation and the derivative over
    one node, the derivative over none, and the two preconditions
    unfold to their statements.

    Original; Schulman, Heess, Weber and Abbeel, "Gradient estimation
    using stochastic computation graphs", arXiv 1506.05254v3, Theorem 1,
    (5), p. 6, and its proof in Appendix A, (7) to (9), p. 10, with
    integrals as there; Selsam, Liang and Dill, "Developing bug-free
    machine learning systems with formal mathematics" (ICML 2017, PMLR
    70), section 4.5 and Figure 5, p. 7, for the preconditions
    [IntegralsExist] and [CanDiffUnderInts]. Differences: one scalar
    parameter and one cost, as in [StochasticGraph]; each node's values
    lie in one measure space [X] with a density against [μ], and the
    score sums [p' / p] over every node, Schulman's (9); Schulman's (9)
    passes the derivative under the integral asking only that the
    integrand be differentiable, where here domination near each
    parameter is a hypothesis, as Certigrad's [CanDiffUnderInts] is;
    the weights and the cost are derivable at every parameter, since
    differentiation under an outer integral needs the inner derivative
    near [θ], where Figure 5's [GradsExist] asks at [θ]; the densities
    at [θ] are asked to be nonzero, since the score divides by them.

    Contents:
    1. Expectations as iterated integrals
    2. The derivative of the expected cost
    3. The derivative is the expectation of the estimator
    4. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Abs.
From Quince.Analysis Require Import Derivatives.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal Measure Integrable
  IntegralLinear DerivableIntegral.
From Quince.Tensor Require Import StochasticGraph.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section StochasticGraphDensity.

  Context `{HasTrChoice 0 nat} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  (** * 1. Expectations as iterated integrals *)

  (** The expectation of [F] over [k] more nodes after the history [h],
      with the densities [p] at the parameter [t]. *)
  Fixpoint density_expect `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : R -> list X -> X -> R) (t : R) (k : nat) (h : list X)
    (F : list X -> R) : R
    := match k with
       | O => F h
       | S k => integral mu (fun x => p t h x * density_expect p t k (x :: h) F)
       end.

  (** Certigrad's [IntegralsExist] for [F] at [t]: every integrand of
      the iterated integral is integrable. *)
  Definition GraphIntegralsExist `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : R -> list X -> X -> R) (t : R) (F : list X -> R) : Type
    := forall k h, IsIntegrable mu (fun x => p t h x * density_expect p t k (x :: h) F).

  (** The derivative of the expected cost at [t], by the product rule
      under each integral, with [p' t] and [c' t] the derivatives of the
      densities and the cost at [t]. *)
  Fixpoint density_expect_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      (p p' : R -> list X -> X -> R) (c c' : R -> list X -> R)
    (t : R) (k : nat) (h : list X) : R
    := match k with
       | O => c' t h
       | S k => integral mu (fun x => p' t h x * density_expect p t k (x :: h) (c t)
                                      + p t h x * density_expect_deriv p p' c c' t k (x :: h))
       end.

  (** Certigrad's [CanDiffUnderInts]: near each parameter, the
      derivative of every integrand is dominated by an integrable
      function. *)
  Definition GraphCanDiffUnderInts `{lem : ExcludedMiddle} `{ua : Univalence}
      (p p' : R -> list X -> X -> R) (c c' : R -> list X -> R)
    : Type
    := forall s k h,
        { delta : R & { g : X -> R & ((0 < delta) * IsIntegrable mu g
          * (forall s' x, Rabs (s' - s) < delta ->
              Rabs (p' s' h x * density_expect p s' k (x :: h) (c s')
                    + p s' h x * density_expect_deriv p p' c c' s' k (x :: h)) ≤ g x))%type } }.

  (** * 2. The derivative of the expected cost *)

  Section Deriv.

    Context (p p' : R -> list X -> X -> R) (c c' : R -> list X -> R).

    Theorem density_expect_derivable `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu}
        (hp : forall t h x, derivable_pt_lim (fun s => p s h x) t (p' t h x))
        (hc : forall t h, derivable_pt_lim (fun s => c s h) t (c' t h))
        (hint : forall t, GraphIntegralsExist p t (c t)) (hdiff : GraphCanDiffUnderInts p p' c c')
        (k : nat) (s : R) (h : list X)
      : derivable_pt_lim (fun t => density_expect p t k h (c t)) s
          (density_expect_deriv p p' c c' s k h).
    Proof.
      revert s h; induction k as [| k IH]; intros s h; [exact (hc s h) |].
      destruct (hdiff s k h) as [delta [g [[hdelta ig] hdom]]].
      exact (snd (derivable_integral mu
                    (fun t x => p t h x * density_expect p t k (x :: h) (c t))
                    (fun t x => p' t h x * density_expect p t k (x :: h) (c t)
                                + p t h x * density_expect_deriv p p' c c' t k (x :: h))
                    s (fun t => hint t k h)
                    (fun t x => derivable_pt_lim_mult _ _ t _ _ (hp t h x) (IH t (x :: h)))
                    g delta hdelta hdom)).
    Qed.

  End Deriv.

  (** * 3. The derivative is the expectation of the estimator *)

  Section Estimator.

    Context (p p' : R -> list X -> X -> R) (c c' : R -> list X -> R) (θ : R)
      (hp0 : forall h x, p θ h x <> 0).

    (** From a history [h], the score is counted after [h]. *)
    Lemma density_expect_deriv_from `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} (hint_c : GraphIntegralsExist p θ (c θ))
        (hint_e : GraphIntegralsExist p θ (graph_estimator (p θ) (p' θ) (c θ) (c' θ)))
        (k : nat) (h : list X)
      : density_expect_deriv p p' c c' θ k h
        = density_expect p θ k h (graph_estimator (p θ) (p' θ) (c θ) (c' θ))
          - graph_score (p θ) (p' θ) h * density_expect p θ k h (c θ).
    Proof.
      revert h; induction k as [| k IH]; intro h.
      - cbn. unfold graph_estimator. cring_paths.
      - cbn [density_expect_deriv density_expect].
        pose proof (hint_e k h) as ie. pose proof (hint_c k h) as ic.
        pose proof (integrable_measurable mu
                      (f := fun x => p θ h x * density_expect p θ k (x :: h) (c θ))).
        rewrite <- (integral_scal mu (graph_score (p θ) (p' θ) h)), <- integral_opp,
          <- (integral_plus mu).
        2-4: exact _.
        apply (ap (integral mu)), path_forall; intro x.
        rewrite IH. cbn [graph_score]. cfield_paths.
        intro e. destruct (hp0 h x e).
    Qed.

    (** Schulman et al.'s Theorem 1 in the form of their (9), with
        densities: the expectation of the estimator is the derivative
        of the expected cost. *)
    Theorem density_expect_estimator `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} (hint_c : GraphIntegralsExist p θ (c θ))
        (hint_e : GraphIntegralsExist p θ (graph_estimator (p θ) (p' θ) (c θ) (c' θ)))
      (hp : forall t h x, derivable_pt_lim (fun s => p s h x) t (p' t h x))
      (hc : forall t h, derivable_pt_lim (fun s => c s h) t (c' t h))
      (hint : forall t, GraphIntegralsExist p t (c t))
      (hdiff : GraphCanDiffUnderInts p p' c c') (k : nat)
      : derivable_pt_lim (fun t => density_expect p t k nil (c t)) θ
          (density_expect p θ k nil (graph_estimator (p θ) (p' θ) (c θ) (c' θ))).
    Proof.
      refine (transport (derivable_pt_lim _ θ) _
                (density_expect_derivable p p' c c' hp hc hint hdiff k θ nil)).
      rewrite (density_expect_deriv_from hint_c hint_e). cbn. cring_paths.
    Qed.

  End Estimator.

End StochasticGraphDensity.

(** * 4. Examples *)

Section Examples.

  Context {X : Type} `{Measurable X}
    (mu : (X -> HProp) -> ennreal).

  Example density_expect_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : R -> list X -> X -> R) (t : R) (F : list X -> R)
    : density_expect mu p t 1 nil F = integral mu (fun x => p t nil x * F (x :: nil))
    := idpath.

  Example density_expect_deriv_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (p p' : R -> list X -> X -> R) (c c' : R -> list X -> R)
    (t : R) (h : list X)
    : density_expect_deriv mu p p' c c' t 0 h = c' t h
    := idpath.

  Example density_expect_deriv_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (p p' : R -> list X -> X -> R) (c c' : R -> list X -> R)
    (t : R)
    : density_expect_deriv mu p p' c c' t 1 nil
      = integral mu (fun x => p' t nil x * c t (x :: nil) + p t nil x * c' t (x :: nil))
    := idpath.

  Example graph_integrals_exist_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : R -> list X -> X -> R) (t : R) (F : list X -> R)
    : GraphIntegralsExist mu p t F
      = forall k h, IsIntegrable mu (fun x => p t h x * density_expect mu p t k (x :: h) F)
    := idpath.

  Example graph_can_diff_under_ints_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (p p' : R -> list X -> X -> R) (c c' : R -> list X -> R)
    : GraphCanDiffUnderInts mu p p' c c'
      = forall s k h,
          { delta : R & { g : X -> R & ((0 < delta) * IsIntegrable mu g
            * (forall s' x, Rabs (s' - s) < delta ->
                Rabs (p' s' h x * density_expect mu p s' k (x :: h) (c s')
                      + p s' h x * density_expect_deriv mu p p' c c' s' k (x :: h)) ≤ g x))%type } }
    := idpath.

End Examples.
