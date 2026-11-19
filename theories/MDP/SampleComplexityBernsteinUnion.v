(** The union bound for the Bernstein route to policy evaluation with a
    generative model. In the setting of [MDP/SampleComplexityBernstein],
    three families of events, one per state, are bad: the plug-in backup
    outside the Bernstein radius at [σ_V + η]; the plug-in mean of the
    squared backup target more than [τ₁] from its true mean (Hoeffding
    through [MDP/PluginMean], the squares lying in [[0, B²]]); and the
    plug-in backup more than [τ₂] from the true one (the bad event of
    [MDP/SampleComplexity]).
    Their union has probability at most
    [|X| (2 e^{-L} + 2 e^{-2 N τ₁² / B⁴} + 2 e^{-N τ₂² / (2 B²)})], and
    off it, for every state,
    [|V̂ - V| ≤ √(2L/N) (√((1 + γ)/(1 - γ)) B + (√e₁ + γ e₂)/(1 - γ))
     + 4BL/(3N(1 - γ))] with [e₁ = τ₁ + 2 B τ₂ + η] and
    [e₂ = τ₂ / (1 - γ)]. The variance error [e₁] comes from comparing
    the two models' variances of the backup target through their first
    two moments.

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: the union bounds that close the proofs of
    lemma 4 (Hoeffding on the variance, p. 11) and lemma 5 (Bernstein,
    p. 12), on the way to theorem 1 (pp. 6–7), here for the value of one
    decision rule.
    Differences: the paper's lemma 4 is replaced by the three comparisons
    of docs/hints/15-mdp.md's "Sample complexity (b)", steps 3–5, and the
    events are this file's; the constants are not the paper's.

    Contents:
    1. The three event families and their union
    2. The plug-in value off the union
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs
  AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Sqrt.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation
  Independence SubGaussian FiniteUnion.
From Quince.MDP Require Import Pmf PmfExpectation PmfVariance Mdp
  PerformanceDifference TotalVariance SampleComplexity
  SampleComplexityBernstein PluginMean.
Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
Section SampleComplexityBernsteinUnion.

  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R).

  Context {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : DecRule (A := A)).

  Context (n : nat) (Y : forall s, A s -> nat -> Ω -> X).

  Context (ρ : R) (hρ0 : 0 < ρ).

  Local Notation V := (ltv t reward σ γ hγ0 hγ1).
  Local Notation N := (INR (S n)).
  Local Notation B := (ρ * / (1 - γ)).
  Local Notation dev := (deviation t reward γ hγ0 hγ1 σ n Y).
  Local Notation sv := (step_var t reward γ hγ0 hγ1 σ).
  Local Notation tg := (target t reward γ hγ0 hγ1 σ).
  Local Notation rad := (bernstein_radius γ n ρ).
  Local Notation mean_dev := (mean_dev t σ n Y).

  (** * 1. The three event families and their union *)

  Local Notation sq := (fun s y => tg s y * tg s y).

  Definition bern_event `{lem : ExcludedMiddle} `{ua : Univalence} (η L : R) : Ω -> HProp
    := sup (fun s => abs_ge_event (dev s) (rad (sv s + η) L)).

  Definition sq_event `{lem : ExcludedMiddle} `{ua : Univalence}
      (τ : R) : Ω -> HProp := sup (fun s => abs_ge_event (mean_dev sq s) τ).

  Definition sq_exponent `{lem : ExcludedMiddle} `{ua : Univalence}
      (τ : R) : R := - (2 * (N * (τ * τ))) / ((B * B) * (B * B)).

  Local Notation bad2 := (bad_event t reward γ hγ0 hγ1 σ n Y).

  Definition union_event `{lem : ExcludedMiddle} `{ua : Univalence} (η L τ1 τ2 : R) : Ω -> HProp
    := bern_event η L ⊔ (sq_event τ1 ⊔ bad2 τ2).

  Lemma measurable_union_event `{lem : ExcludedMiddle} `{ua : Univalence}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (η L τ1 τ2 : R) : is_measurable (union_event η L τ1 τ2).
  Proof.
    apply measurable_join; [| apply measurable_join].
    - exact (measurable_sup_finite _ (fun s => measurable_abs_ge_deviation P t reward γ hγ0 hγ1
                                                σ n Y hYm hYe s _)).
    - exact (measurable_sup_finite _ (fun s => measurable_abs_ge_mean_dev P t σ n Y hYm hYe sq s τ1)).
    - exact (measurable_bad_event P t reward γ hγ0 hγ1 σ n Y hYm hYe τ2).
  Qed.

  Theorem prob_union_event `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
      (η L τ1 τ2 : R) (hη : 0 < η) (hL : 0 ≤ L) (hτ1 : 0 ≤ τ1)
    (hτ2 : 0 ≤ τ2)
    : P (union_event η L τ1 τ2)
      ≤ fsum (fun _ : X => 2 * exp (- L))
        + (fsum (fun _ : X => 2 * exp (sq_exponent τ1))
           + fsum (fun _ : X => 2 * exp (hoeffding_exponent γ n ρ τ2))).
  Proof.
    pose proof (bound_pos γ hγ0 hγ1 ρ hρ0) as hB.
    assert (mB : forall τ, is_measurable (bern_event η τ)).
    { intro τ. exact (measurable_sup_finite _ (fun s => measurable_abs_ge_deviation P t reward γ
                                                         hγ0 hγ1 σ n Y hYm hYe s _)). }
    assert (mS : is_measurable (sq_event τ1))
      by exact (measurable_sup_finite _ (fun s => measurable_abs_ge_mean_dev P t σ n Y hYm hYe sq s τ1)).
    pose proof (measurable_bad_event P t reward γ hγ0 hγ1 σ n Y hYm hYe τ2) as m2.
    refine (Rle_trans _ _ _ (prob_join_le P _ _ (mB L) (measurable_join _ _ mS m2)) _).
    refine (Rplus_le_compat _ _ _ _ _ (Rle_trans _ _ _ (prob_join_le P _ _ mS m2) _)).
    - refine (Rle_trans _ _ _ (prob_sup_finite_le P _ _) _).
      + intro s. exact (measurable_abs_ge_deviation P t reward γ hγ0 hγ1 σ n Y hYm hYe s _).
      + apply fsum_le. intros s.
        refine (prob_dev_bernstein P t reward γ hγ0 hγ1 σ n Y ρ hρ0 hYm hYi hYe hρ s _ L _ _ hL).
        * pose proof (step_var_nonneg t reward γ hγ0 hγ1 σ s). linarith.
        * pose proof (step_var_nonneg t reward γ hγ0 hγ1 σ s). linarith.
    - refine (Rplus_le_compat _ _ _ _ _ (prob_bad_event P t reward γ hγ0 hγ1 σ n Y ρ hρ0 hYm
                                         hYi hYe hρ τ2 hτ2)).
      refine (Rle_trans _ _ _ (prob_sup_finite_le P _ (fun s => measurable_abs_ge_mean_dev P t σ n Y hYm hYe sq s τ1))
                _).
      apply fsum_le. intros s.
      assert (hsq : forall s y, (0 ≤ sq s y) * (sq s y ≤ B * B)).
      { intros x y. split; [exact (Rle_0_sqr _) |].
        pose proof (backup_target_bound t reward γ hγ0 hγ1 σ ρ hρ x y) as h.
        change (Rabs (tg x y) ≤ B) in h.
        rewrite <- (Rabs_pos_eq _ (Rle_0_sqr (tg x y))), Rabs_mult.
        pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (tg x y)) h).
        pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hB) h). linarith. }
      refine (Rle_trans _ _ _ (prob_abs_ge_mean_dev P t σ n Y hYm hYi hYe sq 0 (B * B) (Rmult_lt_0_compat _ _ hB hB)
                                 hsq s τ1 hτ1) _).
      unfold sq_exponent. rewrite (ltac:(cring_paths) : B * B - 0 = B * B). exact (Rle_refl _).
  Qed.

  (** * 2. The plug-in value off the union *)

  Theorem plugin_value_bernstein `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (η L τ1 τ2 : R) (hη : 0 ≤ η) (hL : 0 ≤ L) (ω : Ω)
    (hω : ~ union_event η L τ1 τ2 ω) (s : X)
    : Rabs (ltv (plugin n Y ω) reward σ γ hγ0 hγ1 s - V s)
      ≤ sqrt (2 * L / N) * (sqrt ((1 + γ) * / (1 - γ)) * B
                            + (sqrt (τ1 + 2 * B * τ2 + η) + γ * (τ2 * / (1 - γ))) * / (1 - γ))
        + 4 * B * L / (3 * N) * / (1 - γ).
  Proof.
    assert (n2 : ~ bad2 τ2 ω) by (intro b; exact (hω (tr (inr (tr (inr b)))))).
    assert (hdev : forall x, Rabs (dev x ω) ≤ rad (sv x + η) L).
    { intro x. destruct (Rle_lt_dec (rad (sv x + η) L) (Rabs (dev x ω))) as [l | l].
      - exact (Empty_rec (hω (tr (inl (tr (x; l)))))).
      - exact (Rlt_le_incl _ _ l). }
    assert (hsq : forall x, Rabs (mean_dev sq x ω) ≤ τ1).
    { intro x. destruct (Rle_lt_dec τ1 (Rabs (mean_dev sq x ω))) as [l | l].
      - exact (Empty_rec (hω (tr (inr (tr (inl (tr (x; l)))))))).
      - exact (Rlt_le_incl _ _ l). }
    assert (hd2 : forall x, Rabs (dev x ω) ≤ τ2).
    { intro x. destruct (Rle_lt_dec τ2 (Rabs (dev x ω))) as [l | l].
      - exact (Empty_rec (n2 (tr (x; l)))).
      - exact (Rlt_le_incl _ _ l). }
    (** The variances under the two models differ by at most [τ₁ + 2 B τ₂]. *)
    assert (he1 : forall x, Rabs (sv x + η - pmf_variance (plugin n Y ω x (σ x)) (tg x))
                            ≤ τ1 + 2 * B * τ2 + η).
    { intro x.
      pose proof (pmf_variance_model (t x (σ x)) (plugin n Y ω x (σ x)) (tg x) B
                    (backup_target_bound t reward γ hγ0 hγ1 σ ρ hρ x)) as h.
      change (sv x) with (pmf_variance (t x (σ x)) (tg x)).
      rewrite (Rabs_minus_sym (pmf_expect (t x (σ x)) _)) in h.
      rewrite (Rabs_minus_sym (pmf_expect (t x (σ x)) (tg x))) in h.
      change (Rabs (pmf_variance (t x (σ x)) (tg x) - pmf_variance (plugin n Y ω x (σ x)) (tg x))
              ≤ Rabs (mean_dev sq x ω) + 2 * B * Rabs (dev x ω)) in h.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2
                                            (bound_pos γ hγ0 hγ1 ρ hρ0))) (hd2 x)) as h2.
      set (u := pmf_variance (t x (σ x)) (tg x)) in *.
      set (u' := pmf_variance (plugin n Y ω x (σ x)) (tg x)) in *.
      rewrite (ltac:(cring_paths) : u + η - u' = (u - u') + η).
      refine (Rle_trans _ _ _ (Rabs_triang _ _) _). rewrite (Rabs_pos_eq _ hη).
      pose proof (hsq x). linarith. }
    exact (plugin_value_variance_bound_at t reward γ hγ0 hγ1 σ n Y ρ hρ0 hρ (fun x => sv x + η)
             (fun x => ltac:(pose proof (step_var_nonneg t reward γ hγ0 hγ1 σ x); linarith))
             ω L _ _ hL hdev he1 (plugin_value_accurate t reward γ hγ0 hγ1 σ n Y τ2 ω n2) s).
  Qed.

  Corollary prob_good_union `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
      (η L τ1 τ2 : R) (hη : 0 < η) (hL : 0 ≤ L) (hτ1 : 0 ≤ τ1)
    (hτ2 : 0 ≤ τ2)
    : 1 - (fsum (fun _ : X => 2 * exp (- L))
           + (fsum (fun _ : X => 2 * exp (sq_exponent τ1))
              + fsum (fun _ : X => 2 * exp (hoeffding_exponent γ n ρ τ2))))
      ≤ P (complement (union_event η L τ1 τ2)).
  Proof.
    rewrite (prob_compl P _ (measurable_union_event hYm hYe η L τ1 τ2)).
    pose proof (prob_union_event hYm hYi hYe hρ η L τ1 τ2 hη hL hτ1 hτ2). linarith.
  Qed.

  (** * 3. Examples *)

  (** At accuracy 0 the exponent is 0, and the bound [2 |X|] says nothing. *)
  Example sq_exponent_zero `{lem : ExcludedMiddle} `{ua : Univalence} : sq_exponent 0 = 0.
  Proof. unfold sq_exponent. cring_paths. Qed.

  Example bern_event_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (η L : R) (ω : Ω) (s : X) (h : rad (sv s + η) L ≤ Rabs (dev s ω))
    : union_event η L 0 0 ω.
  Proof. exact (tr (inl (tr (s; h)))). Qed.

  Example sq_event_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (τ : R) (ω : Ω) (s : X) (h : τ ≤ Rabs (mean_dev sq s ω)) : sq_event τ ω.
  Proof. exact (tr (s; h)). Qed.

End SampleComplexityBernsteinUnion.
