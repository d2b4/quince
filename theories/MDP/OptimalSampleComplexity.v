(** The optimal value with a generative model, by Bernstein's
    inequality. In the setting of [MDP/SampleComplexity], with [N = n + 1]
    draws at every pair, [MDP/OptimalVarianceBound]'s three conditions on
    the plug-in model [u] are events at each pair [(x, a)] for the target
    [r(x, a, ·) + γ V*_t] of [MDP/OptimalTarget]: its plug-in mean off the
    Bernstein radius at the true variance plus [η], the squared target's
    off by [τ₁], and its own off by [τ]. Their union over the pairs has
    probability at most
    [Σ_{(x,a)} (2e^{-L} + 2e^{-2Nτ₁²/B⁴} + 2e^{-Nτ²/(2B²)})], and off it
    [|V*_u - V*_t| ≤ √(2L/N) (√((1 + γ)/(1 - γ)) B
       + (√(τ₁ + 2Bτ + η) + γ τ/(1 - γ))/(1 - γ)) + 4BL/(3N(1 - γ))].

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: lemmas 2 (p. 9), 3 (p. 10, rendered), 5
    (p. 12) and 8 (p. 14), the events at the fixed [V*] and their union
    over the [N] state-action pairs. Differences: the paper's lemma 4 is replaced as in
    [MDP/SampleComplexityBernstein], and the bound is on the optimal
    values, not on lemma 8's optimal action values, and not yet on the
    iterates [Q_k] of theorem 1; its terms are the radii's, not lemma
    8's [ε'] of (20), whose parameters are MDP/OptimalSampleBudget's.

    Contents:
    1. The pair deviations as plug-in means
    2. The three event families and their union
    3. The optimal value off the union
    4. Examples

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Sqrt.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation
  Independence SubGaussian FiniteUnion.
From Quince.MDP Require Import Pmf PmfExpectation PmfVariance BellmanOptimal
  SampleComplexity SampleComplexityBernstein SampleComplexityBernsteinUnion
  PluginMean PairBernstein OptimalSimulation OptimalVarianceBound
  OptimalTarget.
Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section OptimalSampleComplexity.

  Context {Ω : Type} `{IsSigmaAlgebra Ω}
    (P : (Ω -> HProp) -> R).

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Context (n : nat) (Y : forall s, A s -> nat -> Ω -> X).

  Context (ρ : R) (hρ0 : 0 < ρ).

  Local Notation Vt := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation N := (INR (S n)).
  Local Notation B := (ρ * / (1 - γ)).
  Local Notation rad := (bernstein_radius γ n ρ).
  Local Notation pmd := (pair_mean_dev t n Y).

  #[local] Instance finite_pairs : Finite {x : X & A x} := finite_sigma A.

  Local Notation opt_target := (opt_target inh t reward γ hγ0 hγ1).
  Local Notation opt_var := (opt_var inh t reward γ hγ0 hγ1).
  Local Notation opt_target_bound h := (opt_target_bound inh t reward γ hγ0 hγ1 ρ h).

  (** * 1. The pair deviations as plug-in means *)

  Lemma pair_dev_plugin `{lem : ExcludedMiddle} `{ua : Univalence} (ω : Ω) (x : X) (a : A x)
    : pair_dev t (plugin n Y ω) reward γ Vt x a = pmd (opt_target x a) x a ω.
  Proof. exact (pair_dev_target inh t reward γ hγ0 hγ1 (plugin n Y ω) x a). Qed.

  (** * 2. The three event families and their union *)

  Local Notation sq := (fun x a y => opt_target x a y * opt_target x a y).

  Definition pair_bern_event `{lem : ExcludedMiddle} `{ua : Univalence} (η L : R) : Ω -> HProp
    := sup (fun p : {x : X & A x} =>
              abs_ge_event (pmd (opt_target p.1 p.2) p.1 p.2) (rad (opt_var p.1 p.2 + η) L)).

  Definition pair_sq_event `{lem : ExcludedMiddle} `{ua : Univalence} (τ : R) : Ω -> HProp
    := sup (fun p : {x : X & A x} => abs_ge_event (pmd (sq p.1 p.2) p.1 p.2) τ).

  Definition pair_bad_event `{lem : ExcludedMiddle} `{ua : Univalence} (τ : R) : Ω -> HProp
    := sup (fun p : {x : X & A x} => abs_ge_event (pmd (opt_target p.1 p.2) p.1 p.2) τ).

  Definition opt_union_event `{lem : ExcludedMiddle} `{ua : Univalence} (η L τ1 τ : R) : Ω -> HProp
    := pair_bern_event η L ⊔ (pair_sq_event τ1 ⊔ pair_bad_event τ).

  Local Notation mpd hm he g p τ := (measurable_abs_ge_pair_mean_dev P t n Y hm he g p.1 p.2 τ).

  Lemma measurable_opt_union_event `{lem : ExcludedMiddle} `{ua : Univalence}
    (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
    (hYe : forall s a (g : X -> R) k,
             expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
    (η L τ1 τ : R) : is_measurable (opt_union_event η L τ1 τ).
  Proof.
    apply measurable_join; [| apply measurable_join];
      exact (measurable_sup_finite _ (fun p => mpd hYm hYe _ p _)).
  Qed.

  Theorem prob_opt_union_event `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
    (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
    (hYe : forall s a (g : X -> R) k,
             expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
    (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
    (η L τ1 τ : R) (hη : 0 < η) (hL : 0 ≤ L) (hτ1 : 0 ≤ τ1)
    (hτ : 0 ≤ τ)
    : P (opt_union_event η L τ1 τ)
      ≤ fsum (fun _ : {x : X & A x} => 2 * exp (- L))
        + (fsum (fun _ : {x : X & A x} => 2 * exp (sq_exponent γ n ρ τ1))
           + fsum (fun _ : {x : X & A x} => 2 * exp (hoeffding_exponent γ n ρ τ))).
  Proof.
    pose proof (bound_pos γ hγ0 hγ1 ρ hρ0) as hB.
    assert (mB : is_measurable (pair_bern_event η L))
      by exact (measurable_sup_finite _ (fun p => mpd hYm hYe _ p _)).
    assert (mS : is_measurable (pair_sq_event τ1))
      by exact (measurable_sup_finite _ (fun p => mpd hYm hYe _ p _)).
    assert (m2 : is_measurable (pair_bad_event τ))
      by exact (measurable_sup_finite _ (fun p => mpd hYm hYe _ p _)).
    refine (Rle_trans _ _ _ (prob_join_le P _ _ mB (measurable_join _ _ mS m2)) _).
    refine (Rplus_le_compat _ _ _ _ _ (Rle_trans _ _ _ (prob_join_le P _ _ mS m2) _)).
    - refine (Rle_trans _ _ _ (prob_sup_finite_le P _ (fun p => mpd hYm hYe _ p _)) _).
      apply fsum_le. intros [x a].
      pose proof (pmf_variance_nonneg (t x a) (opt_target x a)).
      exact (prob_pair_mean_dev_bernstein P t n Y hYm hYi hYe (opt_target x a) x a B
               (Rlt_le_incl _ _ hB) (opt_target_bound hρ x a) (opt_var x a + η) L
               ltac:(unfold opt_var; linarith) ltac:(unfold opt_var; linarith) hL).
    - apply Rplus_le_compat.
      + refine (Rle_trans _ _ _ (prob_sup_finite_le P _ (fun p => mpd hYm hYe _ p _)) _).
        apply fsum_le. intros [x a].
        assert (hsq : forall y, (0 ≤ sq x a y) * (sq x a y ≤ B * B)).
        { intros y. split; [exact (Rle_0_sqr _) |].
          pose proof (opt_target_bound hρ x a y) as h.
          rewrite <- (Rabs_pos_eq _ (Rle_0_sqr (opt_target x a y))), Rabs_mult.
          pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (opt_target x a y)) h).
          pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hB) h). linarith. }
        refine (Rle_trans _ _ _ (prob_abs_ge_pair_mean_dev P t n Y hYm hYi hYe (sq x a) 0 (B * B)
                                   (Rmult_lt_0_compat _ _ hB hB) hsq x a τ1 hτ1) _).
        unfold sq_exponent. rewrite (ltac:(cring_paths) : B * B - 0 = B * B). exact (Rle_refl _).
      + refine (Rle_trans _ _ _ (prob_sup_finite_le P _ (fun p => mpd hYm hYe _ p _)) _).
        apply fsum_le. intros [x a].
        assert (hb : forall y, (- B ≤ opt_target x a y) * (opt_target x a y ≤ B)).
        { intros y. pose proof (opt_target_bound hρ x a y) as h.
          pose proof (Rle_abs (opt_target x a y)).
          pose proof (Rle_abs (- opt_target x a y)). rewrite Rabs_Ropp in *.
          split; linarith. }
        refine (Rle_trans _ _ _ (prob_abs_ge_pair_mean_dev P t n Y hYm hYi hYe (opt_target x a)
                                   (- B) B ltac:(linarith) hb x a τ hτ) _).
        unfold hoeffding_exponent.
        assert (e : - (2 * (N * (τ * τ))) / ((B - - B) * (B - - B))
                    = - (N * (τ * τ)) / (2 * (B * B))).
        { cfield_paths. repeat split; apply Rlt_neq; first [assumption | linarith]. }
        rewrite e. exact (Rle_refl _).
  Qed.

  Corollary prob_good_opt_union `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
    (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
    (hYe : forall s a (g : X -> R) k,
             expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
    (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
    (η L τ1 τ : R) (hη : 0 < η) (hL : 0 ≤ L) (hτ1 : 0 ≤ τ1)
    (hτ : 0 ≤ τ)
    : 1 - (fsum (fun _ : {x : X & A x} => 2 * exp (- L))
           + (fsum (fun _ : {x : X & A x} => 2 * exp (sq_exponent γ n ρ τ1))
              + fsum (fun _ : {x : X & A x} => 2 * exp (hoeffding_exponent γ n ρ τ))))
      ≤ P (complement (opt_union_event η L τ1 τ)).
  Proof.
    rewrite (prob_compl P _ (measurable_opt_union_event hYm hYe η L τ1 τ)).
    pose proof (prob_opt_union_event hYm hYi hYe hρ η L τ1 τ hη hL hτ1 hτ). linarith.
  Qed.

  (** * 3. The optimal value off the union *)

  Section OffUnion.

    Context (η L τ1 τ : R) (hη : 0 ≤ η) (ω : Ω).

    Local Notation u := (plugin n Y ω).

    (** The pair deviations at [V*_t] within the Bernstein radius. *)
    Lemma opt_union_dev `{lem : ExcludedMiddle} `{ua : Univalence} (hω : ~ opt_union_event η L τ1 τ ω)
      (x : X) (a : A x)
      : Rabs (pair_dev t u reward γ Vt x a) ≤ rad (opt_var x a + η) L.
    Proof.
      rewrite pair_dev_plugin.
      destruct (Rle_lt_dec (rad (opt_var x a + η) L) (Rabs (pmd (opt_target x a) x a ω)))
        as [l | l].
      - exact (Empty_rec (hω (tr (inl (tr ((x; a); l)))))).
      - exact (Rlt_le_incl _ _ l).
    Qed.

    (** The pair deviations at [V*_t] at most [τ]. *)
    Lemma opt_union_close `{lem : ExcludedMiddle} `{ua : Univalence} (hω : ~ opt_union_event η L τ1 τ ω)
      (x : X) (a : A x) : Rabs (pair_dev t u reward γ Vt x a) ≤ τ.
    Proof.
      rewrite pair_dev_plugin.
      destruct (Rle_lt_dec τ (Rabs (pmd (opt_target x a) x a ω))) as [l | l].
      - exact (Empty_rec (hω (tr (inr (tr (inr (tr ((x; a); l)))))))).
      - exact (Rlt_le_incl _ _ l).
    Qed.

    (** The variances under the two models differ by at most [τ₁ + 2 B τ]. *)
    Lemma opt_union_var `{lem : ExcludedMiddle} `{ua : Univalence} (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
      (hω : ~ opt_union_event η L τ1 τ ω) (x : X) (a : A x)
      : Rabs (opt_var x a + η - pmf_variance (u x a) (opt_target x a)) ≤ τ1 + 2 * B * τ + η.
    Proof.
      assert (hsq : Rabs (pmd (sq x a) x a ω) ≤ τ1).
      { destruct (Rle_lt_dec τ1 (Rabs (pmd (sq x a) x a ω))) as [l | l].
        - exact (Empty_rec (hω (tr (inr (tr (inl (tr ((x; a); l)))))))).
        - exact (Rlt_le_incl _ _ l). }
      pose proof (opt_union_close hω x a) as hd. rewrite pair_dev_plugin in hd.
      pose proof (pmf_variance_model (t x a) (u x a) (opt_target x a) B (opt_target_bound hρ x a))
        as h.
      rewrite (Rabs_minus_sym (pmf_expect (t x a) _)) in h.
      rewrite (Rabs_minus_sym (pmf_expect (t x a) (opt_target x a))) in h.
      change (Rabs (opt_var x a - pmf_variance (u x a) (opt_target x a))
              ≤ Rabs (pmd (sq x a) x a ω) + 2 * B * Rabs (pmd (opt_target x a) x a ω)) in h.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2
                                            (bound_pos γ hγ0 hγ1 ρ hρ0))) hd) as h2.
      set (v := opt_var x a) in *.
      set (v' := pmf_variance (u x a) (opt_target x a)) in *.
      rewrite (ltac:(cring_paths) : v + η - v' = (v - v') + η).
      refine (Rle_trans _ _ _ (Rabs_triang _ _) _). rewrite (Rabs_pos_eq _ hη).
      linarith.
    Qed.

    Lemma opt_union_var_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (x : X) (a : A x) : 0 ≤ opt_var x a + η.
    Proof. pose proof (pmf_variance_nonneg (t x a) (opt_target x a)). unfold opt_var. linarith. Qed.

  End OffUnion.

  Theorem plugin_opt_value_bernstein `{lem : ExcludedMiddle} `{ua : Univalence}
    (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (η L τ1 τ : R) (hη : 0 ≤ η) (hL : 0 ≤ L) (ω : Ω)
    (hω : ~ opt_union_event η L τ1 τ ω) (s : X)
    : Rabs (opt_value inh (plugin n Y ω) reward γ hγ0 hγ1 s - Vt s)
      ≤ sqrt (2 * L / N) * (sqrt ((1 + γ) * / (1 - γ)) * B
                            + (sqrt (τ1 + 2 * B * τ + η) + γ * (τ * / (1 - γ))) * / (1 - γ))
        + 4 * B * L / (3 * N) * / (1 - γ).
  Proof.
    exact (opt_value_variance_bound inh t (plugin n Y ω) reward γ hγ0 hγ1 n ρ hρ0 hρ
             (fun x a => opt_var x a + η) (opt_union_var_nonneg η hη)
             L _ τ hL (opt_union_dev η L τ1 τ ω hω) (opt_union_var η L τ1 τ hη ω hρ hω)
             (opt_union_close η L τ1 τ ω hω) s).
  Qed.

  (** * 4. Examples *)

  Example pair_bad_event_at `{lem : ExcludedMiddle} `{ua : Univalence} (τ : R) (ω : Ω) (x : X) (a : A x)
    (h : τ ≤ Rabs (pmd (opt_target x a) x a ω))
    : opt_union_event 0 0 0 τ ω.
  Proof. exact (tr (inr (tr (inr (tr ((x; a); h)))))). Qed.

  Example pair_sq_event_at `{lem : ExcludedMiddle} `{ua : Univalence} (τ : R) (ω : Ω) (x : X) (a : A x)
    (h : τ ≤ Rabs (pmd (sq x a) x a ω))
    : pair_sq_event τ ω.
  Proof. exact (tr ((x; a); h)). Qed.

  Example pair_bern_event_at `{lem : ExcludedMiddle} `{ua : Univalence} (η L : R) (ω : Ω) (x : X) (a : A x)
    (h : rad (opt_var x a + η) L ≤ Rabs (pmd (opt_target x a) x a ω))
    : pair_bern_event η L ω.
  Proof. exact (tr ((x; a); h)). Qed.

End OptimalSampleComplexity.
