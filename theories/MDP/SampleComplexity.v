(** Policy evaluation with a generative model. A generative model draws,
    for every state [s] and action [a], next states
    [Y s a 0, ..., Y s a n] on a probability space [Ω]: for each
    function [g] on the states the draws [g (Y s a k)] are measurable,
    independent, and have expectation [E_{t(s, a)} g]. The plug-in model
    at [ω] moves from [s] under [a] to the empirical distribution of the
    draws [Y s a k ω]. Fix a decision rule [σ] and a reward bounded by
    [ρ > 0], and write [B = ρ / (1 - γ)]. The one-step backup of the
    true value [V] at [s] under the plug-in model is a sample mean of
    [N = n + 1] independent draws in [[-B, B]] whose expectation is the
    true backup, so by Hoeffding it is [τ] away from it with probability
    at most [2 exp(-N τ² / (2 B²))]; by the union bound over the finitely
    many states, some backup is [τ] away with probability at most [|X|]
    times that. Off that event the simulation lemma bounds the plug-in
    value: [|V̂(s) - V(s)| ≤ τ / (1 - γ)] at every state. So
    [N ≥ 2 B² log(2 |X| / δ) / τ²] draws per state make the plug-in
    value [τ / (1 - γ)]-accurate with probability at least [1 - δ]. The
    bad event is measurable; the plug-in value need not be, and is
    bounded pointwise off the event.

    Original, following Agarwal, Jiang, Kakade and Sun, *Reinforcement
    Learning: Theory and Algorithms*, chapter 2, for the generative model
    and the plug-in estimate, here for the value of one decision rule,
    where the true value is a fixed function and Hoeffding applies to
    each backup directly; nothing copied.

    Contents:
    1. The plug-in model
    2. Backups as centred sums
    3. The bad event and its probability
    4. Accuracy off the bad event
    5. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Ring Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  MarkovIntegral SubGaussian Hoeffding FiniteSpace FiniteUnion.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanResidual PerformanceDifference
  EmpiricalPmf.
Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
Section SampleComplexity.

  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R).

  Context {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : DecRule (A := A)).

  (** The generative model: [n + 1] draws at every state and action. *)
  Context (n : nat) (Y : forall s, A s -> nat -> Ω -> X).

  Local Notation V := (ltv t reward σ γ hγ0 hγ1).
  Local Notation N := (INR (S n)).

  (** * 1. The plug-in model *)

  Definition plugin `{lem : ExcludedMiddle} `{ua : Univalence}
      (ω : Ω) (s : X) (a : A s) : Pmf X := emp_pmf n (fun k => Y s a k ω).

  (** The target of the backup at [s]. *)
  Definition target `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) (y : X) : R := reward s (σ s) y + γ * V y.

  Definition draw `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) (k : nat) (ω : Ω) : R := target s (Y s (σ s) k ω).

  Definition deviation `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) (ω : Ω) : R
    := backup t reward γ hγ0 hγ1 σ (plugin ω) s - backup t reward γ hγ0 hγ1 σ t s.

  (** * 2. Backups as centred sums *)

  Lemma deviation_centred `{lem : ExcludedMiddle} `{ua : Univalence}
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (s : X) (ω : Ω)
    : deviation s ω = / N * centred_sum P (draw s) (S n) ω.
  Proof.
    unfold deviation, backup, plugin, centred_sum.
    rewrite emp_pmf_expect, sum_range_minus.
    assert (e : sum_range (fun k => expectation P (draw s k)) (S n)
                = sum_range (fun _ => pmf_expect (t s (σ s)) (target s)) (S n)).
    { apply fold_range_ext. intros k _. exact (hYe s (σ s) (target s) k). }
    rewrite e, sum_range_const, <- INR_of_nat.
    pose proof (Rinv_l_left _ (Rlt_neq _ (INR_S_pos n))) as u.
    set (c := pmf_expect (t s (σ s)) _).
    set (m := sum_range _ (S n)).
    refine (_ @ ap (fun z => / N * m - z * c) u^ @ _); cring_paths.
  Qed.

  (** * 3. The bad event and its probability *)

  Context (ρ : R) (hρ0 : 0 < ρ).

  Local Notation B := (ρ * / (1 - γ)).

  Lemma bound_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < B.
  Proof.
    assert (q : 0 < 1 - γ) by linarith. exact (Rmult_lt_0_compat _ _ hρ0 (Rinv_pos _ q)).
  Qed.

  Lemma bound_lt `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) : - B < B.
  Proof. pose proof bound_pos. linarith. Qed.

  Lemma draw_between `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ)
      (s : X) (k : nat) (ω : Ω) : (- B ≤ draw s k ω) * (draw s k ω ≤ B).
  Proof.
    pose proof (backup_target_bound t reward γ hγ0 hγ1 σ ρ hρ s (Y s (σ s) k ω)) as h.
    unfold draw, target. set (z := reward _ _ _ + _) in *. clearbody z.
    pose proof (Rabs_opp_le z). pose proof (Rle_abs z). split; linarith.
  Qed.

  Definition bad_event `{lem : ExcludedMiddle} `{ua : Univalence}
      (τ : R) : Ω -> HProp := sup (fun s => abs_ge_event (deviation s) τ).

  Lemma abs_ge_deviation `{lem : ExcludedMiddle} `{ua : Univalence}
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (s : X) (τ : R)
    : abs_ge_event (deviation s) τ = abs_ge_event (centred_sum P (draw s) (S n)) (N * τ).
  Proof.
    pose proof (INR_S_pos n) as hN. pose proof (Rinv_l_left _ (Rlt_neq _ hN)) as u.
    assert (e : forall ω, Rabs (centred_sum P (draw s) (S n) ω) = N * Rabs (deviation s ω)).
    { intros ω. rewrite (deviation_centred hYe), Rabs_mult, (Rabs_pos_eq (/ N)).
      - set (c := Rabs _). refine (_ @ ap (fun z => z * c) u^ @ _); cring_paths.
      - exact (Rlt_le_incl _ _ (Rinv_pos _ hN)). }
    apply path_subset; intros ω; cbn; rewrite e.
    - intros h. exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hN) h).
    - intros h. pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hN)) h) as h'.
      change (/ N * (N * τ) ≤ / N * (N * Rabs (deviation s ω))) in h'.
      assert (k : forall x, / N * (N * x) = x).
      { intros x. refine (_ @ ap (fun z => z * x) u @ _); cring_paths. }
      rewrite !k in h'. exact h'.
  Qed.

  Definition hoeffding_exponent `{lem : ExcludedMiddle} `{ua : Univalence}
      (τ : R) : R := - (N * (τ * τ)) / (2 * (B * B)).

  Lemma measurable_abs_ge_deviation `{lem : ExcludedMiddle} `{ua : Univalence}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (s : X) (τ : R)
    : is_measurable (abs_ge_event (deviation s) τ).
  Proof.
    rewrite (abs_ge_deviation hYe).
    pose proof (measurable_centred_sum P (draw s) (fun k => hYm s (σ s) (target s) k) (S n)).
    exact (measurable_ge_event (fun ω => Rabs (centred_sum P (draw s) (S n) ω)) _).
  Qed.

  Lemma prob_abs_ge_deviation `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (s : X) (τ : R) (hτ : 0 ≤ τ)
    : P (abs_ge_event (deviation s) τ) ≤ 2 * exp (hoeffding_exponent τ).
  Proof.
    pose proof (INR_S_pos n) as hN. pose proof bound_pos as hB.
    assert (w : hoeffding_width (fun _ => - B) (fun _ => B) (S n) = N * ((B + B) * (B + B))).
    { unfold hoeffding_width. rewrite sum_range_const, <- INR_of_nat. cring_paths. }
    assert (hw : 0 < hoeffding_width (fun _ => - B) (fun _ => B) (S n)).
    { rewrite w. pose proof (Rmult_lt_0_compat _ _ hB hB). apply (Rmult_lt_0_compat _ _ hN).
      apply Rmult_lt_0_compat; linarith. }
    rewrite (abs_ge_deviation hYe).
    refine (Rle_trans _ _ _ (hoeffding_abs P (draw s) (fun k => hYm s (σ s) (target s) k)
                               (hYi s (σ s) (target s)) (fun _ => - B) (fun _ => B) bound_lt
                               (draw_between hρ s) (S n) hw (N * τ)
                               (Rmult_le_pos _ _ (Rlt_le_incl _ _ hN) hτ)) _).
    rewrite w. unfold hoeffding_exponent.
    set (b := B) in *. clearbody b. set (m := N) in *. clearbody m.
    assert (e : - (2 * (m * τ * (m * τ))) / (m * ((b + b) * (b + b)))
                = - (m * (τ * τ)) / (2 * (b * b))).
    { cfield_paths. repeat split; apply Rlt_neq; repeat apply Rmult_lt_0_compat;
        first [assumption | exact Rlt_0_2 | linarith]. }
    rewrite e. exact (Rle_refl _).
  Qed.

  Theorem measurable_bad_event `{lem : ExcludedMiddle} `{ua : Univalence}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (τ : R) : is_measurable (bad_event τ).
  Proof. exact (measurable_sup_finite _ (fun s => (measurable_abs_ge_deviation hYm hYe) s τ)). Qed.

  Theorem prob_bad_event `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (τ : R) (hτ : 0 ≤ τ)
    : P (bad_event τ) ≤ fsum (fun _ : X => 2 * exp (hoeffding_exponent τ)).
  Proof.
    refine (Rle_trans _ _ _ (prob_sup_finite_le P _ (fun s => (measurable_abs_ge_deviation hYm hYe) s τ)) _).
    apply fsum_le. intros s. exact (prob_abs_ge_deviation hYm hYi hYe hρ s τ hτ).
  Qed.

  (** * 4. Accuracy off the bad event *)

  Theorem plugin_value_accurate `{lem : ExcludedMiddle} `{ua : Univalence}
      (τ : R) (ω : Ω) (hω : ~ bad_event τ ω) (s : X)
    : Rabs (ltv (plugin ω) reward σ γ hγ0 hγ1 s - V s) ≤ τ * / (1 - γ).
  Proof.
    rewrite (simulation t (plugin ω) reward γ hγ0 hγ1 σ s).
    apply disc_expect_abs_bound. intros x.
    destruct (Rle_lt_dec τ (Rabs (deviation x ω))) as [l | l].
    - exact (Empty_rec (hω (tr (x; l)))).
    - exact (Rlt_le_incl _ _ l).
  Qed.

  (** With probability at least [1 - |X| · 2 exp(-N τ² / (2 B²))] the
      draws fall outside the bad event, where the plug-in value is
      [τ / (1 - γ)]-accurate. *)
  Corollary prob_good_event `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (τ : R) (hτ : 0 ≤ τ)
    : 1 - fsum (fun _ : X => 2 * exp (hoeffding_exponent τ)) ≤ P (complement (bad_event τ)).
  Proof.
    rewrite (prob_compl P _ (measurable_bad_event hYm hYe τ)). pose proof (prob_bad_event hYm hYi hYe hρ τ hτ). linarith.
  Qed.

  Corollary plugin_value_accurate_good `{lem : ExcludedMiddle} `{ua : Univalence}
      (τ : R) (ω : Ω) (hω : complement (bad_event τ) ω) (s : X)
    : Rabs (ltv (plugin ω) reward σ γ hγ0 hγ1 s - V s) ≤ τ * / (1 - γ).
  Proof. exact (plugin_value_accurate τ ω hω s). Qed.

  (** * 5. Examples *)

  (** The plug-in expectation is the sample mean of the draws. *)
  Example plugin_expect `{lem : ExcludedMiddle} `{ua : Univalence}
      (ω : Ω) (s : X) (a : A s) (f : X -> R)
    : pmf_expect (plugin ω s a) f = / N * sum_range (fun k => f (Y s a k ω)) (S n).
  Proof. exact (emp_pmf_expect n _ f). Qed.

  Example draw_target `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) (k : nat) (ω : Ω)
    : draw s k ω = reward s (σ s) (Y s (σ s) k ω) + γ * V (Y s (σ s) k ω).
  Proof. reflexivity. Qed.

  (** At accuracy 0 the exponent is 0, and the bound [2 |X|] says nothing. *)
  Example hoeffding_exponent_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      : hoeffding_exponent 0 = 0.
  Proof. unfold hoeffding_exponent. cring_paths. Qed.

  Example bad_event_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (τ : R) (ω : Ω) (s : X) (h : τ ≤ Rabs (deviation s ω)) : bad_event τ ω.
  Proof. exact (tr (s; h)). Qed.

End SampleComplexity.
