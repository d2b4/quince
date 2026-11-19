(** The plug-in mean of a function of the next state, with a generative
    model as in [MDP/SampleComplexity]: at a state-action pair [(x, a)],
    the plug-in model's mean of [g] less the true model's mean is [1/N]
    times a centred sum of [N = n + 1] independent draws. So Hoeffding's
    inequality bounds it: when [g] takes values in [[lo, hi]], the
    plug-in mean is [τ] or more from the true one with probability at
    most [2 e^{-2 N τ² / (hi - lo)²}]. [MDP/SampleComplexity] proves the
    case [g s = target s] for its own bad event; this file states it for
    any [g] at any pair, and at the pairs [(s, σ s)] of a rule for the
    squared target of [MDP/SampleComplexityBernsteinUnion].
    [MDP/PairBernstein] proves Bernstein's inequality for the same means.

    Original, a generalisation of [MDP/SampleComplexity]'s sections 2
    and 3 from the backup target to any function of the next state.

    Contents:
    1. Plug-in means as centred sums
    2. Hoeffding for plug-in means
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Subsets RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Ring Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  SubGaussian Hoeffding MarkovIntegral.
From Quince.MDP Require Import Pmf PmfExpectation EmpiricalPmf Mdp SampleComplexity.
Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
Section PluginMean.

  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R).

  Context {X : Type} {A : X -> Type} (t : forall s, A s -> Pmf X) (σ : DecRule (A := A)).

  Context (n : nat) (Y : forall s, A s -> nat -> Ω -> X).

  Local Notation N := (INR (S n)).

  (** * 1. Plug-in means as centred sums *)

  (** The plug-in mean of [g] at a pair [(x, a)] less its true mean. *)
  Definition pair_mean_dev `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : X -> R) (x : X) (a : A x) (ω : Ω) : R
    := pmf_expect (plugin n Y ω x a) g - pmf_expect (t x a) g.

  Lemma pair_mean_dev_centred `{lem : ExcludedMiddle} `{ua : Univalence}
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (g : X -> R) (x : X) (a : A x) (ω : Ω)
    : pair_mean_dev g x a ω = / N * centred_sum P (fun k ω => g (Y x a k ω)) (S n) ω.
  Proof.
    unfold pair_mean_dev, plugin, centred_sum.
    rewrite emp_pmf_expect, sum_range_minus.
    assert (e : sum_range (fun k => expectation P (fun ω => g (Y x a k ω))) (S n)
                = sum_range (fun _ => pmf_expect (t x a) g) (S n)).
    { apply fold_range_ext. intros k _. exact (hYe x a g k). }
    rewrite e, sum_range_const, <- INR_of_nat.
    pose proof (Rinv_l_left _ (Rlt_neq _ (INR_S_pos n))) as u.
    set (c := pmf_expect (t x a) g).
    set (m := sum_range _ (S n)).
    refine (_ @ ap (fun z => / N * m - z * c) u^ @ _); cring_paths.
  Qed.

  Lemma abs_ge_pair_mean_dev `{lem : ExcludedMiddle} `{ua : Univalence}
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (g : X -> R) (x : X) (a : A x) (τ : R)
    : abs_ge_event (pair_mean_dev g x a) τ
      = abs_ge_event (centred_sum P (fun k ω => g (Y x a k ω)) (S n)) (N * τ).
  Proof.
    pose proof (INR_S_pos n) as hN. pose proof (Rinv_l_left _ (Rlt_neq _ hN)) as u.
    set (cs := centred_sum P (fun k ω => g (Y x a k ω)) (S n)).
    assert (e : forall ω, Rabs (cs ω) = N * Rabs (pair_mean_dev g x a ω)).
    { intros ω. rewrite (pair_mean_dev_centred hYe), Rabs_mult, (Rabs_pos_eq (/ N)).
      - set (c := Rabs _). refine (_ @ ap (fun z => z * c) u^ @ _); cring_paths.
      - exact (Rlt_le_incl _ _ (Rinv_pos _ hN)). }
    apply path_subset; intros ω; cbn; rewrite e.
    - intros h. exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hN) h).
    - intros h. pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hN)) h) as h'.
      change (/ N * (N * τ) ≤ / N * (N * Rabs (pair_mean_dev g x a ω))) in h'.
      assert (k : forall z, / N * (N * z) = z).
      { intros z. refine (_ @ ap (fun w => w * z) u @ _); cring_paths. }
      rewrite !k in h'. exact h'.
  Qed.

  Lemma measurable_abs_ge_pair_mean_dev `{lem : ExcludedMiddle} `{ua : Univalence}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (g : X -> R) (x : X) (a : A x) (τ : R)
    : is_measurable (abs_ge_event (pair_mean_dev g x a) τ).
  Proof.
    rewrite (abs_ge_pair_mean_dev hYe).
    set (f := fun k ω => g (Y x a k ω)).
    pose proof (measurable_centred_sum P f (fun k => hYm x a g k) (S n)).
    exact (measurable_ge_event (fun ω => Rabs (centred_sum P f (S n) ω)) _).
  Qed.

  (** At a rule's pairs [(s, σ s)], for [g s] at each state. *)
  Definition mean_dev `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : X -> X -> R) (s : X) (ω : Ω) : R := pair_mean_dev (g s) s (σ s) ω.

  Lemma mean_dev_centred `{lem : ExcludedMiddle} `{ua : Univalence}
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (g : X -> X -> R) (s : X) (ω : Ω)
    : mean_dev g s ω = / N * centred_sum P (fun k ω => g s (Y s (σ s) k ω)) (S n) ω.
  Proof. exact (pair_mean_dev_centred hYe (g s) s (σ s) ω). Qed.

  Lemma abs_ge_mean_dev `{lem : ExcludedMiddle} `{ua : Univalence}
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (g : X -> X -> R) (s : X) (τ : R)
    : abs_ge_event (mean_dev g s) τ
      = abs_ge_event (centred_sum P (fun k ω => g s (Y s (σ s) k ω)) (S n)) (N * τ).
  Proof. exact (abs_ge_pair_mean_dev hYe (g s) s (σ s) τ). Qed.

  Lemma measurable_abs_ge_mean_dev `{lem : ExcludedMiddle} `{ua : Univalence}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (g : X -> X -> R) (s : X) (τ : R)
    : is_measurable (abs_ge_event (mean_dev g s) τ).
  Proof. exact (measurable_abs_ge_pair_mean_dev hYm hYe (g s) s (σ s) τ). Qed.

  (** * 2. Hoeffding for plug-in means *)

  (** Hoeffding for the plug-in mean of a function with values in [[lo, hi]]. *)
  Lemma prob_abs_ge_pair_mean_dev `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (g : X -> R) (lo hi : R) (hlh : lo < hi)
    (hg : forall y, (lo ≤ g y) * (g y ≤ hi)) (x : X) (a : A x) (τ : R) (hτ : 0 ≤ τ)
    : P (abs_ge_event (pair_mean_dev g x a) τ)
      ≤ 2 * exp (- (2 * (N * (τ * τ))) / ((hi - lo) * (hi - lo))).
  Proof.
    pose proof (INR_S_pos n) as hN.
    assert (w : hoeffding_width (fun _ => lo) (fun _ => hi) (S n)
                = N * ((hi - lo) * (hi - lo))).
    { unfold hoeffding_width. rewrite sum_range_const, <- INR_of_nat. reflexivity. }
    assert (hd : 0 < hi - lo) by linarith.
    assert (hw : 0 < hoeffding_width (fun _ => lo) (fun _ => hi) (S n)).
    { rewrite w. exact (Rmult_lt_0_compat _ _ hN (Rmult_lt_0_compat _ _ hd hd)). }
    rewrite (abs_ge_pair_mean_dev hYe).
    refine (Rle_trans _ _ _ (hoeffding_abs P _ (fun k => hYm x a g k)
                               (hYi x a g) (fun _ => lo) (fun _ => hi) (fun _ => hlh)
                               (fun k ω => hg (Y x a k ω)) (S n) hw (N * τ)
                               (Rmult_le_pos _ _ (Rlt_le_incl _ _ hN) hτ)) _).
    rewrite w.
    set (d := hi - lo) in *. clearbody d. set (m := N) in *. clearbody m.
    assert (e : - (2 * (m * τ * (m * τ))) / (m * (d * d)) = - (2 * (m * (τ * τ))) / (d * d)).
    { cfield_paths. repeat split; apply Rlt_neq; assumption. }
    rewrite e. exact (Rle_refl _).
  Qed.

  Lemma prob_abs_ge_mean_dev `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
      (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
      (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g)
      (g : X -> X -> R) (lo hi : R) (hlh : lo < hi)
    (hg : forall s y, (lo ≤ g s y) * (g s y ≤ hi)) (s : X) (τ : R) (hτ : 0 ≤ τ)
    : P (abs_ge_event (mean_dev g s) τ)
      ≤ 2 * exp (- (2 * (N * (τ * τ))) / ((hi - lo) * (hi - lo))).
  Proof. exact (prob_abs_ge_pair_mean_dev hYm hYi hYe (g s) lo hi hlh (hg s) s (σ s) τ hτ). Qed.

  (** * 3. Examples *)

  (** A constant has no plug-in error. *)
  Example mean_dev_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (s : X) (ω : Ω) : mean_dev (fun _ _ => c) s ω = 0.
  Proof. unfold mean_dev, pair_mean_dev. rewrite !pmf_expect_const. cring_paths. Qed.

End PluginMean.
