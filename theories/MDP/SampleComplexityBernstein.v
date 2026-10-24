(** Policy evaluation with a generative model, by Bernstein's inequality
    in place of Hoeffding's. In the setting of [MDP/SampleComplexity],
    the deviation of the plug-in backup at [s] is a mean of [N = n + 1]
    independent centred draws bounded by [2B] whose variance is the
    one-step variance [σ_V(s)] of [MDP/TotalVariance]. So for [v ≥ σ_V(s)],
    [v > 0], and [L ≥ 0] the deviation exceeds the Bernstein radius
    [√(2 v L / N) + 4 B L / (3 N)] with probability at most [2 e^{-L}].
    Off those events, the simulation lemma with three comparisons bounds
    the plug-in value: if every deviation is within the radius at
    [v = σ_V], the plug-in variances of the true backup target are within
    [e₁] of [σ_V], and the plug-in value is within [e₂] of [V], then
    [|V̂ - V| ≤ √(2L/N) (√((1 + γ)/(1 - γ)) B + (√e₁ + γ e₂)/(1 - γ))
     + 4BL/(3N(1 - γ))]. Bound (17) of the total-variance lemma,
    applied to the plug-in model itself, gives the first term, of order
    [β^{3/2} √(L/N)] where Hoeffding's route gives [β² √(L/N)].

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: theorem 1 (pp. 6–7) and its proof
    through lemmas 4, 5 and 7 (pp. 9–14), here for the value of one
    decision rule. Differences: the paper's lemma 4 is replaced by the
    three comparisons of docs/hints/15-mdp.md's "Sample complexity (b)",
    steps 1–4; the events on [e₁] and [e₂] and the union bound (step 5)
    are in [MDP/SampleComplexityBernsteinUnion], which takes the radius at
    [σ_V + η] through [plugin_value_variance_bound_at].

    Contents:
    1. Bernstein's inequality for one backup
    2. The plug-in value off the deviation events

    Layer: MDP.
    Dependencies: SampleComplexity, TotalVariance, PerformanceDifference,
    BellmanResidual, Mdp, Pmf, PmfExpectation, PmfVariance; Probability
    BernsteinInequality, Hoeffding, SubGaussian, Independence,
    LebesgueExpectation, ProbabilityMeasure; Measure SigmaAlgebra,
    MeasurableMap, Borel; Analysis Exp, Sqrt; Combinatorics FiniteTypes;
    Numbers Linarith; Reals Axioms, Derived, Ring, Order, Inequalities,
    Abs, AbsTriangle; Hierarchy Operations, Notations, Orders,
    RangeSum; HoTT Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Sqrt.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  SubGaussian Hoeffding BernsteinInequality.
From Quince.MDP Require Import Pmf PmfExpectation PmfVariance Mdp BellmanResidual
  PerformanceDifference TotalVariance SampleComplexity.
Local Open Scope hierarchy_scope.

(** [√a ≤ √b + √e] when [a] and [b] differ by at most [e]. *)
Lemma sqrt_le_add_abs (a b e : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Rabs (a - b) ≤ e)
  : sqrt a ≤ sqrt b + sqrt e.
Proof.
  assert (he : 0 ≤ e) by (pose proof (Rabs_pos (a - b)); linarith).
  pose proof (sqrt_pos b) as h1. pose proof (sqrt_pos e) as h2.
  rewrite <- (sqrt_square (sqrt b + sqrt e) ltac:(linarith)).
  apply sqrt_le_mono; [exact ha |].
  assert (e1 : (sqrt b + sqrt e) * (sqrt b + sqrt e) = b + e + 2 * (sqrt b * sqrt e)).
  { transitivity (sqrt b * sqrt b + sqrt e * sqrt e + 2 * (sqrt b * sqrt e)); [ring_paths |].
    rewrite (sqrt_sqrt b hb), (sqrt_sqrt e he). reflexivity. }
  rewrite e1. pose proof (Rmult_le_pos _ _ h1 h2). pose proof (Rle_abs (a - b)). linarith.
Qed.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
Section SampleComplexityBernstein.

  Context `{Univalence} `{ExcludedMiddle} {Ω : Type} `{IsSigmaAlgebra Ω}
    (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P}.

  Context {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : DecRule (A := A)).

  Context (n : nat) (Y : forall s, A s -> nat -> Ω -> X)
    (hYm : forall s a (g : X -> R) k, IsMeasurableMap (fun ω => g (Y s a k ω)))
    (hYi : forall s a (g : X -> R), IndependentRVSeq P (fun k ω => g (Y s a k ω)))
    (hYe : forall s a (g : X -> R) k,
           expectation P (fun ω => g (Y s a k ω)) = pmf_expect (t s a) g).

  Context (ρ : R) (hρ0 : 0 < ρ) (hρ : forall s a y, Rabs (reward s a y) ≤ ρ).

  Local Notation V := (ltv t reward σ γ hγ0 hγ1).
  Local Notation N := (INR (S n)).
  Local Notation B := (ρ * / (1 - γ)).
  Local Notation dev := (deviation t reward γ hγ0 hγ1 σ n Y).
  Local Notation sv := (step_var t reward γ hγ0 hγ1 σ).
  Local Notation tg := (target t reward γ hγ0 hγ1 σ).

  (** * 1. Bernstein's inequality for one backup *)

  Definition bernstein_radius (v L : R) : R := sqrt (2 * v * L / N) + 4 * B * L / (3 * N).

  Theorem prob_dev_bernstein (s : X) (v L : R) (hv : sv s ≤ v) (hv0 : 0 < v) (hL : 0 ≤ L)
    : P (abs_ge_event (dev s) (bernstein_radius v L)) ≤ 2 * exp (- L).
  Proof.
    rewrite (abs_ge_deviation P t reward γ hγ0 hγ1 σ n Y hYe s).
    (** The centred draws are [g (Y k)] for one function [g]. *)
    set (c := pmf_expect (t s (σ s)) (tg s)).
    set (g := fun y => tg s y - c).
    set (f := fun k ω => g (Y s (σ s) k ω)).
    assert (ef : centred_sum P (draw t reward γ hγ0 hγ1 σ Y s) (S n)
                 = fun ω => sum_range (fun k => f k ω) (S n)).
    { apply path_forall. intro ω. unfold centred_sum. apply fold_range_ext. intros k _.
      unfold f, g. rewrite (hYe s (σ s) (tg s) k). reflexivity. }
    rewrite ef.
    pose proof (INR_S_pos n) as hN.
    assert (htg : forall y, Rabs (tg s y) ≤ B)
      by (intro y; exact (backup_target_bound t reward γ hγ0 hγ1 σ ρ hρ s y)).
    assert (hc : Rabs c ≤ B) by exact (pmf_expect_abs_bound _ _ _ htg).
    assert (hf : forall k ω, Rabs (f k ω) ≤ B + B).
    { intros k ω. unfold f, g. refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
      rewrite Rabs_Ropp. pose proof (htg (Y s (σ s) k ω)). linarith. }
    assert (h0 : forall k, expectation P (f k) = 0).
    { intro k. unfold f. rewrite (hYe s (σ s) g k). unfold g.
      rewrite pmf_expect_minus, pmf_expect_const. change (c - c = 0). ring_paths. }
    (** Each draw has variance [σ_V(s)]. *)
    assert (hs : bernstein_variance P f (S n) ≤ N * v).
    { unfold bernstein_variance.
      assert (e : sum_range (fun k => expectation P (fun x => f k x * f k x)) (S n)
                  = sum_range (fun _ => sv s) (S n)).
      { apply fold_range_ext. intros k _. unfold f.
        exact (hYe s (σ s) (fun y => g y * g y) k). }
      rewrite e, sum_range_const, <- INR_of_nat.
      apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ hN) | exact hv]. }
    assert (hB : 0 < B).
    { assert (q : 0 < 1 - γ) by linarith. exact (Rmult_lt_0_compat _ _ hρ0 (Rinv_pos _ q)). }
    assert (hNv : 0 < N * v) by exact (Rmult_lt_0_compat _ _ hN hv0).
    (** [N] times the radius is [a + cc] with [a² = 2 L N v]. *)
    set (a := N * sqrt (2 * v * L / N)).
    assert (ha0 : 0 ≤ a) by exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hN) (sqrt_pos _)).
    assert (ha2 : a * a = 2 * L * (N * v)).
    { unfold a. set (q := sqrt (2 * v * L / N)).
      assert (hx : 0 ≤ 2 * v * L / N).
      { apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ (Rinv_pos _ hN))].
        apply Rmult_le_pos; [| exact hL]. apply Rmult_le_pos; [linarith | linarith]. }
      assert (hq : q * q = 2 * v * L / N) by exact (sqrt_sqrt _ hx).
      transitivity (N * N * (q * q)); [ring_paths |]. rewrite hq.
      field_paths. apply Rlt_Req_neq'. exact hN. }
    set (cc := 4 * B * L / 3).
    assert (h3 : (0 : R) < 3) by linarith.
    assert (h2 : (0 : R) < 2) by linarith.
    assert (q1 : 0 < 1 - γ) by linarith.
    assert (hcc : 0 ≤ cc).
    { unfold cc. apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ (Rinv_pos _ h3))].
      apply Rmult_le_pos; [| exact hL]. apply Rmult_le_pos; linarith. }
    assert (eT : N * bernstein_radius v L = a + cc).
    { unfold bernstein_radius, a, cc. field_paths.
      repeat split; apply Rlt_Req_neq'; first [exact h3 | exact hN | exact q1]. }
    rewrite eT.
    refine (Rle_trans _ _ _ (bernstein_inequality_abs P f (fun k => hYm s (σ s) g k)
              (hYi s (σ s) g) (B + B) ltac:(linarith) hf h0 (S n) (N * v) hNv hs (a + cc)
              ltac:(linarith)) _).
    clear ef hf h0 hs hYm hYi hYe hc htg.
    (** The exponent: [L D ≤ T² / 2], with room [a cc / 2]. *)
    set (T := a + cc).
    set (D := N * v + (B + B) * T / 3).
    assert (hD : 0 < D).
    { unfold D. assert (0 ≤ (B + B) * T / 3).
      { apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ (Rinv_pos _ h3))].
        apply Rmult_le_pos; unfold T; linarith. }
      linarith. }
    assert (e2 : L * (N * v) = a * a / 2).
    { rewrite ha2. field_paths. apply Rlt_Req_neq'. exact h2. }
    assert (eD : L * D = a * a / 2 + L * ((B + B) * T) / 3).
    { unfold D. rewrite <- e2. ring_paths. }
    assert (key : T * T / 2 - L * D = a * cc / 2).
    { rewrite eD. unfold T, cc. field_paths.
      repeat split; apply Rlt_Req_neq'; first [exact h3 | exact h2 | exact q1]. }
    assert (hac : 0 ≤ a * cc / 2).
    { apply Rmult_le_pos;
        [exact (Rmult_le_pos _ _ ha0 hcc) | exact (Rlt_le_incl _ _ (Rinv_pos _ h2))]. }
    assert (hLD : L ≤ T * T / 2 / D).
    { assert (u : L = L * D * / D) by (field_paths; apply Rlt_Req_neq'; exact hD).
      rewrite u. apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (Rinv_pos _ hD)) | linarith]. }
    apply Rmult_le_compat_l; [linarith |]. apply exp_le.
    change (- (T * T / 2) / D) with (- (T * T / 2) * / D).
    rewrite (ltac:(ring_paths) : - (T * T / 2) * / D = - (T * T / 2 / D)). linarith.
  Qed.

  (** * 2. The plug-in value off the deviation events *)

  (** The bound holds for any nonnegative [w] in place of [σ_V]: the
      radius may be taken at [σ_V + η], as Bernstein's inequality needs a
      positive variance. *)
  Theorem plugin_value_variance_bound_at (w : X -> R) (hw : forall x, 0 ≤ w x) (ω : Ω)
    (L e1 e2 : R) (hL : 0 ≤ L)
    (hdev : forall x, Rabs (dev x ω) ≤ bernstein_radius (w x) L)
    (he1 : forall x, Rabs (w x - pmf_variance (plugin n Y ω x (σ x)) (tg x)) ≤ e1)
    (he2 : forall x, Rabs (ltv (plugin n Y ω) reward σ γ hγ0 hγ1 x - V x) ≤ e2) (s : X)
    : Rabs (ltv (plugin n Y ω) reward σ γ hγ0 hγ1 s - V s)
      ≤ sqrt (2 * L / N) * (sqrt ((1 + γ) * / (1 - γ)) * B + (sqrt e1 + γ * e2) * / (1 - γ))
        + 4 * B * L / (3 * N) * / (1 - γ).
  Proof.
    pose proof (INR_S_pos n) as hN.
    assert (q1 : 0 < 1 - γ) by linarith.
    assert (he1_0 : 0 ≤ e1).
    { pose proof (Rabs_pos (w s - pmf_variance (plugin n Y ω s (σ s)) (tg s))).
      pose proof (he1 s). linarith. }
    assert (he2_0 : 0 ≤ e2).
    { pose proof (Rabs_pos (ltv (plugin n Y ω) reward σ γ hγ0 hγ1 s - V s)).
      pose proof (he2 s). linarith. }
    set (Vh := ltv (plugin n Y ω) reward σ γ hγ0 hγ1) in *.
    set (k := sqrt (2 * L / N)).
    assert (hk : 0 ≤ k) by exact (sqrt_pos _).
    set (b1 := sqrt e1 + γ * e2).
    set (c2 := 4 * B * L / (3 * N)).
    set (svh := step_var (plugin n Y ω) reward γ hγ0 hγ1 σ).
    (** Each deviation is within the radius at the plug-in model's own
        one-step variance, widened by [e₁] and [γ e₂]. *)
    assert (hx : forall x, Rabs (dev x ω) ≤ k * sqrt (svh x) + (k * b1 + c2)).
    { intro x. refine (Rle_trans _ _ _ (hdev x) _). unfold bernstein_radius.
      pose proof (hw x) as hv.
      assert (hLN : 0 ≤ 2 * L / N).
      { apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ hN))]. }
      rewrite (ltac:(ring_paths) : 2 * w x * L / N = 2 * L / N * w x).
      rewrite (sqrt_mult_nonneg _ _ hLN hv). fold k.
      set (vP := pmf_variance (plugin n Y ω x (σ x)) (tg x)).
      assert (h1 : sqrt (w x) ≤ sqrt vP + sqrt e1)
        by exact (sqrt_le_add_abs _ _ _ hv (pmf_variance_nonneg _ _) (he1 x)).
      assert (h2 : sqrt vP ≤ sqrt (svh x) + γ * e2).
      { refine (pmf_sd_triangle _ (tg x) _ (γ * e2) (Rmult_le_pos _ _ hγ0 he2_0) _).
        intro y. unfold target.
        rewrite (ltac:(ring_paths) : reward x (σ x) y + γ * V y - (reward x (σ x) y + γ * Vh y)
                                     = γ * (- (Vh y - V y))).
        rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq _ hγ0).
        exact (Rmult_le_compat_l _ _ _ hγ0 (he2 y)). }
      assert (h3 : k * sqrt (w x) ≤ k * (sqrt (svh x) + b1))
        by (apply Rmult_le_compat_l; [exact hk | unfold b1; linarith]).
      change (k * sqrt (w x) + c2 ≤ k * sqrt (svh x) + (k * b1 + c2)).
      rewrite (ltac:(ring_paths) : k * (sqrt (svh x) + b1) = k * sqrt (svh x) + k * b1) in h3.
      linarith. }
    (** The simulation lemma, and bound (17) for the plug-in model. *)
    rewrite (simulation t (plugin n Y ω) reward γ hγ0 hγ1 σ s).
    set (g := fun x => k * sqrt (svh x) + (k * b1 + c2)).
    set (Dh := disc_expect (plugin n Y ω) γ hγ0 hγ1 σ s).
    assert (hup : Dh (fun x => dev x ω) ≤ Dh g).
    { apply disc_expect_le. intro x. exact (Rle_trans _ _ _ (Rle_abs _) (hx x)). }
    assert (hlo : Dh (fun x => (-1) * g x) ≤ Dh (fun x => dev x ω)).
    { apply disc_expect_le. intro x. pose proof (Rabs_opp_le (dev x ω)). pose proof (hx x).
      unfold g. linarith. }
    unfold Dh in hlo. rewrite disc_expect_scal in hlo. fold Dh in hlo.
    change (-1 * Dh g ≤ Dh (fun x => dev x ω)) in hlo.
    assert (hg : Dh g = k * Dh (fun x => sqrt (svh x)) + (k * b1 + c2) * / (1 - γ)).
    { unfold g, Dh. rewrite disc_expect_plus, disc_expect_scal, disc_expect_const.
      reflexivity. }
    pose proof (disc_sqrt_step_var (plugin n Y ω) reward γ hγ0 hγ1 σ ρ hρ s) as h17.
    change (Dh (fun x => sqrt (svh x)) ≤ sqrt ((1 + γ) * / (1 - γ)) * B) in h17.
    assert (hk17 : k * Dh (fun x => sqrt (svh x)) ≤ k * (sqrt ((1 + γ) * / (1 - γ)) * B))
      by exact (Rmult_le_compat_l _ _ _ hk h17).
    assert (eR : k * (sqrt ((1 + γ) * / (1 - γ)) * B + b1 * / (1 - γ)) + c2 * / (1 - γ)
                 = k * (sqrt ((1 + γ) * / (1 - γ)) * B) + (k * b1 + c2) * / (1 - γ))
      by ring_paths.
    change (Rabs (Dh (fun x => dev x ω))
            ≤ k * (sqrt ((1 + γ) * / (1 - γ)) * B + b1 * / (1 - γ)) + c2 * / (1 - γ)).
    rewrite eR. apply Rabs_le; linarith.
  Qed.

  Corollary plugin_value_variance_bound (ω : Ω) (L e1 e2 : R) (hL : 0 ≤ L)
    (hdev : forall x, Rabs (dev x ω) ≤ bernstein_radius (sv x) L)
    (he1 : forall x, Rabs (sv x - pmf_variance (plugin n Y ω x (σ x)) (tg x)) ≤ e1)
    (he2 : forall x, Rabs (ltv (plugin n Y ω) reward σ γ hγ0 hγ1 x - V x) ≤ e2) (s : X)
    : Rabs (ltv (plugin n Y ω) reward σ γ hγ0 hγ1 s - V s)
      ≤ sqrt (2 * L / N) * (sqrt ((1 + γ) * / (1 - γ)) * B + (sqrt e1 + γ * e2) * / (1 - γ))
        + 4 * B * L / (3 * N) * / (1 - γ).
  Proof.
    exact (plugin_value_variance_bound_at sv (step_var_nonneg t reward γ hγ0 hγ1 σ) ω L e1 e2 hL
             hdev he1 he2 s).
  Qed.

  (** The radius at variance 0 and level 0 is 0. *)
  Example bernstein_radius_zero : bernstein_radius 0 0 = sqrt (2 * 0 * 0 / N) + 4 * B * 0 / (3 * N).
  Proof. reflexivity. Qed.

End SampleComplexityBernstein.
