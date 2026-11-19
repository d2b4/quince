(** The tilted mean of a real variable [g] with every exponential moment
    finite: [m(λ) = E[g e^{λg}] / M(λ)], the mean of [g] under the law
    tilted by [e^{λg}]. It is [E g] at [λ = 0] ([tilted_mean_zero]) and
    continuous ([tilted_mean_continuous], by Analysis/Continuity's
    [continuity_pt_of_near_lipschitz]): near [μ] both [M] and the
    numerator move by at most a constant times [|λ - μ|], the constant
    being [M(μ + 2) + M(μ - 2)] up to a factor [8], from
    [|e^t - 1| ≤ |t| e^{|t|}]. When [P (g ≥ c) > 0] for some [c > b],
    [m(λ) > b] at [λ = 1 + 1/((c - b)² P (g ≥ c))]
    ([tilted_mean_above]), from the pointwise bound
    [h e^{λh} ≥ λ (c - b)² 1{h ≥ c - b} - 1/λ] for [h = g - b]; so the
    intermediate value theorem on [[0, λ₀]] gives a [λ] with
    [m(λ) = b] for every [b] from [E g] up to [m(λ₀)]
    ([tilted_mean_ivt]), and for every [b ≥ E g] below the top of the
    support ([tilted_mean_reaches]). At that [λ] the tilted moment
    [E[e^{λg}(g - b)]] is [0] ([tilted_moment_zero]), the hypothesis of
    [CramerLower.cramer_lower_tilted].

    Original, following Poisat, *Introduction to Large Deviations*
    (lecture notes, Université Paris-Dauphine PSL, dated December 19,
    2025), the tilted law (1.6) in the proof of Theorem 1.1 (pp. 3-4),
    read and rendered; the bounds replacing dominated convergence are
    this file's.

    The bounds on the exponential it uses are Analysis/ExpBounds'.

    Contents:
    1. The tilted mean and its continuity
    2. Reaching a value

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle MinMax Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp ExpBounds Continuity Reciprocal ExtremeValue IntermediateValue.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral.
From Quince.Statistics Require Import CramerUpper.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The tilted mean and its continuity *)

(** [m(λ) = E[g e^{λg}] / M(λ)]. *)
Definition tilted_mean `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (g : X -> R) (lam : R) : R
  := expectation P (fun x => g x * exp (lam * g x)) / mgf P g lam.

Section Tilted.

  (** Untilted, the tilted mean is the mean. *)
  Example tilted_mean_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (g : X -> R) : tilted_mean P g 0 = expectation P g.
  Proof.
    unfold tilted_mean. rewrite mgf_zero; [| exact _].
    transitivity (expectation P g / 1).
    - apply (ap (fun t => t / 1)). apply ap. apply path_forall. intros x.
      assert (q : 0 * g x = 0) by cring_paths. rewrite q, exp_0. cring_paths.
    - cfield_paths.
  Qed.

  (** [|y| e^{λy} ≤ e^{(λ+1)y} + e^{(λ-1)y}]. *)
  Lemma integrable_mul_exp `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap g}
      (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x))) (lam : R)
    : IsIntegrable (pmeasure P) (fun x => g x * exp (lam * g x)).
  Proof.
    pose proof (hexp (lam + 1)). pose proof (hexp (lam - 1)).
    assert (i : IsIntegrable (pmeasure P) (fun x => exp ((lam + 1) * g x) + exp ((lam - 1) * g x)))
      by exact (integrable_plus _ _ _).
    refine (integrable_dominated _ _ (fun x => exp ((lam + 1) * g x) + exp ((lam - 1) * g x)) _).
    intros x. set (y := g x).
    pose proof (exp_pos (lam * y)) as l0. pose proof (abs_le_exp_plus_exp_neg y) as a.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ l0) a) as w.
    assert (q : (exp y + exp (- y)) * exp (lam * y) = exp ((lam + 1) * y) + exp ((lam - 1) * y)).
    { assert (r1 : (lam + 1) * y = y + lam * y) by cring_paths.
      assert (r2 : (lam - 1) * y = - y + lam * y) by cring_paths.
      rewrite r1, r2, !exp_plus. cring_paths. }
    rewrite q in w. pose proof (exp_pos ((lam + 1) * y)). pose proof (exp_pos ((lam - 1) * y)).
    rewrite Rabs_mult, (Rabs_pos_eq (exp (lam * y)) (Rlt_le_incl _ _ l0)).
    rewrite (Rabs_pos_eq (exp ((lam + 1) * y) + exp ((lam - 1) * y))); [exact w | linarith].
  Qed.

  Lemma mgf_near `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R)
      (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x)))
      (mu lam : R) (h : Rabs (lam - mu) ≤ 1)
    : Rabs (mgf P g lam - mgf P g mu)
      ≤ (mgf P g (mu + 2) + mgf P g (mu - 2)) * Rabs (lam - mu).
  Proof.
    pose (B := fun x => exp ((mu + 2) * g x) + exp ((mu - 2) * g x)).
    pose proof (hexp (mu + 2)). pose proof (hexp (mu - 2)).
    assert (iB : IsIntegrable (pmeasure P) B) by exact (integrable_plus _ _ _).
    pose proof (integrable_scal (pmeasure P) (Rabs (lam - mu)) B) as iD.
    pose proof (hexp lam). pose proof (hexp mu).
    assert (pw : forall x, Rabs (exp (lam * g x) - exp (mu * g x)) ≤ Rabs (lam - mu) * B x).
    { intros x. assert (r : lam = mu + (lam - mu)) by cring_paths.
      pose proof (exp_shift_bound mu (lam - mu) (g x) h) as w. rewrite <- r in w. exact w. }
    pose proof (expectation_dist_le P _ _ _ pw) as e.
    rewrite (expectation_scal P _ B) in e. unfold B in e.
    rewrite (expectation_plus P (fun x => exp ((mu + 2) * g x)) (fun x => exp ((mu - 2) * g x))) in e.
    unfold mgf. rewrite Rmult_comm. exact e.
  Qed.

  Lemma mul_exp_near `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap g}
      (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x)))
      (mu lam : R) (h : Rabs (lam - mu) ≤ 1)
    : Rabs (expectation P (fun x => g x * exp (lam * g x))
            - expectation P (fun x => g x * exp (mu * g x)))
      ≤ 8 * (mgf P g (mu + 2) + mgf P g (mu - 2)) * Rabs (lam - mu).
  Proof.
    pose (B := fun x => exp ((mu + 2) * g x) + exp ((mu - 2) * g x)).
    pose proof (hexp (mu + 2)). pose proof (hexp (mu - 2)).
    assert (iB : IsIntegrable (pmeasure P) B) by exact (integrable_plus _ _ _).
    pose proof (integrable_scal (pmeasure P) (8 * Rabs (lam - mu)) B) as iD.
    pose proof (integrable_mul_exp P g hexp lam). pose proof (integrable_mul_exp P g hexp mu).
    assert (pw : forall x, Rabs (g x * exp (lam * g x) - g x * exp (mu * g x))
                           ≤ 8 * Rabs (lam - mu) * B x).
    { intros x. assert (r : lam = mu + (lam - mu)) by cring_paths.
      pose proof (mul_exp_shift_bound mu (lam - mu) (g x) h) as w. rewrite <- r in w. exact w. }
    pose proof (expectation_dist_le P _ _ _ pw) as e.
    rewrite (expectation_scal P _ B) in e. unfold B in e.
    rewrite (expectation_plus P (fun x => exp ((mu + 2) * g x)) (fun x => exp ((mu - 2) * g x))) in e.
    unfold mgf. assert (q : forall u v : R, 8 * u * v = 8 * v * u) by (intros; cring_paths).
    rewrite q. exact e.
  Qed.

  Lemma mgf_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap g}
      (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x)))
      (mu : R) : continuity_pt (mgf P g) mu.
  Proof.
    pose proof (mgf_pos P g hexp (mu + 2)). pose proof (mgf_pos P g hexp (mu - 2)).
    assert (K0 : 0 ≤ mgf P g (mu + 2) + mgf P g (mu - 2)) by linarith.
    exact (continuity_pt_of_near_lipschitz _ mu _ K0 (fun l h => (mgf_near P g hexp) mu l h)).
  Qed.

  Lemma tilted_mean_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap g}
      (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x)))
      (mu : R) : continuity_pt (tilted_mean P g) mu.
  Proof.
    pose proof (mgf_pos P g hexp (mu + 2)). pose proof (mgf_pos P g hexp (mu - 2)).
    assert (K8 : 0 ≤ 8 * (mgf P g (mu + 2) + mgf P g (mu - 2))) by linarith.
    assert (cN : continuity_pt (fun l => expectation P (fun x => g x * exp (l * g x))) mu)
      by exact (continuity_pt_of_near_lipschitz _ mu _ K8 (fun l h => (mul_exp_near P g hexp) mu l h)).
    exact (continuity_pt_mult _ _ mu cN
             (continuity_pt_inv _ mu (Rlt_neq _ (mgf_pos P g hexp mu)) (mgf_continuous P g hexp mu))).
  Qed.

  (** * 2. Reaching a value *)

  Lemma tilted_moment_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap g}
      (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x))) (lam b : R)
    : expectation P (fun x => exp (lam * g x) * (g x - b))
      = (tilted_mean P g lam - b) * mgf P g lam.
  Proof.
    pose proof (integrable_mul_exp P g hexp lam). pose proof (hexp lam).
    pose proof (integrable_scal (pmeasure P) (- b) (fun x => exp (lam * g x))).
    transitivity (expectation P (fun x => g x * exp (lam * g x) + (- b) * exp (lam * g x))).
    { apply ap. apply path_forall. intros x. cring_paths. }
    rewrite (expectation_plus P (fun x => g x * exp (lam * g x)) (fun x => (- b) * exp (lam * g x))).
    rewrite (expectation_scal P (- b) (fun x => exp (lam * g x))).
    unfold tilted_mean. change (expectation P (fun x => exp (lam * g x))) with (mgf P g lam).
    cfield_paths. exact (Rlt_neq _ (mgf_pos P g hexp lam)).
  Qed.

  (** At its own tilted mean, the tilted moment vanishes. *)
  Lemma tilted_moment_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap g}
      (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x))) (lam : R)
    : expectation P (fun x => exp (lam * g x) * (g x - tilted_mean P g lam)) = 0.
  Proof.
    rewrite (tilted_moment_eq P g hexp). cring_paths.
  Qed.

  Lemma tilted_mean_above `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap g}
      (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x)))
      (b c : R) (hbc : b < c) (hp : 0 < P (ge_event g c))
    : {lam : R & ((0 ≤ lam) * (b < tilted_mean P g lam))%type}.
  Proof.
    pose (d := c - b). assert (dp : 0 < d) by (unfold d; linarith).
    pose (E := ge_event g c). assert (mE : is_measurable E) by exact (measurable_ge_event g c).
    pose (A := d * d * P E).
    assert (Ap : 0 < A) by exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ dp dp) hp).
    pose (lam := 1 + / A). pose proof (Rinv_pos _ Ap) as iA.
    assert (l1 : 1 ≤ lam) by (unfold lam; linarith).
    assert (lp : 0 < lam) by linarith.
    pose proof (Rinv_pos _ lp) as il.
    exists lam. refine (Rlt_le_incl _ _ lp, _).
    (* [λA = A + 1 > 1] and [λ ≥ 1], so [λA > 1/λ]. *)
    assert (lA : lam * A = A + 1) by (unfold lam; cfield_paths; exact (Rlt_neq _ Ap)).
    assert (gap : / lam < lam * A).
    { assert (w : 1 < lam * (lam * A)).
      { rewrite lA. pose proof (Rmult_le_compat_r (A + 1) 1 lam ltac:(linarith) l1). linarith. }
      pose proof (Rmult_lt_compat_l _ _ _ il w) as w2.
      assert (q : / lam * (lam * (lam * A)) = lam * A) by (cfield_paths; exact (Rlt_neq _ lp)).
      rewrite q in w2. assert (q2 : / lam * 1 = / lam) by cring_paths. rewrite q2 in w2. exact w2. }
    (* Pointwise, [e^{λg}(g - b) ≥ e^{λb}(λd² 1_E - 1/λ)]. *)
    pose (L := fun x => exp (lam * b) * (lam * (d * d)) * rind E x + exp (lam * b) * (- / lam)).
    assert (pw : forall x, L x ≤ exp (lam * g x) * (g x - b)).
    { intros x. unfold L. pose proof (exp_pos (lam * b)) as eb.
      assert (q : exp (lam * g x) * (g x - b)
                  = exp (lam * b) * ((g x - b) * exp (lam * (g x - b)))).
      { assert (r : lam * g x = lam * b + lam * (g x - b)) by cring_paths.
        rewrite r, exp_plus. cring_paths. }
      rewrite q.
      assert (k : lam * (d * d) * rind E x + (- / lam) ≤ (g x - b) * exp (lam * (g x - b))).
      { destruct (Rle_lt_dec c (g x)) as [inE | outE].
        - rewrite (rind_in E x inE).
          pose proof (mul_exp_ge_tail lam d (g x - b) (Rlt_le_incl _ _ lp) dp
                        ltac:(unfold d; linarith)).
          linarith.
        - rewrite (rind_out E x (fun k => Rlt_not_le _ _ outE k)).
          pose proof (mul_exp_ge_neg_inv lam (g x - b) lp). linarith. }
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ eb) k) as k2.
      assert (q2 : exp (lam * b) * (lam * (d * d)) * rind E x + exp (lam * b) * - / lam
                   = exp (lam * b) * (lam * (d * d) * rind E x - / lam)) by cring_paths.
      rewrite q2. exact k2. }
    pose proof (integrable_prind P E mE).
    pose proof (integrable_scal (pmeasure P) (exp (lam * b) * (lam * (d * d))) (rind E)).
    pose proof (integrable_const P (exp (lam * b) * (- / lam))).
    assert (iL : IsIntegrable (pmeasure P) L) by exact (integrable_plus _ _ _).
    assert (iR : IsIntegrable (pmeasure P) (fun x => exp (lam * g x) * (g x - b))).
    { pose proof (integrable_mul_exp P g hexp lam). pose proof (hexp lam).
      pose proof (integrable_scal (pmeasure P) (- b) (fun x => exp (lam * g x))).
      assert (q : (fun x => exp (lam * g x) * (g x - b))
                  = (fun x => g x * exp (lam * g x) + (- b) * exp (lam * g x)))
        by (apply path_forall; intros x; cring_paths).
      rewrite q. exact (integrable_plus _ _ _). }
    pose proof (expectation_mono P _ _ pw) as m. unfold L in m.
    rewrite (expectation_plus P (fun x => exp (lam * b) * (lam * (d * d)) * rind E x)
               (fun _ => exp (lam * b) * - / lam)) in m.
    rewrite (expectation_scal P _ (rind E)), (expectation_rind P E mE), (expectation_const P) in m.
    rewrite (tilted_moment_eq P g hexp) in m.
    pose proof (exp_pos (lam * b)) as eb. pose proof (mgf_pos P g hexp lam) as m0.
    assert (pos : 0 < exp (lam * b) * (lam * (d * d)) * P E + exp (lam * b) * - / lam).
    { assert (q : exp (lam * b) * (lam * (d * d)) * P E + exp (lam * b) * - / lam
                  = exp (lam * b) * (lam * A - / lam)) by (unfold A; cring_paths).
      rewrite q. apply Rmult_lt_0_compat; [exact eb | linarith]. }
    destruct (Rle_lt_dec (tilted_mean P g lam) b) as [no | yes]; [| exact yes].
    assert (z : (tilted_mean P g lam - b) * mgf P g lam ≤ 0).
    { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ m0) no) as w.
      assert (q : (tilted_mean P g lam - b) * mgf P g lam
                  = tilted_mean P g lam * mgf P g lam - b * mgf P g lam) by cring_paths.
      rewrite q. linarith. }
    destruct (Rlt_not_le _ _ (Rlt_le_trans _ _ _ pos m) z).
  Qed.

  Lemma tilted_mean_ivt `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap g}
      (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x)))
      (lam0 b : R) (hl : 0 ≤ lam0) (h0 : expectation P g ≤ b)
    (h1 : b ≤ tilted_mean P g lam0)
    : {lam : R & ((0 ≤ lam) * (lam ≤ lam0) * (tilted_mean P g lam = b))%type}.
  Proof.
    refine (ivt_value (tilted_mean P g) 0 lam0 b hl (fun x _ _ => (tilted_mean_continuous P g hexp) x) _ h1).
    rewrite (tilted_mean_zero P). exact h0.
  Qed.

  Theorem tilted_mean_reaches `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (g : X -> R)
      `{IsMeasurableMap0 : !IsMeasurableMap g}
      (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * g x)))
      (b c : R) (hb : expectation P g ≤ b) (hbc : b < c)
    (hp : 0 < P (ge_event g c))
    : {lam : R & ((0 ≤ lam) * (tilted_mean P g lam = b))%type}.
  Proof.
    destruct (tilted_mean_above P g hexp b c hbc hp) as [lam0 [l0 gt]].
    destruct (tilted_mean_ivt P g hexp lam0 b l0 hb (Rlt_le_incl _ _ gt)) as [lam [[a1 _] a3]].
    exact (lam; (a1, a3)).
  Qed.

End Tilted.
