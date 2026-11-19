(** Sub-Gaussian random variables and Hoeffding's lemma. A random
    variable [f] is sub-Gaussian with variance proxy [σ²] when every
    [e^{λ f}] is integrable with [E e^{λ f} ≤ e^{λ² σ² / 2}]; such an [f]
    has mean zero. Chernoff's bound, Markov's inequality for [e^{λ f}],
    gives [e^{λ t} P (f ≥ t) ≤ E e^{λ f}] for [λ ≥ 0], and at
    [λ = t / σ²] the Gaussian tail [P (f ≥ t) ≤ e^{-t² / (2 σ²)}]; with
    [-f], also sub-Gaussian, and the union bound, the two-sided tail
    [P (|f| ≥ t) ≤ 2 e^{-t² / (2 σ²)}]. Hoeffding's lemma: a variable with
    mean zero and values in [[a, b]] is sub-Gaussian with proxy
    [(b - a)² / 4], since [e^{λ f}] lies below the chord of [e^{λ x}] on
    [[a, b]], whose expectation [Analysis/HoeffdingBound] bounds.

    Original, following Boucheron, Lugosi and Massart, *Concentration
    Inequalities* (2013), section 2.3 and Lemma 2.2, and Vershynin,
    *High-Dimensional Probability* (2018), section 2.5, for the
    statements; the scaling lemma [subgaussian_scal] follows
    Lattimore and Szepesvári, *Bandit Algorithms* (2020), Lemma 5.4.

    Contents:
    1. Sub-Gaussian random variables
    2. Chernoff's bound and the Gaussian tail
    3. Hoeffding's lemma

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets CFieldTactic CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp ExpDerivative Derivatives Continuity HoeffdingBound.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  MeasureMonotone.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Sub-Gaussian random variables *)

Definition SubGaussian `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : X -> R) (s2 : R) : Type
  := forall lam : R, IsIntegrable (pmeasure P) (fun x => exp (lam * f x))
       * (expectation P (fun x => exp (lam * f x)) ≤ exp (lam * lam * s2 / 2)).

Example subgaussian_at `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : X -> R) (s2 : R)
  : SubGaussian P f s2
    = forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * f x))
        * (expectation P (fun x => exp (lam * f x)) ≤ exp (lam * lam * s2 / 2))
  := idpath.

Section SubGaussian.

  Global Instance measurable_exp_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (lam : R) (f : X -> R) `{!IsMeasurableMap f}
    : IsMeasurableMap (fun x => exp (lam * f x)).
  Proof.
    exact (measurable_real_continuous f (fun y => exp (lam * y))
             (IsContinuous0 := iscontinuous_of_pt _ (fun y => derivable_continuous_pt _ y _
                (derivable_pt_lim_exp_comp _ y _
                   (derivable_pt_lim_scal lam (fun z => z) y 1 (derivable_pt_lim_id y)))))).
  Qed.

  (** The proxy of [-f] is that of [f]. *)
  Lemma subgaussian_opp `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R)
      (f : X -> R) (s2 : R) (h : SubGaussian P f s2)
    : SubGaussian P (fun x => - f x) s2.
  Proof.
    intros lam. destruct (h (- lam)) as [i e].
    assert (q : (fun x => exp (- lam * f x)) = (fun x => exp (lam * - f x))).
    { apply path_forall. intros x. apply ap. cring_paths. }
    assert (r : - lam * - lam * s2 / 2 = lam * lam * s2 / 2) by cring_paths.
    rewrite q, r in *. exact (i, e).
  Qed.

  (** [c f] is sub-Gaussian with proxy [c² σ²]: substitute [λ c] for
      [λ] (Lattimore and Szepesvári, Bandit Algorithms (2020), Lemma
      5.4 (b), p. 78). *)
  Lemma subgaussian_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R)
      (f : X -> R) (s2 c : R) (h : SubGaussian P f s2)
    : SubGaussian P (fun x => c * f x) (c * c * s2).
  Proof.
    intros lam. destruct (h (lam * c)) as [i e].
    assert (q : (fun x => exp (lam * c * f x)) = (fun x => exp (lam * (c * f x)))).
    { apply path_forall. intros x. apply ap. cring_paths. }
    assert (r : lam * c * (lam * c) * s2 / 2 = lam * lam * (c * c * s2) / 2) by cring_paths.
    rewrite q, r in *. exact (i, e).
  Qed.

  (** * 2. Chernoff's bound and the Gaussian tail *)

  Theorem chernoff `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f : X -> R) `{!IsMeasurableMap f} (lam t : R) (hl : 0 ≤ lam)
    `{!IsIntegrable (pmeasure P) (fun x => exp (lam * f x))}
    : exp (lam * t) * P (ge_event f t) ≤ expectation P (fun x => exp (lam * f x)).
  Proof.
    exact (markov P (fun x => exp (lam * f x)) (fun x => Rlt_le_incl _ _ (exp_pos _))
             (ge_event f t) (measurable_ge_event f t) (exp (lam * t))
             (fun x e => exp_le _ _ (Rmult_le_compat_l _ _ _ hl e))).
  Qed.

  Theorem subgaussian_tail `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f : X -> R) `{!IsMeasurableMap f} (s2 : R) (hs : 0 < s2)
    (h : SubGaussian P f s2) (t : R) (ht : 0 ≤ t)
    : P (ge_event f t) ≤ exp (- (t * t) / (2 * s2)).
  Proof.
    set (lam := t / s2).
    assert (hl : 0 ≤ lam) by exact (Rmult_le_pos _ _ ht (Rlt_le_incl _ _ (Rinv_pos _ hs))).
    assert (el : lam = t / s2) by reflexivity. clearbody lam.
    destruct (h lam) as [i e].
    pose proof (Rle_trans _ _ _ (chernoff P f lam t hl) e) as c.
    assert (z : P (ge_event f t) = exp (- (lam * t)) * (exp (lam * t) * P (ge_event f t))).
    { transitivity ((exp (lam * t) * exp (- (lam * t))) * P (ge_event f t));
        [rewrite exp_mult_opp |]; cring_paths. }
    rewrite z.
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos _)) c) _).
    rewrite <- exp_plus.
    assert (q : - (lam * t) + lam * lam * s2 / 2 = - (t * t) / (2 * s2)).
    { rewrite el. cfield_paths.
      repeat split; first [exact (Rlt_neq _ hs) | exact (Rlt_neq _ Rlt_0_2)]. }
    rewrite q. exact (Rle_refl _).
  Qed.

  Definition abs_ge_event `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (f : X -> R) (t : R) : X -> HProp
    := fun x => Build_HProp (t ≤ Rabs (f x)).

  Theorem subgaussian_tail_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f : X -> R) `{!IsMeasurableMap f} (s2 : R) (hs : 0 < s2)
    (h : SubGaussian P f s2) (t : R) (ht : 0 ≤ t)
    : P (abs_ge_event f t) ≤ 2 * exp (- (t * t) / (2 * s2)).
  Proof.
    pose proof (subgaussian_tail P f s2 hs h t ht) as t1.
    pose proof (subgaussian_tail P (fun x => - f x) s2 hs (subgaussian_opp P f s2 h) t ht) as t2.
    pose proof (measurable_ge_event f t) as m1.
    pose proof (measurable_ge_event (fun x => - f x) t) as m2.
    assert (sub : subset (abs_ge_event f t) (ge_event f t ⊔ ge_event (fun x => - f x) t)).
    { intros x a. cbn in a. destruct (Rle_lt_dec 0 (f x)) as [l | l].
      - apply tr. left. rewrite (Rabs_pos_eq _ l) in a. exact a.
      - apply tr. right. rewrite (Rabs_left _ l) in a. exact a. }
    refine (Rle_trans _ _ _ (measure_mono P _ _ (measurable_ge_event (fun x => Rabs (f x)) t)
                               (measurable_join _ _ m1 m2) sub) _).
    refine (Rle_trans _ _ _ (prob_join_le P _ _ m1 m2) _).
    assert (z : 2 * exp (- (t * t) / (2 * s2))
                = exp (- (t * t) / (2 * s2)) + exp (- (t * t) / (2 * s2))) by cring_paths.
    rewrite z. exact (Rplus_le_compat _ _ _ _ t1 t2).
  Qed.

  (** * 3. Hoeffding's lemma *)

  (** A measurable function with values in [[a, b]] is integrable. *)
  Lemma integrable_between `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f : X -> R) `{!IsMeasurableMap f} (a b : R)
    (hf : forall x, (a ≤ f x) * (f x ≤ b))
    : IsIntegrable (pmeasure P) f.
  Proof.
    refine (integrable_bounded P f (Rabs a + Rabs b) _). intros x. destruct (hf x) as [l u].
    pose proof (Rle_abs b) as rb. pose proof (Rabs_pos a) as ra. pose proof (Rabs_pos b) as rb'.
    pose proof (Rle_abs (- a)) as ra'. rewrite Rabs_Ropp in ra'.
    destruct (Rle_lt_dec 0 (f x)) as [s | s].
    - rewrite (Rabs_pos_eq _ s). linarith.
    - rewrite (Rabs_left _ s). linarith.
  Qed.

  Theorem hoeffding_lemma `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f : X -> R) `{!IsMeasurableMap f} (a b : R) (hab : a < b)
    (hf : forall x, (a ≤ f x) * (f x ≤ b)) (h0 : expectation P f = 0)
    : SubGaussian P f ((b - a) * (b - a) / 4).
  Proof.
    intros lam. pose proof (integrable_between P f a b hf) as if_.
    assert (a0 : a ≤ 0).
    { rewrite <- h0, <- (expectation_const P a).
      exact (expectation_mono P _ _ (fun x => fst (hf x))). }
    assert (b0 : 0 ≤ b).
    { rewrite <- h0, <- (expectation_const P b).
      exact (expectation_mono P _ _ (fun x => snd (hf x))). }
    assert (ie : IsIntegrable (pmeasure P) (fun x => exp (lam * f x))).
    { refine (integrable_bounded P _ (exp (lam * a) + exp (lam * b)) _).
      intros x. destruct (hf x) as [l u].
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (exp_pos _))). exact (exp_between lam a b _ l u). }
    split; [exact ie |].
    set (c0 := (b * exp (lam * a) - a * exp (lam * b)) / (b - a)).
    set (c1 := (exp (lam * b) - exp (lam * a)) / (b - a)).
    assert (ba : 0 < b - a) by linarith.
    assert (ch : forall x, exp (lam * f x) ≤ c0 + c1 * f x).
    { intros x. destruct (hf x) as [l u].
      refine (Rle_trans _ _ _ (exp_chord lam a b (f x) hab l u) _).
      assert (z : ((b - f x) * exp (lam * a) + (f x - a) * exp (lam * b)) / (b - a)
                  = c0 + c1 * f x).
      { unfold c0, c1. cfield_paths. exact (Rlt_neq _ ba). }
      rewrite z. exact (Rle_refl _). }
    refine (Rle_trans _ _ _ (expectation_mono P _ _ ch) _).
    rewrite (expectation_plus P (fun _ => c0) (fun x => c1 * f x)), (expectation_const P c0),
      (expectation_scal P c1 f), h0.
    assert (z : c0 + c1 * 0 = c0) by cring_paths. rewrite z.
    assert (z' : lam * lam * ((b - a) * (b - a) / 4) / 2
                 = lam * lam * ((b - a) * (b - a)) / (2 * 4)).
    { cfield_paths. hb_nonzero. }
    rewrite z'. exact (hoeffding_chord lam a b hab a0 b0).
  Qed.

End SubGaussian.
