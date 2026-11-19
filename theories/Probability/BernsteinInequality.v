(** Bernstein's inequality for sums of independent bounded variables.
    For [X] of mean zero with [|X| ≤ K] and [|λ| K < 3],
    [E e^{λ X} ≤ exp (g(λ) E X²)] with [g(λ) = (λ²/2) / (1 - |λ| K/3)]:
    apply [ExpBernsteinBound.exp_bernstein_bound] at [z = λ X], where
    [1 - |z|/3 ≥ 1 - |λ| K/3], take expectations (the linear term
    vanishes) and use [1 + y ≤ e^y]. For an independent sequence the
    bounds multiply, as in [Hoeffding.subgaussian_sum]. Chernoff's bound
    at [λ = t / (v + K t/3)], for any [v > 0] at least the variance
    [σ² = Σ E Xᵢ²], gives
    [P (Σ Xᵢ ≥ t) ≤ exp (- (t²/2) / (v + K t/3))], and twice that bounds
    [P (|Σ Xᵢ| ≥ t)].

    Original, following Vershynin, *High-Dimensional Probability*, 1st
    ed. (2018; the author's PDF of 2024-05-20), Theorem 2.8.4 and
    Exercises 2.8.5 and 2.8.6, p. 38, for the statements. The tail is
    stated for any [v ≥ σ²], [v > 0]; the book's is the case [v = σ²]
    when [σ² > 0], and its case [σ² = 0] is not stated here.

    Contents:
    1. The moment generating function of one bounded variable
    2. Sums of independent bounded variables
    3. Bernstein's inequality

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp ExpSeries ExpModel ExpBernsteinBound InfiniteProduct.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  MeasureMonotone.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  MarkovIntegral SubGaussian IndependentBlock.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** The exponent's factor [g(λ) = (λ²/2) / (1 - |λ| K/3)]. *)
Definition bernstein_g `{lem : ExcludedMiddle} `{ua : Univalence}
    (K lam : R) : R := (lam * lam / 2) / (1 - Rabs lam * K / 3).

Example bernstein_g_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
    (K : R) : bernstein_g K 1 = (1 * 1 / 2) / (1 - Rabs 1 * K / 3)
  := idpath.

Lemma bernstein_g_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    (K lam : R) (hl : Rabs lam * K < 3) : 0 ≤ bernstein_g K lam.
Proof.
  unfold bernstein_g.
  assert (d : 0 < 1 - Rabs lam * K / 3) by linarith.
  refine (Rmult_le_pos _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ d))).
  exact (Rmult_le_pos _ _ (Rle_0_sqr lam) (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))).
Qed.

Section Bernstein.

  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R).

  (** * 1. The moment generating function of one bounded variable *)

  Theorem bernstein_mgf `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : X -> R) `{!IsMeasurableMap f} (K : R)
    (hf : forall x, Rabs (f x) ≤ K) (h0 : expectation P f = 0)
    (lam : R) (hl : Rabs lam * K < 3)
    : IsIntegrable (pmeasure P) (fun x => exp (lam * f x))
      * (expectation P (fun x => exp (lam * f x))
         ≤ exp (bernstein_g K lam * expectation P (fun x => f x * f x))).
  Proof.
    assert (d : 0 < 1 - Rabs lam * K / 3) by linarith.
    assert (hz : forall x, Rabs (lam * f x) ≤ Rabs lam * K).
    { intros x. rewrite Rabs_mult. exact (Rmult_le_compat_l _ _ _ (Rabs_pos lam) (hf x)). }
    assert (ie : IsIntegrable (pmeasure P) (fun x => exp (lam * f x))).
    { refine (integrable_bounded P _ (exp (Rabs lam * K)) _). intros x.
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (exp_pos _))).
      exact (exp_le _ _ (Rle_trans _ _ _ (Rle_abs _) (hz x))). }
    assert (i2 : IsIntegrable (pmeasure P) (fun x => f x * f x)).
    { refine (integrable_bounded P _ (K * K) _). intros x. rewrite Rabs_mult.
      exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rabs_pos _) (hf x))
               (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ (Rabs_pos _) (hf x)) (hf x))). }
    pose proof (integrable_bounded P f K hf) as if_.
    assert (i1 : IsIntegrable (pmeasure P) (fun _ : X => 1)).
    { refine (integrable_bounded P _ 1 _). intros _.
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ Rlt_0_1)). exact (Rle_refl _). }
    pose proof (integrable_scal (pmeasure P) lam f) as il.
    pose proof (integrable_scal (pmeasure P) (bernstein_g K lam) (fun x => f x * f x)) as ig.
    pose proof (integrable_plus (pmeasure P) (fun _ => 1) (fun x => lam * f x)) as i3.
    split; [exact ie |].
    (** The pointwise bound [e^{λ f} ≤ 1 + λ f + g(λ) f²]. *)
    assert (pw : forall x, exp (lam * f x) ≤ 1 + lam * f x + bernstein_g K lam * (f x * f x)).
    { intros x. assert (z3 : Rabs (lam * f x) < 3) by exact (Rle_lt_trans _ _ _ (hz x) hl).
      refine (Rle_trans _ _ _ (exp_bernstein_bound _ z3) _).
      apply Rplus_le_compat_l.
      assert (c : / (1 - Rabs (lam * f x) / 3) ≤ / (1 - Rabs lam * K / 3)).
      { apply Rinv_le_contravar; [exact d |]. pose proof (hz x); linarith. }
      assert (e1 : lam * f x * (lam * f x) / 2 / (1 - Rabs (lam * f x) / 3)
                   = (f x * f x * (lam * lam / 2)) * / (1 - Rabs (lam * f x) / 3)) by cring_paths.
      assert (e2 : bernstein_g K lam * (f x * f x)
                   = (f x * f x * (lam * lam / 2)) * / (1 - Rabs lam * K / 3))
        by (unfold bernstein_g; cring_paths).
      rewrite e1, e2. refine (Rmult_le_compat_l _ _ _ _ c).
      exact (Rmult_le_pos _ _ (Rle_0_sqr _)
               (Rmult_le_pos _ _ (Rle_0_sqr _) (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2)))). }
    refine (Rle_trans _ _ _ (expectation_mono P _ _ pw
              (IsIntegrable1 := integrable_plus (pmeasure P) (fun x => 1 + lam * f x)
                                  (fun x => bernstein_g K lam * (f x * f x)))) _).
    rewrite (expectation_plus P (fun x => 1 + lam * f x) (fun x => bernstein_g K lam * (f x * f x))),
      (expectation_plus P (fun _ => 1) (fun x => lam * f x)), (expectation_const P),
      (expectation_scal P lam f), (expectation_scal P (bernstein_g K lam) (fun x => f x * f x)), h0.
    assert (z : 1 + lam * 0 + bernstein_g K lam * expectation P (fun x => f x * f x)
                = 1 + bernstein_g K lam * expectation P (fun x => f x * f x)) by cring_paths.
    rewrite z, exp_is_series. exact (exps_ineq1_le _).
  Qed.

  (** * 2. Sums of independent bounded variables *)

  Section Sums.

    Context (f : nat -> X -> R) (K : R).

    (** The variance [σ² = Σ_{k < n} E (f k)²] of the sum. *)
    Definition bernstein_variance `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : R
      := sum_range (fun k => expectation P (fun x => f k x * f k x)) n.

    Theorem bernstein_mgf_sum `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
        (hi : IndependentRVSeq P f) (hf : forall k x, Rabs (f k x) ≤ K)
        (h0 : forall k, expectation P (f k) = 0) (n : nat) (lam : R) (hl : Rabs lam * K < 3)
      : IsIntegrable (pmeasure P) (fun x => exp (lam * sum_range (fun k => f k x) n))
        * (expectation P (fun x => exp (lam * sum_range (fun k => f k x) n))
           ≤ exp (bernstein_g K lam * bernstein_variance n)).
    Proof.
      pose (b := fun k => bernstein_mgf (f k) K (hf k) (h0 k) lam hl).
      pose (h := fun (_ : nat) (y : R) => exp (lam * y)).
      assert (hh : forall k, IsMeasurableMap (h k))
        by (intros k; exact (measurable_exp_scal lam (fun y : R => y))).
      pose proof (expectation_block_prod P f hm hi h hh (fun k => fst (b k)) n) as [i e].
      assert (q : block_prod f h n = (fun x => exp (lam * sum_range (fun k => f k x) n))).
      { apply path_forall. intros x. unfold block_prod, h.
        rewrite sum_range_mult_l, exp_sum_range. reflexivity. }
      rewrite q in i, e. refine (i, _). rewrite e.
      refine (Rle_trans _ _ _ (prod_range_le _ _
                (fun k => expectation_nonneg P _ (fun x => Rlt_le_incl _ _ (exp_pos _)))
                (fun k => snd (b k)) n) _).
      rewrite <- exp_sum_range. unfold bernstein_variance. rewrite sum_range_mult_l.
      exact (Rle_refl _).
    Qed.

    (** * 3. Bernstein's inequality *)

    Theorem bernstein_inequality `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
        (hi : IndependentRVSeq P f) (hf : forall k x, Rabs (f k x) ≤ K)
        (h0 : forall k, expectation P (f k) = 0) (hK : 0 ≤ K) (n : nat) (v : R) (hv : 0 < v)
      (hs : bernstein_variance n ≤ v) (t : R) (ht : 0 ≤ t)
      : P (ge_event (fun x => sum_range (fun k => f k x) n) t)
        ≤ exp (- (t * t / 2) / (v + K * t / 3)).
    Proof.
      assert (hD : 0 < v + K * t / 3) by (pose proof (Rmult_le_pos _ _ hK ht); linarith).
      set (D := v + K * t / 3) in *.
      assert (ev : v = D - K * t / 3) by (unfold D; cring_paths). clearbody D.
      (** Chernoff's bound at [λ = t / D], where [1 - λ K/3 = v / D]. *)
      set (lam := t / D).
      assert (hl0 : 0 ≤ lam) by exact (Rmult_le_pos _ _ ht (Rlt_le_incl _ _ (Rinv_pos _ hD))).
      assert (e1 : 1 - Rabs lam * K / 3 = v / D).
      { rewrite (Rabs_pos_eq _ hl0), ev. unfold lam. cfield_paths.
        assert (p3 : (0 : R) < 3) by linarith. split; apply Rlt_neq; assumption. }
      assert (hl : Rabs lam * K < 3).
      { assert (q : 0 < v / D) by exact (Rmult_lt_0_compat _ _ hv (Rinv_pos _ hD)). linarith. }
      pose proof (measurable_sum_range f hm n) as mS.
      destruct (bernstein_mgf_sum hm hi hf h0 n lam hl) as [i e].
      pose proof (Rle_trans _ _ _ (chernoff P (fun x => sum_range (fun k => f k x) n) lam t hl0) e)
        as c.
      pose proof (Rmult_le_compat_l _ _ _ (bernstein_g_nonneg K lam hl) hs) as gv.
      set (A := ge_event (fun x => sum_range (fun k => f k x) n) t) in *.
      assert (z : P A = exp (- (lam * t)) * (exp (lam * t) * P A)).
      { transitivity ((exp (lam * t) * exp (- (lam * t))) * P A); [rewrite exp_mult_opp |];
          cring_paths. }
      rewrite z.
      refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos _))
                                 (Rle_trans _ _ _ c (exp_le _ _ gv))) _).
      rewrite <- exp_plus.
      assert (q : - (lam * t) + bernstein_g K lam * v = - (t * t / 2) / D).
      { unfold bernstein_g. rewrite e1. unfold lam. cfield_paths.
        repeat split; apply Rlt_neq; first [exact hD | exact hv | exact Rlt_0_2]. }
      rewrite q. exact (Rle_refl _).
    Qed.

  End Sums.

  Theorem bernstein_inequality_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
    (hi : IndependentRVSeq P f) (K : R) (hK : 0 ≤ K) (hf : forall k x, Rabs (f k x) ≤ K)
    (h0 : forall k, expectation P (f k) = 0) (n : nat) (v : R) (hv : 0 < v)
    (hs : bernstein_variance f n ≤ v) (t : R) (ht : 0 ≤ t)
    : P (abs_ge_event (fun x => sum_range (fun k => f k x) n) t)
      ≤ 2 * exp (- (t * t / 2) / (v + K * t / 3)).
  Proof.
    (** [-f] satisfies the same hypotheses. *)
    pose proof (independent_seq_compose P f hi (fun _ y => - y) (fun _ => _)) as hi'. cbn beta in hi'.
    assert (hm' : forall k, IsMeasurableMap (fun x => - f k x)) by (intros k; exact _).
    assert (hf' : forall k x, Rabs (- f k x) ≤ K) by (intros k x; rewrite Rabs_Ropp; exact (hf k x)).
    assert (h0' : forall k, expectation P (fun x => - f k x) = 0).
    { intros k. rewrite (expectation_opp P (f k)), h0. cring_paths. }
    assert (hs' : bernstein_variance (fun k x => - f k x) n ≤ v).
    { assert (ev : bernstein_variance (fun k x => - f k x) n = bernstein_variance f n).
      { unfold bernstein_variance. apply ap011; [| reflexivity]. apply path_forall. intros k.
        apply ap. apply path_forall. intros x. cring_paths. }
      rewrite ev. exact hs. }
    pose proof (bernstein_inequality (fun k x => - f k x) K hm' hi' hf' h0' hK n v hv hs' t ht) as t2.
    pose proof (bernstein_inequality f K hm hi hf h0 hK n v hv hs t ht) as t1.
    cbn beta in t2.
    assert (ef : (fun x => sum_range (fun k => - f k x) n) = (fun x => - sum_range (fun k => f k x) n))
      by (apply path_forall; intros x; exact (sum_range_neg _ _)).
    rewrite ef in t2.
    (** The union of the two one-sided events. *)
    set (S := fun x => sum_range (fun k => f k x) n) in *.
    assert (mS : IsMeasurableMap S) by exact (measurable_sum_range f hm n).
    pose proof (measurable_ge_event S t) as m1.
    pose proof (measurable_ge_event (fun x => - S x) t) as m2.
    assert (sub : subset (abs_ge_event S t) (ge_event S t ⊔ ge_event (fun x => - S x) t)).
    { intros x a. cbn in a. destruct (Rle_lt_dec 0 (S x)) as [l | l].
      - apply tr. left. rewrite (Rabs_pos_eq _ l) in a. exact a.
      - apply tr. right. rewrite (Rabs_left _ l) in a. exact a. }
    refine (Rle_trans _ _ _ (measure_mono P _ _ (measurable_ge_event (fun x => Rabs (S x)) t)
                               (measurable_join _ _ m1 m2) sub) _).
    refine (Rle_trans _ _ _ (prob_join_le P _ _ m1 m2) _).
    assert (z : 2 * exp (- (t * t / 2) / (v + K * t / 3))
                = exp (- (t * t / 2) / (v + K * t / 3)) + exp (- (t * t / 2) / (v + K * t / 3)))
      by cring_paths.
    rewrite z. exact (Rplus_le_compat _ _ _ _ t1 t2).
  Qed.

End Bernstein.
