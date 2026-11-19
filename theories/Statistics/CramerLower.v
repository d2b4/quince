(** Cramér's theorem on the real line, the lower bound at one tilt. For
    an independent sequence [f] of real variables with one law and every
    exponential moment finite, take [λ ≥ 0] whose tilted mean is [b],
    that is [E[e^{λ f 0} (f 0 - b)] = 0], and [a < b]. Expanding
    [(Sₙ - nb)²] into the products [(f j - b)(f k - b)] and factoring
    each [E[e^{λSₙ}(f j - b)(f k - b)]] over the independent terms
    ([expectation_block_prod]) kills every term with [j ≠ k], so
    [E[e^{λSₙ}(Sₙ - nb)²] = n V M(λ)ⁿ] with [V] the tilted second moment
    about [b] ([exp_sum_square_moment]). On the window
    [|Sₙ - nb| < n(b - a)], [Sₙ ≥ na] and [e^{λSₙ} ≤ e^{λn(2b - a)}];
    off it, Chebyshev's [1 ≤ (Sₙ - nb)²/(n(b - a))²]. Taking expectations,
    [e^{-n(λ(2b - a) - ln M(λ))} (1 - V/(n(b - a)²)) ≤ P(Sₙ ≥ na)]
    ([cramer_lower_tilted]). This is the hint's step 4, which replaces
    the central limit theorem under the tilted law of the source's proof
    by Chebyshev's inequality; choosing [λ] and letting [b ↓ a] is the
    map row's next part.

    Original, following Poisat, *Introduction to Large Deviations*
    (lecture notes, Université Paris-Dauphine PSL, dated December 19,
    2025), Theorem 1.1 and the lower bound of
    its proof (pp. 3-4), read and rendered.

    Contents:
    1. The second moment of the sum under the tilt
    2. The lower bound at one tilt

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln InfiniteProduct ProductRange.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation
  Independence MarkovIntegral SubGaussian IndependentBlock VarianceSum.
From Quince.Statistics Require Import CramerUpper CramerTilt.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Cramer.

  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R).

  Section Sequence.

    Context (f : nat -> X -> R) (hlaw : forall k, law P (f k) = law P (f 0%nat)).

    (** * 1. The second moment of the sum under the tilt *)

    Lemma exp_sum_square `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
        (hi : IndependentRVSeq P f)
        (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * f 0%nat x)))
        (lam b : R) (n : nat)
      (hb : expectation P (fun x => exp (lam * f 0%nat x) * (f 0%nat x - b)) = 0)
      : IsIntegrable (pmeasure P) (fun x => exp (lam * sum_range (fun k => f k x) n)
                                   * ((sum_range (fun k => f k x) n - INR n * b)
                                      * (sum_range (fun k => f k x) n - INR n * b)))
        * (expectation P (fun x => exp (lam * sum_range (fun k => f k x) n)
                                   * ((sum_range (fun k => f k x) n - INR n * b)
                                      * (sum_range (fun k => f k x) n - INR n * b)))
           = INR n * tilted_spread P (f 0%nat) lam b * exp (INR n * ln (mgf P (f 0%nat) lam))).
    Proof.
      pose (M := mgf P (f 0%nat) lam).
      pose (W := expectation P
                   (fun x => exp (lam * f 0%nat x) * ((f 0%nat x - b) * (f 0%nat x - b)))).
      assert (mpk : forall j i, IsMeasurableMap (pick b j i)).
      { intros j i. unfold pick. destruct (dec (i = j)).
        - exact (measurable_real_plus (fun y : R => y) (fun _ : R => - b)).
        - exact (measurable_real_const 1). }
      (* The term [(j, k)] of the square: [e^{λ y}] at every index, times
         [y - b] at [j] and at [k]. *)
      pose (h := fun (j k i : nat) (y : R) => exp (lam * y) * (pick b j i y * pick b k i y)).
      assert (hh : forall j k i, IsMeasurableMap (h j k i)).
      { intros j k i. unfold h. pose proof (mpk j i). pose proof (mpk k i).
        pose proof (measurable_exp_scal lam (fun y : R => y)).
        pose proof (measurable_real_mult (pick b j i) (pick b k i)).
        exact (measurable_real_mult (fun y => exp (lam * y)) (fun y => pick b j i y * pick b k i y)). }
      assert (hint0 : forall j k i, IsIntegrable (pmeasure P) (fun x => h j k i (f 0%nat x))).
      { intros j k i. pose proof (integrable_exp_square P (f 0%nat) hexp lam b). pose proof (hexp lam).
        assert (ii : IsIntegrable (pmeasure P) (fun x => exp (lam * f 0%nat x)
                       + exp (lam * f 0%nat x) * ((f 0%nat x - b) * (f 0%nat x - b))))
          by exact (integrable_plus _ _ _).
        assert (mh : IsMeasurableMap (fun x => h j k i (f 0%nat x))) by exact (measurable_compose _ _).
        refine (integrable_dominated _ _ _ _). intros x. unfold h.
        set (y := f 0%nat x). pose proof (exp_pos (lam * y)) as p0.
        pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ p0) (Rle_0_sqr (y - b))) as q0.
        assert (z : exp (lam * y) * 0 = 0) by cring_paths. rewrite z in q0.
        assert (s : 0 ≤ exp (lam * y) + exp (lam * y) * ((y - b) * (y - b))) by linarith.
        rewrite Rabs_mult, (Rabs_pos_eq (exp (lam * y))), (Rabs_pos_eq _ s);
          [| exact (Rlt_le_incl _ _ p0)].
        assert (q : exp (lam * y) + exp (lam * y) * ((y - b) * (y - b))
                    = exp (lam * y) * (1 + (y - b) * (y - b))) by cring_paths.
        rewrite q. exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ p0) (pick_pair_bound b y j k i)). }
      assert (hint : forall j k i, IsIntegrable (pmeasure P) (fun x => h j k i (f i x))).
      { intros j k i. refine (@integrable_of_law _ _ _ _ _ P _ (f i) _ (h j k i) _). rewrite hlaw.
        exact (@integrable_law _ _ _ _ _ P _ (f 0%nat) _ (h j k i) _ (hint0 j k i)). }
      assert (hE : forall j k i, expectation P (fun x => h j k i (f i x))
                                 = expectation P (fun x => h j k i (f 0%nat x))).
      { intros j k i.
        rewrite <- (expectation_law P (f i) (h j k i)), hlaw, (expectation_law P (f 0%nat) (h j k i)).
        reflexivity. }
      assert (hblock : forall j k x, (j < n)%nat -> (k < n)%nat ->
        block_prod f (h j k) n x
        = exp (lam * sum_range (fun i => f i x) n) * ((f j x - b) * (f k x - b))).
      { intros j k x hj hk. unfold block_prod, h.
        rewrite !prod_range_mult, (sum_range_mult_l lam (fun i => f i x) n), exp_sum_range.
        unfold pick. rewrite (prod_range_pick (fun i => f i x - b) j n hj),
          (prod_range_pick (fun i => f i x - b) k n hk).
        reflexivity. }
      assert (hsum : (fun x => exp (lam * sum_range (fun k => f k x) n)
                       * ((sum_range (fun k => f k x) n - INR n * b)
                          * (sum_range (fun k => f k x) n - INR n * b)))
        = (fun x => sum_range (fun j => sum_range (fun k => block_prod f (h j k) n x) n) n)).
      { apply path_forall. intros x.
        set (E := exp (lam * sum_range (fun k => f k x) n)).
        rewrite INR_of_nat, <- sum_range_minus_const.
        set (Y := fun k => f k x - b).
        rewrite (sum_range_mult_r (sum_range Y n) Y n), (sum_range_mult_l E).
        apply fold_range_ext. intros j hj.
        rewrite (sum_range_mult_l (Y j) Y n), (sum_range_mult_l E).
        apply fold_range_ext. intros k hk. rewrite (hblock j k x hj hk). unfold E, Y. cring_paths. }
      rewrite hsum.
      (* Each factor's expectation: [W] at [i = j = k], [0] at exactly one
         of them by [hb], and [M] elsewhere. *)
      assert (hc : forall j k i, expectation P (fun x => h j k i (f 0%nat x))
        = if dec (i = j) then (if dec (i = k) then W else 0)
          else (if dec (i = k) then 0 else M)).
      { intros j k i. unfold h, pick. destruct (dec (i = j)), (dec (i = k)).
        - reflexivity.
        - rewrite <- hb. apply ap. apply path_forall. intros x. cring_paths.
        - rewrite <- hb. apply ap. apply path_forall. intros x. cring_paths.
        - unfold M, mgf. apply ap. apply path_forall. intros x. cring_paths. }
      assert (bp : forall j k, IsIntegrable (pmeasure P) (block_prod f (h j k) n)
        * (expectation P (block_prod f (h j k) n)
           = prod_range (fun i => expectation P (fun x => h j k i (f 0%nat x))) n)).
      { intros j k. destruct (expectation_block_prod P f hm hi (h j k) (hh j k) (hint j k) n) as [i e].
        refine (i, _). rewrite e. apply fold_range_ext. intros l _. exact (hE j k l). }
      pose proof (fun j => integrable_sum_range P (fun k => block_prod f (h j k) n)
                             (fun k => fst (bp j k)) n) as ij.
      refine (integrable_sum_range P _ ij n, _).
      rewrite (expectation_sum_range P _ ij n).
      pose proof (mgf_pos P (f 0%nat) hexp lam) as Mpos. fold M in Mpos.
      assert (pM : prod_range (fun _ => M) n = exp (INR n * ln M)).
      { transitivity (prod_range (fun _ => exp (ln M)) n).
        - apply fold_range_ext. intros i _. symmetry. exact (exp_ln _ Mpos).
        - rewrite <- exp_sum_range, sum_range_const, INR_of_nat. reflexivity. }
      transitivity (sum_range (fun _ => tilted_spread P (f 0%nat) lam b * exp (INR n * ln M)) n).
      2: { rewrite sum_range_const, INR_of_nat. unfold M. cring_paths. }
      apply fold_range_ext. intros j hj.
      rewrite (expectation_sum_range P (fun k => block_prod f (h j k) n) (fun k => fst (bp j k)) n).
      transitivity (sum_range (fun k => if dec (k = j)
        then prod_range (fun i => expectation P (fun x => h j j i (f 0%nat x))) n else 0) n).
      - apply fold_range_ext. intros k hk. rewrite (snd (bp j k)).
        destruct (dec (k = j)) as [p | ne]; [destruct p; reflexivity |].
        apply (prod_range_zero _ j n hj). rewrite hc.
        destruct (dec (j = j)) as [_ | ne']; [| destruct (ne' idpath)].
        destruct (dec (j = k)) as [p | _]; [destruct (ne p^) | reflexivity].
      - rewrite (sum_range_pick _ j n hj).
        assert (q : prod_range (fun i => expectation P (fun x => h j j i (f 0%nat x))) n
                    = prod_range (fun i => if dec (i = j) then W else M) n).
        { apply fold_range_ext. intros i _. rewrite hc. destruct (dec (i = j)); reflexivity. }
        rewrite q. pose proof (prod_range_swap W M j n hj) as s. rewrite pM in s.
        unfold tilted_spread.
        transitivity ((prod_range (fun i => if dec (i = j) then W else M) n * M) / M).
        + cfield_paths. exact (Rlt_neq _ Mpos).
        + rewrite s. unfold W, M in *. cfield_paths. exact (Rlt_neq _ Mpos).
    Qed.

    (** [E[e^{λSₙ}(Sₙ - nb)²] = n V M(λ)ⁿ] when the tilted mean is [b]. *)
    Theorem exp_sum_square_moment `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
        (hi : IndependentRVSeq P f)
        (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * f 0%nat x)))
        (lam b : R) (n : nat)
      (hb : expectation P (fun x => exp (lam * f 0%nat x) * (f 0%nat x - b)) = 0)
      : expectation P (fun x => exp (lam * sum_range (fun k => f k x) n)
                                * ((sum_range (fun k => f k x) n - INR n * b)
                                   * (sum_range (fun k => f k x) n - INR n * b)))
        = INR n * tilted_spread P (f 0%nat) lam b * exp (INR n * ln (mgf P (f 0%nat) lam)).
    Proof.
      exact (snd (exp_sum_square hm hi hexp lam b n hb)).
    Qed.

    (** * 2. The lower bound at one tilt *)

    Theorem cramer_lower_tilted `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
        (hi : IndependentRVSeq P f)
        (hexp : forall lam, IsIntegrable (pmeasure P) (fun x => exp (lam * f 0%nat x)))
        (a b lam : R) (hab : a < b) (hl : 0 ≤ lam)
      (hb : expectation P (fun x => exp (lam * f 0%nat x) * (f 0%nat x - b)) = 0)
      (n : nat) (hn : (0 < n)%nat)
      : exp (- (INR n * (lam * (2 * b - a) - ln (mgf P (f 0%nat) lam))))
          * (1 - tilted_spread P (f 0%nat) lam b / (INR n * ((b - a) * (b - a))))
        ≤ P (ge_event (fun x => sum_range (fun k => f k x) n) (INR n * a)).
    Proof.
      pose (S := fun x => sum_range (fun k => f k x) n).
      assert (mS : IsMeasurableMap S) by exact (measurable_sum_range f hm n).
      pose (E := ge_event S (INR n * a)).
      assert (mE : is_measurable E) by exact (measurable_ge_event S _).
      pose proof (INR_pos n hn) as np.
      pose (D := INR n * (b - a)).
      assert (Dp : 0 < D) by (apply Rmult_lt_0_compat; [exact np | linarith]).
      pose (c := lam * (INR n * (2 * b - a))).
      pose (u := fun x => exp (lam * S x)).
      pose (v := fun x => exp (lam * S x) * ((S x - INR n * b) * (S x - INR n * b))).
      (* Off the window [|Sₙ - nb| < D] the left side is at most [0]; on it
         [Sₙ ≥ na] and [e^{λSₙ} ≤ e^c]. *)
      assert (pw : forall x, u x + (- / (D * D)) * v x ≤ exp c * rind E x).
      { intros x. unfold u, v. set (s := S x). set (T := s - INR n * b).
        pose proof (exp_pos (lam * s)) as up. pose proof (exp_pos c) as cp.
        pose proof (rind_nonneg E x) as r0.
        assert (DD : 0 < D * D) by exact (Rmult_lt_0_compat _ _ Dp Dp).
        pose proof (Rinv_pos _ DD) as iD.
        assert (T2 : 0 ≤ T * T) by exact (Rle_0_sqr T).
        assert (vpos : 0 ≤ / (D * D) * (exp (lam * s) * (T * T))).
        { apply Rmult_le_pos; [exact (Rlt_le_incl _ _ iD) |].
          exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ up) T2). }
        assert (rp : 0 ≤ exp c * rind E x) by exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ cp) r0).
        assert (q : exp (lam * s) + - / (D * D) * (exp (lam * s) * (T * T))
                    = exp (lam * s) - / (D * D) * (exp (lam * s) * (T * T))) by cring_paths.
        rewrite q. destruct (Rle_lt_dec D (Rabs T)) as [far | near].
        - assert (TT : D * D ≤ T * T).
          { assert (q' : T * T = Rabs T * Rabs T).
            { rewrite <- Rabs_mult. symmetry. apply Rabs_pos_eq. exact T2. }
            rewrite q'.
            refine (Rle_trans _ (D * Rabs T) _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ Dp) far) _).
            rewrite (Rmult_comm D (Rabs T)). exact (Rmult_le_compat_l _ _ _ (Rabs_pos T) far). }
          assert (big : exp (lam * s) ≤ / (D * D) * (exp (lam * s) * (T * T))).
          { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ iD up)) TT) as w.
            assert (q1 : / (D * D) * exp (lam * s) * (D * D) = exp (lam * s)).
            { cfield_paths. exact (Rlt_neq _ Dp). }
            assert (q2 : / (D * D) * exp (lam * s) * (T * T)
                         = / (D * D) * (exp (lam * s) * (T * T))) by cring_paths.
            rewrite q1, q2 in w. exact w. }
          linarith.
        - pose proof (Rabs_opp_le T) as l1. pose proof (Rle_abs T) as l2.
          assert (inE : E x).
          { unfold E, ge_event. change (INR n * a ≤ s). unfold T, D in *.
            assert (q' : INR n * (b - a) = INR n * b - INR n * a) by cring_paths.
            rewrite q' in near. linarith. }
          rewrite (rind_in E x inE).
          assert (sl : lam * s ≤ c).
          { unfold c. apply Rmult_le_compat_l; [exact hl |]. unfold T, D in *.
            assert (q' : INR n * (2 * b - a) = INR n * b + INR n * (b - a)) by cring_paths.
            rewrite q'. linarith. }
          pose proof (exp_le _ _ sl).
          assert (q1 : exp c * 1 = exp c) by cring_paths. rewrite q1. linarith. }
      destruct (exp_sum_moment P f hlaw hm hi hexp n lam) as [iu eu].
      destruct (exp_sum_square hm hi hexp lam b n hb) as [iv ev].
      change (IsIntegrable (pmeasure P) u) in iu.
      change (expectation P u = exp (INR n * ln (mgf P (f 0%nat) lam))) in eu.
      change (IsIntegrable (pmeasure P) v) in iv.
      change (expectation P v = INR n * tilted_spread P (f 0%nat) lam b
                                * exp (INR n * ln (mgf P (f 0%nat) lam))) in ev.
      pose proof (integrable_prind P E mE) as ir.
      assert (mv : IsMeasurableMap v).
      { pose proof (measurable_exp_scal lam S).
        pose proof (measurable_real_plus S (fun _ => - (INR n * b))).
        pose proof (measurable_real_square (fun x => S x + - (INR n * b))).
        exact (measurable_real_mult (fun x => exp (lam * S x))
                 (fun x => (S x - INR n * b) * (S x - INR n * b))). }
      assert (il : IsIntegrable (pmeasure P) (fun x => u x + (- / (D * D)) * v x)).
      { pose proof (integrable_scal (pmeasure P) (- / (D * D)) v). exact (integrable_plus _ _ _). }
      assert (iR : IsIntegrable (pmeasure P) (fun x => exp c * rind E x))
        by exact (integrable_scal _ _ _).
      pose proof (expectation_mono P _ _ pw) as m.
      rewrite (expectation_plus P u (fun x => - / (D * D) * v x)), (expectation_scal P _ v), eu, ev in m.
      rewrite (expectation_scal P _ (rind E)), (expectation_rind P E mE) in m.
      set (K := exp (INR n * ln (mgf P (f 0%nat) lam))) in m.
      assert (e1 : exp (- (INR n * (lam * (2 * b - a) - ln (mgf P (f 0%nat) lam)))) = exp (- c) * K).
      { unfold K, c. rewrite <- exp_plus. apply ap. cring_paths. }
      rewrite e1.
      assert (e2 : exp (- c) * K * (1 - tilted_spread P (f 0%nat) lam b / (INR n * ((b - a) * (b - a))))
        = exp (- c) * (K + - / (D * D) * (INR n * tilted_spread P (f 0%nat) lam b * K))).
      { unfold D. cfield_paths. split; apply Rlt_neq; [exact np | linarith]. }
      rewrite e2.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (- c))) m) as m2.
      refine (Rle_trans _ _ _ m2 _).
      assert (e3 : exp (- c) * (exp c * P E) = P E).
      { transitivity ((exp (- c) * exp c) * P E); [cring_paths |]. rewrite <- exp_plus.
        assert (z : - c + c = 0) by cring_paths. rewrite z, exp_0. cring_paths. }
      rewrite e3. exact (Rle_refl _).
    Qed.

  End Sequence.

End Cramer.
