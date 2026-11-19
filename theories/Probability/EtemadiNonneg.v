(** Etemadi's strong law of large numbers for non-negative random
    variables. Let [f₀, f₁, ...] be non-negative, pairwise independent,
    with the law of an integrable [f₀]. Since [Σ P(fₖ ≥ k + 1) ≤ E f₀]
    (Truncation), [fₖ] equals its truncation from some [k] on, almost
    surely, so the sums and the truncated sums [Tₙ] differ by a constant.
    The truncated means tend to [E f₀], so their averages do (Cesaro);
    with the deviation bounds (EtemadiBounds), off a null set [Tₖₙ / kₙ →
    E f₀] along every [index j], and interpolation
    (GeometricInterpolation) gives [Tₙ₊₁ / (n + 1) → E f₀].

    Original; Durrett, *Probability: Theory and Examples*, section 2.4
    (proof of Theorem 2.4.1), and Etemadi, "An elementary proof of the
    strong law of large numbers" (1981), for the argument.

    Contents:
    1. The truncation fails finitely often
    2. The means of the truncated sums
    3. Convergence along the indices
    4. The exceptional set
    5. The law

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders
 HPropLattice Subsets RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Archimedean
  Dist Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder SquareSums Cesaro
  GeometricIndices GeometricInterpolation.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  FiniteMeasure MeasureMonotone MeasurableReal Integrable AlmostEverywhere.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence
  LebesgueExpectation MarkovIntegral VarianceSum BorelCantelli UnionBound NullEvents Truncation
  EtemadiBounds.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
Section EtemadiNonneg.

  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) (f : nat -> X -> R)
    (h0 : forall k x, 0 ≤ f k x).

  (** * 1. The truncation fails finitely often *)

  Definition big `{ua : Univalence} (k : nat) : X -> HProp := ge_event (f k) (INR (S k)).

  Example big_at `{ua : Univalence}
      (k : nat) (x : X) : big k x = Build_HProp (INR (S k) ≤ f k x) := idpath.

  Lemma measurable_big `{lem : ExcludedMiddle} `{ua : Univalence}
      (hm : forall k, IsMeasurableMap (f k)) (k : nat) : is_measurable (big k).
  Proof. exact (@measurable_ge_event _ _ _ _ _ _ (hm k) _). Qed.

  Theorem big_null `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hlaw : forall k, law P (f k) = law P (f 0))
    `{!IsIntegrable (pmeasure P) (f 0%nat)}
    : P (limsup_event big) = 0.
  Proof.
    refine (limsup_null_bounded P big (measurable_big hm) (expectation P (f 0%nat)) _). intro N.
    refine (transport (fun z => z ≤ _) _ (tail_prob_sum P (f 0%nat) (h0 0%nat) N)).
    refine (fold_range_ext _ _ _ _ N _). intros k _.
    exact (ap (fun Q => Q (ge_event idmap (INR (S k)))) (hlaw k))^.
  Qed.

  (** * 2. The means of the truncated sums *)

  Lemma mean_total `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hlaw : forall k, law P (f k) = law P (f 0)) (n : nat)
    : expectation P (total f n)
      = sum_range (fun k => expectation P (fun x => truncate (INR (S k)) (f 0%nat x))) n.
  Proof.
    refine (expectation_sum_range P (cut f) (integrable_cut P f hm h0) n @ _).
    refine (fold_range_ext _ _ _ _ n _). intros k _.
    exact (cut_law P f hm hlaw (truncate (INR (S k))) (IsMeasurableMap0 := measurable_truncate _) k).
  Qed.

  (** The truncated means tend to [E f₀], hence so do their averages. *)
  Lemma mean_total_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hlaw : forall k, law P (f k) = law P (f 0))
    `{!IsIntegrable (pmeasure P) (f 0%nat)}
    : Un_cv (fun n => expectation P (total f (S n)) * / INR (S n)) (expectation P (f 0%nat)).
  Proof.
    refine (Un_cv_ext _ _ _ _ (cesaro _ _ (truncated_mean_cv P (f 0%nat) (h0 0%nat)))).
    intro n. unfold average. rewrite (mean_total hm hlaw). reflexivity.
  Qed.

  (** * 3. Convergence along the indices *)

  Lemma index_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hlaw : forall k, law P (f k) = law P (f 0))
    `{!IsIntegrable (pmeasure P) (f 0%nat)} (j : nat) (x : X)
    (hx : forall i, ~ limsup_event (deviation P f j (/ INR (S i))) x)
    : Un_cv (fun n => total f (index j n) x * / INR (index j n)) (expectation P (f 0%nat)).
  Proof.
    intros eps pe.
    pose proof (Rhalf_pos _ pe) as e2.
    pose proof (archimedes_inv _ e2) as w. strip_truncations. destruct w as [i hi].
    pose proof (eventually_not _ x (hx i)) as w. strip_truncations. destruct w as [m1 hm1].
    pose proof (Un_cv_index (fun n => expectation P (total f n) * / INR n) _ (index j)
                  (index_ge j) (mean_total_cv hm hlaw) _ e2) as w.
    strip_truncations. destruct w as [m2 hm2].
    apply tr. exists (m1 + m2)%nat. intros n hn.
    pose proof (index_pos j n) as pK. set (K := index j n) in *.
    set (T := total f K x). set (E := expectation P (total f K)).
    assert (d1 : Rabs (T - E) < / INR (S i) * INR K).
    { destruct (Rle_lt_dec (/ INR (S i) * INR K) (Rabs (T - E))) as [l | l]; [| exact l].
      destruct (hm1 n (leq_trans (leq_add_r m1 m2) hn) l). }
    assert (d2 : Rdist (E * / INR K) (expectation P (f 0%nat)) < eps / 2).
    { exact (hm2 n (leq_trans (transport (fun w => (m2 <= w)%nat) (nat_add_comm m2 m1)
                                 (leq_add_r m2 m1)) hn)). }
    assert (d3 : Rabs (T * / INR K - E * / INR K) < eps / 2).
    { assert (z : T * / INR K - E * / INR K = (T - E) * / INR K) by cring_paths.
      rewrite z, Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rinv_pos _ pK))).
      refine (Rlt_le_trans _ _ _ (Rmult_lt_compat_r _ _ _ (Rinv_pos _ pK) d1) _).
      assert (z' : / INR (S i) * INR K * / INR K = / INR (S i))
        by (cfield_paths; split; [exact (Rlt_neq _ (INR_S_pos i)) | exact (Rlt_neq _ pK)]).
      rewrite z'. exact (Rlt_le_incl _ _ hi). }
    unfold Rdist in *.
    pose proof (Rabs_triang (T * / INR K - E * / INR K) (E * / INR K - expectation P (f 0%nat)))
      as tr3.
    assert (z : T * / INR K - E * / INR K + (E * / INR K - expectation P (f 0%nat))
                = T * / INR K - expectation P (f 0%nat)) by cring_paths.
    rewrite z in tr3. rewrite <- (Rhalf_sum eps). linarith.
  Qed.

  (** * 4. The exceptional set *)

  (** Truncation fails infinitely often, or some deviation along some
      [index j] recurs. *)
  Definition exceptional `{lem : ExcludedMiddle} `{ua : Univalence} : X -> HProp
    := limsup_event big ⊔ sup (fun j => sup (fun i => limsup_event (deviation P f j (/ INR (S i))))).

  Example exceptional_at `{lem : ExcludedMiddle} `{ua : Univalence} (x : X)
    : exceptional x
      = (limsup_event big
         ⊔ sup (fun j => sup (fun i => limsup_event (deviation P f j (/ INR (S i)))))) x
    := idpath.

  Lemma measurable_exceptional `{lem : ExcludedMiddle} `{ua : Univalence}
      (hm : forall k, IsMeasurableMap (f k)) : is_measurable exceptional.
  Proof.
    refine (measurable_join _ _ (measurable_limsup _ (measurable_big hm)) _).
    exact (measurable_sup _ (fun j => measurable_sup _
             (fun i => measurable_limsup _ (measurable_deviation P f hm j _)))).
  Qed.

  Theorem exceptional_null `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
    (hlaw : forall k, law P (f k) = law P (f 0)) `{!IsIntegrable (pmeasure P) (f 0%nat)}
    : P exceptional = 0.
  Proof.
    refine (null_join P _ _ (measurable_limsup _ (measurable_big hm)) _ (big_null hm hlaw) _).
    - exact (measurable_sup _ (fun j => measurable_sup _
               (fun i => measurable_limsup _ (measurable_deviation P f hm j _)))).
    - refine (null_sup P _ (fun j => measurable_sup _
                (fun i => measurable_limsup _ (measurable_deviation P f hm j _))) _).
      intro j. refine (null_sup P _ (fun i => measurable_limsup _ (measurable_deviation P f hm j _)) _).
      intro i. exact (deviation_null P f hm h0 hind hlaw j _ (Rinv_pos _ (INR_S_pos i))).
  Qed.

  (** * 5. The law *)

  (** Past the last failure of the truncation, the sums and the truncated
      sums differ by a constant. *)
  Lemma sum_total_shift `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) (m0 : nat) (hm0 : forall k, (m0 <= k)%nat -> ~ big k x)
    (N : nat) (hN : (m0 <= N)%nat)
    : sum_range (fun k => f k x) N
      = total f N x + (sum_range (fun k => f k x) m0 - total f m0 x).
  Proof.
    rewrite <- (nat_add_sub_r_cancel hN). unfold total. rewrite !sum_range_add.
    assert (e : sum_range (fun i => cut f (m0 + i) x) (N - m0)
                = sum_range (fun i => f (m0 + i)%nat x) (N - m0)).
    { refine (fold_range_ext _ _ _ _ _ _). intros i _. unfold cut.
      refine (truncate_lt _ _ _).
      destruct (Rle_lt_dec (INR (S (m0 + i))) (f (m0 + i)%nat x)) as [l | l]; [| exact l].
      destruct (hm0 _ (leq_add_r m0 i) l). }
    rewrite e. cring_paths.
  Qed.

  Theorem etemadi_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
    (hlaw : forall k, law P (f k) = law P (f 0)) `{!IsIntegrable (pmeasure P) (f 0%nat)}
    : ae (pmeasure P) (fun x => Un_cv (fun n => sum_range (fun k => f k x) (S n) * / INR (S n))
                                  (expectation P (f 0%nat))).
  Proof.
    refine (ae_pmeasure_intro P _ exceptional (measurable_exceptional hm)
              (exceptional_null hm hind hlaw) _).
    intros x nx.
    assert (nb : ~ limsup_event big x) by (intro b; exact (nx (tr (inl b)))).
    assert (nd : forall j i, ~ limsup_event (deviation P f j (/ INR (S i))) x).
    { intros j i d. apply nx. apply tr. right.
      exact (tr (exist (fun j => sup (fun i => limsup_event (deviation P f j (/ INR (S i)))) x)
                   j (tr (exist (fun i => limsup_event (deviation P f j (/ INR (S i))) x) i d)))). }
    pose proof (geometric_interpolation (fun n => total f n x)
                  (fun n m h => sum_range_le_length _ (fun i => cut_nonneg f h0 i x) n m h)
                  (fun n => total_nonneg f h0 n x) _
                  (expectation_nonneg P _ (h0 0%nat))
                  (fun j => index_cv hm hlaw j x (nd j))) as tc.
    pose proof (eventually_not _ x nb) as w. strip_truncations. destruct w as [m0 hm0].
    set (c := sum_range (fun k => f k x) m0 - total f m0 x).
    refine (Un_cv_unshift _ _ m0 _).
    pose proof (CV_plus _ _ _ _ (Un_cv_shift _ _ m0 tc)
                  (CV_scal c _ _ (Un_cv_shift _ _ m0 Un_cv_inv_INR))) as cv.
    refine (Un_cv_ext _ _ _ _ (transport (Un_cv _) _ cv)).
    - intro n. cbv beta.
      rewrite (sum_total_shift x m0 hm0 (S (n + m0)) (leq_succ_r (leq_add_l m0 n))).
      unfold c. cring_paths.
    - cring_paths.
  Qed.

End EtemadiNonneg.
