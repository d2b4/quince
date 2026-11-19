(** Hoeffding's inequality. For an independent sequence [f] the sum
    [Σ_{k < n} f k] of sub-Gaussian terms with proxies [σ_k²] is
    sub-Gaussian with proxy [Σ_{k < n} σ_k²]: [e^{λ Σ f k}] is the product
    of the [e^{λ f k}], whose expectation is the product of theirs by
    [IndependentBlock]. When each [f k] takes values in [[a_k, b_k]],
    the centred terms [f k - E f k] are independent and, by Hoeffding's
    lemma, sub-Gaussian with proxy [(b_k - a_k)² / 4], so
    [P (Σ_{k < n} (f k - E f k) ≥ t) ≤ e^{-2 t² / Σ_{k < n} (b_k - a_k)²}],
    and twice that bounds [P (|Σ_{k < n} (f k - E f k)| ≥ t)]. By the
    union bound, for [m + 1] such sequences the probability that some
    centred sum reaches [t] in absolute value is at most [m + 1] times
    that.

    Original, following Boucheron, Lugosi and Massart, *Concentration
    Inequalities* (2013), Theorem 2.8, and Vershynin, *High-Dimensional
    Probability* (2018), Theorem 2.2.6, for the statements. Against
    Vershynin's Theorem 2.2.6 (p. 17): an independent sequence in place
    of [N] independent variables, [a_k < b_k] strictly where Vershynin
    allows [m_i = M_i], and [t ≥ 0] in place of [t > 0]; the two-sided
    bound and the union bound are added.

    Contents:
    1. Sums of independent sub-Gaussian variables
    2. Hoeffding's inequality
    3. Many sums: the union bound

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets
 RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp InfiniteProduct.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  MarkovIntegral UnionBound SubGaussian IndependentBlock.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
(** The centred sum [Σ_{k < n} (f k - E f k)]. *)
Definition centred_sum `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : nat -> X -> R) (n : nat) (x : X) : R
  := sum_range (fun k => f k x - expectation P (f k)) n.

Example centred_sum_zero `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : nat -> X -> R) (x : X)
  : centred_sum P f 0 x = 0 := idpath.

Section Hoeffding.

  Context {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R).

  (** * 1. Sums of independent sub-Gaussian variables *)

  Theorem subgaussian_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
    (hi : IndependentRVSeq P f) (s2 : nat -> R) (hs : forall k, SubGaussian P (f k) (s2 k))
    (n : nat)
    : SubGaussian P (fun x => sum_range (fun k => f k x) n) (sum_range s2 n).
  Proof.
    intros lam.
    pose (h := fun (_ : nat) (y : R) => exp (lam * y)).
    assert (hh : forall k, IsMeasurableMap (h k))
      by (intros k; exact (measurable_exp_scal lam (fun y : R => y))).
    pose proof (expectation_block_prod P f hm hi h hh (fun k => fst (hs k lam)) n) as [i e].
    assert (q : block_prod f h n = (fun x => exp (lam * sum_range (fun k => f k x) n))).
    { apply path_forall. intros x. unfold block_prod, h.
      rewrite sum_range_mult_l, exp_sum_range. reflexivity. }
    rewrite q in i, e. refine (i, _). rewrite e.
    refine (Rle_trans _ _ _ (prod_range_le _ _
              (fun k => expectation_nonneg P _ (fun x => Rlt_le_incl _ _ (exp_pos _)))
              (fun k => snd (hs k lam)) n) _).
    rewrite <- exp_sum_range.
    assert (z : lam * lam * sum_range s2 n / 2 = sum_range (fun k => lam * lam * s2 k / 2) n).
    { transitivity (lam * lam / 2 * sum_range s2 n); [cring_paths |]. rewrite sum_range_mult_l.
      apply ap011; [| reflexivity]. apply path_forall. intros k. cring_paths. }
    rewrite z. exact (Rle_refl _).
  Qed.

  (** * 2. Hoeffding's inequality *)

  Section Bounded.

    Context (f : nat -> X -> R) (a b : nat -> R) (hab : forall k, a k < b k)
      (hf : forall k x, (a k ≤ f k x) * (f k x ≤ b k)).

    Definition hoeffding_width (n : nat) : R
      := sum_range (fun k => (b k - a k) * (b k - a k)) n.

    Lemma measurable_centred_sum `{lem : ExcludedMiddle} `{ua : Univalence}
        (hm : forall k, IsMeasurableMap (f k)) (n : nat) : IsMeasurableMap (centred_sum P f n).
    Proof.
      exact (measurable_sum_range (fun k x => f k x - expectation P (f k)) (fun k => _) n).
    Qed.

    Theorem subgaussian_centred_sum `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
        (hi : IndependentRVSeq P f) (n : nat)
      : SubGaussian P (centred_sum P f n) (hoeffding_width n / 4).
    Proof.
      pose (mu := fun k => expectation P (f k)).
      assert (hc : forall k, IsMeasurableMap (fun y : R => y - mu k)) by (intros k; exact _).
      pose proof (independent_seq_compose P f hi (fun k y => y - mu k) hc) as hi'.
      assert (hs : forall k, SubGaussian P (fun x => f k x - mu k) ((b k - a k) * (b k - a k) / 4)).
      { intros k. pose proof (integrable_between P (f k) (a k) (b k) (hf k)) as ik.
        assert (e : (b k - mu k - (a k - mu k)) = b k - a k) by cring_paths.
        rewrite <- e. refine (hoeffding_lemma P _ (a k - mu k) (b k - mu k) _ _ _).
        - pose proof (hab k). linarith.
        - intros x. destruct (hf k x) as [l u]. split; linarith.
        - rewrite (expectation_plus P (f k) (fun _ => - mu k)), (expectation_const P). unfold mu.
          cring_paths. }
      pose proof (subgaussian_sum _ (fun k => _) hi' _ hs n) as q.
      assert (z : sum_range (fun k => (b k - a k) * (b k - a k) / 4) n = hoeffding_width n / 4).
      { unfold hoeffding_width. transitivity (/ 4 * sum_range (fun k => (b k - a k) * (b k - a k)) n);
          [| cring_paths].
        rewrite sum_range_mult_l. apply ap011; [| reflexivity]. apply path_forall. intros k.
        cring_paths. }
      rewrite z in q. exact q.
    Qed.

    Theorem hoeffding `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
        (hi : IndependentRVSeq P f) (n : nat) (hw : 0 < hoeffding_width n) (t : R) (ht : 0 ≤ t)
      : P (ge_event (centred_sum P f n) t) ≤ exp (- (2 * (t * t)) / hoeffding_width n).
    Proof.
      pose proof (measurable_centred_sum hm n). assert (p4 : (0 : R) < 4) by linarith.
      assert (h4 : 0 < hoeffding_width n / 4) by exact (Rmult_lt_0_compat _ _ hw (Rinv_pos _ p4)).
      pose proof (subgaussian_tail P _ _ h4 (subgaussian_centred_sum hm hi n) t ht) as q.
      assert (z : - (t * t) / (2 * (hoeffding_width n / 4)) = - (2 * (t * t)) / hoeffding_width n).
      { cfield_paths. repeat split; first [exact (Rlt_neq _ hw) | apply Rlt_neq;
          repeat apply Rmult_lt_0_compat; first [exact Rlt_0_2 | exact p4]]. }
      rewrite z in q. exact q.
    Qed.

    Theorem hoeffding_abs `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
        (hi : IndependentRVSeq P f) (n : nat) (hw : 0 < hoeffding_width n) (t : R) (ht : 0 ≤ t)
      : P (abs_ge_event (centred_sum P f n) t)
        ≤ 2 * exp (- (2 * (t * t)) / hoeffding_width n).
    Proof.
      pose proof (measurable_centred_sum hm n). assert (p4 : (0 : R) < 4) by linarith.
      assert (h4 : 0 < hoeffding_width n / 4) by exact (Rmult_lt_0_compat _ _ hw (Rinv_pos _ p4)).
      pose proof (subgaussian_tail_abs P _ _ h4 (subgaussian_centred_sum hm hi n) t ht) as q.
      assert (z : - (t * t) / (2 * (hoeffding_width n / 4)) = - (2 * (t * t)) / hoeffding_width n).
      { cfield_paths. repeat split; first [exact (Rlt_neq _ hw) | apply Rlt_neq;
          repeat apply Rmult_lt_0_compat; first [exact Rlt_0_2 | exact p4]]. }
      rewrite z in q. exact q.
    Qed.

  End Bounded.

  (** * 3. Many sums: the union bound *)

  Theorem hoeffding_union `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (F : nat -> nat -> X -> R) (hm : forall i k, IsMeasurableMap (F i k))
    (hi : forall i, IndependentRVSeq P (F i)) (a b : nat -> R) (hab : forall k, a k < b k)
    (hf : forall i k x, (a k ≤ F i k x) * (F i k x ≤ b k))
    (n : nat) (hw : 0 < hoeffding_width a b n) (t : R) (ht : 0 ≤ t) (m : nat)
    : P (union_upto (fun i => abs_ge_event (centred_sum P (F i) n) t) m)
      ≤ INR (S m) * (2 * exp (- (2 * (t * t)) / hoeffding_width a b n)).
  Proof.
    pose (U := fun i => abs_ge_event (centred_sum P (F i) n) t).
    assert (mU : forall i, is_measurable (U i)).
    { intros i. pose proof (measurable_centred_sum (F i) (hm i) n).
      exact (measurable_ge_event (fun x => Rabs (centred_sum P (F i) n x)) t). }
    refine (Rle_trans _ _ _ (prob_union_upto_le P U mU m) _).
    rewrite Rmult_comm, <- sum_cte. apply sum_Rle. intros i _.
    exact (hoeffding_abs (F i) a b hab (hf i) (hm i) (hi i) n hw t ht).
  Qed.

End Hoeffding.
