(** Bounds for Etemadi's strong law of large numbers. For non-negative,
    pairwise independent [f₀, f₁, ...] with the law of [f₀], the
    truncations [cut k = truncate (k + 1) ∘ fₖ] (Truncation) are bounded,
    pairwise independent, and have the truncated moments of [f₀]. Along
    the indices [kₙ = index j n] (GeometricIndices), Chebyshev's
    inequality and the variance of a sum bound the probability that
    [|Tₖₙ - E Tₖₙ| ≥ ε kₙ], where [Tₖ] sums the first [k] truncations, by
    [Σ_{m < kₙ} E cutₘ² / (ε² kₙ²)]. Summed over [n] and exchanged, the
    tail [Σ_{n : m < kₙ} 1/kₙ²] is at most [C / (m + 1)²], so the total is
    at most [2 C E f₀ / ε²]; by the first Borel-Cantelli lemma these
    deviations happen finitely often almost surely.

    Original; Durrett, *Probability: Theory and Examples*, section 2.4
    (proof of Theorem 2.4.1), and Etemadi, "An elementary proof of the
    strong law of large numbers" (1981), for the argument.

    Contents:
    1. The truncated variables
    2. The deviations along [index j]

    Layer: Probability.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders
 HPropLattice Subsets RangeSum OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Archimedean Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series MonotoneConvergence SquareSums
  GeometricIndices.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  FiniteMeasure MeasureMonotone MeasurableReal Integrable IntegralLinear IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable Independence
  IndependentSimple LebesgueExpectation MarkovIntegral VarianceSum BorelCantelli NullEvents
  Truncation StrongLawBounds.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
Section EtemadiBounds.

  Context {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R).

  Lemma variance_le_square `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (g : X -> R) `{!IsMeasurableMap g}
    `{!IsIntegrable (pmeasure P) (fun x => g x * g x)}
    : variance P g ≤ expectation P (fun x => g x * g x).
  Proof.
    rewrite (variance_formula P g). pose proof (Rle_0_sqr (expectation P g)). linarith.
  Qed.

  Context (f : nat -> X -> R).

  (** * 1. The truncated variables *)

  Definition cut `{lem : ExcludedMiddle} (k : nat) (x : X) : R := truncate (INR (S k)) (f k x).

  Example cut_at `{lem : ExcludedMiddle}
    (k : nat) (x : X) : cut k x = truncate (INR (S k)) (f k x) := idpath.

  #[local] Instance measurable_cut `{lem : ExcludedMiddle} `{ua : Univalence}
    (hm : forall k, IsMeasurableMap (f k)) (k : nat) : IsMeasurableMap (cut k)
    := @measurable_compose _ _ _ _ _ _ (f k) (truncate (INR (S k))) (hm k) (measurable_truncate _).

  Lemma cut_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    (h0 : forall k x, 0 ≤ f k x) (k : nat) (x : X) : 0 ≤ cut k x.
  Proof. exact (truncate_nonneg _ _ (h0 k x)). Qed.

  Lemma cut_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (h0 : forall k x, 0 ≤ f k x) (k : nat) (x : X) : cut k x ≤ INR (S k).
  Proof. exact (truncate_le_bound _ _ (Rlt_le_incl _ _ (INR_S_pos k)) (h0 k x)). Qed.

  #[local] Instance integrable_cut `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (hm : forall k, IsMeasurableMap (f k)) (h0 : forall k x, 0 ≤ f k x) (k : nat)
    : IsIntegrable (pmeasure P) (cut k).
  Proof.
    refine (integrable_bounded P (cut k) (INR (S k)) _). intro x.
    rewrite (Rabs_pos_eq _ (cut_nonneg h0 k x)). exact (cut_le h0 k x).
  Qed.

  #[local] Instance integrable_cut_sq `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (hm : forall k, IsMeasurableMap (f k)) (h0 : forall k x, 0 ≤ f k x) (k : nat)
    : IsIntegrable (pmeasure P) (fun x => cut k x * cut k x).
  Proof.
    exact (integrable_bounded_product P (cut k) (cut k) (INR (S k)) (INR (S k)) (cut_nonneg h0 k)
             (cut_nonneg h0 k) (cut_le h0 k) (cut_le h0 k)).
  Qed.

  Lemma independent_cut `{lem : ExcludedMiddle} `{ua : Univalence}
    (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
    (i j : nat) (ij : i <> j)
    : IndependentRV P (cut i) (cut j).
  Proof.
    exact (independent_compose P (f i) (f j) (hind i j ij) (truncate _) (truncate _)
             (IsMeasurableMap0 := measurable_truncate _)
             (IsMeasurableMap1 := measurable_truncate _)).
  Qed.

  (** By the common law, the truncated moments are those of [f₀]. *)
  Lemma cut_law `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
    (hlaw : forall k, law P (f k) = law P (f 0)) (g : R -> R)
    `{!IsMeasurableMap g} (k : nat)
    : expectation P (fun x => g (f k x)) = expectation P (fun x => g (f 0%nat x)).
  Proof.
    refine ((@expectation_law _ _ _ _ _ P _ (f k) (hm k) g _)^ @ _
            @ @expectation_law _ _ _ _ _ P _ (f 0%nat) (hm 0%nat) g _).
    exact (ap (fun Q => expectation Q g) (hlaw k)).
  Qed.

  (** * 2. The deviations along [index j] *)

  Definition total `{lem : ExcludedMiddle} (n : nat) (x : X) : R := sum_range (fun k => cut k x) n.

  Example total_one `{lem : ExcludedMiddle} (x : X) : total 1 x = 0 + cut 0 x := idpath.

  #[local] Instance measurable_total `{lem : ExcludedMiddle} `{ua : Univalence}
    (hm : forall k, IsMeasurableMap (f k)) (n : nat) : IsMeasurableMap (total n)
    := measurable_sum_range cut (measurable_cut hm) n.

  Lemma total_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    (h0 : forall k x, 0 ≤ f k x) (n : nat) (x : X) : 0 ≤ total n x.
  Proof. exact (sum_range_nonneg _ n (fun k _ => cut_nonneg h0 k x)). Qed.

  Lemma total_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (h0 : forall k x, 0 ≤ f k x) (n : nat) (x : X) : total n x ≤ sum_range (fun k => INR (S k)) n.
  Proof. exact (sum_range_le _ _ n (fun k _ => cut_le h0 k x)). Qed.

  #[local] Instance integrable_total_sq `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (hm : forall k, IsMeasurableMap (f k)) (h0 : forall k x, 0 ≤ f k x) (n : nat)
    : IsIntegrable (pmeasure P) (fun x => total n x * total n x)
    := integrable_bounded_product P (total n) (total n) _ _ (total_nonneg h0 n) (total_nonneg h0 n)
         (total_le h0 n) (total_le h0 n).

  Definition deviation `{lem : ExcludedMiddle} `{ua : Univalence}
    (j : nat) (e : R) (n : nat) : X -> HProp
    := ge_event (fun x => Rabs (total (index j n) x - expectation P (total (index j n))))
         (e * INR (index j n)).

  Example deviation_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (j : nat) (e : R) (n : nat) (x : X)
    : deviation j e n x
      = Build_HProp (e * INR (index j n)
                     ≤ Rabs (total (index j n) x - expectation P (total (index j n))))
    := idpath.

  Lemma measurable_deviation `{lem : ExcludedMiddle} `{ua : Univalence}
    (hm : forall k, IsMeasurableMap (f k))
    (j : nat) (e : R) (n : nat) : is_measurable (deviation j e n).
  Proof.
    pose proof (@measurable_real_plus X _ _ _ _ (total (index j n))
                  (fun _ => - expectation P (total (index j n))) _ (measurable_real_const _)) as m.
    exact (@measurable_ge_event _ _ _ _ _ _ (@measurable_real_abs _ _ _ _ _ _ m) _).
  Qed.

  (** Chebyshev's inequality with the variance of a sum. *)
  Lemma deviation_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (hm : forall k, IsMeasurableMap (f k)) (h0 : forall k x, 0 ≤ f k x)
    (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
    (j : nat) (e : R) (pe : 0 < e) (n : nat)
    : P (deviation j e n)
      ≤ / (e * e) * (sum_range (fun m => expectation P (fun x => cut m x * cut m x)) (index j n)
                     * / (INR (index j n) * INR (index j n))).
  Proof.
    pose proof (integrable_total_sq hm h0). pose proof (integrable_cut_sq hm h0).
    pose proof (index_pos j n) as pK. set (K := index j n) in *.
    assert (pt : 0 < e * INR K) by exact (Rmult_lt_0_compat _ _ pe pK).
    pose proof (chebyshev P (total K) (e * INR K) pt) as c.
    pose proof (variance_sum P cut (measurable_cut hm) (integrable_cut_sq hm h0)
                  (independent_cut hind) K) as vs.
    change (variance P (total K) = sum_range (fun k => variance P (cut k)) K) in vs.
    rewrite vs in c.
    pose proof (sum_range_le _ _ K (fun m _ => variance_le_square (cut m))) as v.
    pose proof (le_div_of_mult _ _ _ (Rmult_lt_0_compat _ _ pt pt) (Rle_trans _ _ _ c v)) as w.
    change (P (deviation j e n)
            ≤ sum_range (fun m => expectation P (fun x => cut m x * cut m x)) K
              * / (e * INR K * (e * INR K))) in w.
    refine (transport (fun z => _ ≤ z) _ w). clear c vs v w.
    generalize dependent (sum_range (fun m => expectation P (fun x => cut m x * cut m x)) K).
    intros s. clearbody K. generalize dependent (INR K). intros a pa pt.
    cfield_paths. split; [exact (Rlt_neq _ pe) | exact (Rlt_neq _ pa)].
  Qed.

  Lemma deviation_sum_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (hm : forall k, IsMeasurableMap (f k)) (h0 : forall k x, 0 ≤ f k x)
    (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
    (hlaw : forall k, law P (f k) = law P (f 0)) `{!IsIntegrable (pmeasure P) (f 0%nat)}
    (j : nat) (e : R) (pe : 0 < e) (N : nat)
    : sum_range (fun n => P (deviation j e n)) N
      ≤ / (e * e) * (tail_constant j * (2 * expectation P (f 0%nat))).
  Proof.
    set (g := fun m => expectation P (fun x => cut m x * cut m x)).
    set (M := index j N).
    set (d := fun n => / (INR (index j n) * INR (index j n))).
    set (c := / (e * e)).
    (* Chebyshev, each sum over [m < index j n] read as a sum over [m < M] *)
    assert (s1 : sum_range (fun n => P (deviation j e n)) N
                 ≤ sum_range (fun n => c * (sum_range (fun m => above j m n * g m) M * d n)) N).
    { refine (sum_range_le _ _ N _). intros n hn.
      refine (Rle_trans _ _ _ (deviation_bound hm h0 hind j e pe n) _).
      rewrite (sum_range_indicator g (index j n) M
                 (index_mono j n N (leq_trans (leq_succ_r (leq_refl n)) hn))).
      exact (Rle_refl _). }
    (* exchange the two sums *)
    assert (s2 : sum_range (fun n => c * (sum_range (fun m => above j m n * g m) M * d n)) N
                 = c * sum_range (fun m => g m * sum_range (fun n => above j m n * d n) N) M).
    { refine ((sum_range_mult_l c _ N)^ @ ap (mult c) _).
      refine (fold_range_ext _ _ _ (fun n => sum_range (fun m => above j m n * g m * d n) M) N
                (fun n _ => sum_range_mult_r _ _ M) @ _).
      refine (fold_range_swap _ N M @ _).
      refine (fold_range_ext _ _ _ _ M _). intros m _. cbv beta.
      refine (_ @ (sum_range_mult_l (g m) _ N)^).
      refine (fold_range_ext _ _ _ _ N _). intros n _. cring_paths. }
    rewrite s2 in s1. refine (Rle_trans _ _ _ s1 _).
    refine (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ pe pe))) _).
    (* the tail over the indices, then the truncated second moments of [f₀] *)
    assert (g0 : forall m, 0 ≤ g m)
      by (intro m; exact (expectation_nonneg P _ (fun x => Rle_0_sqr _))).
    refine (Rle_trans _ _ _
              (sum_range_le _ (fun m => g m * (tail_constant j * / (INR (S m) * INR (S m)))) M
                 (fun m _ => Rmult_le_compat_l _ _ _ (g0 m) (tail_sum_bound j m N))) _).
    assert (mt : forall t, IsMeasurableMap (fun y => truncate t y * truncate t y))
      by (intro t; exact (@measurable_real_mult R _ _ _ _ (truncate t) (truncate t)
                            (measurable_truncate t) (measurable_truncate t))).
    assert (eg : forall m, g m = expectation P (fun x => truncate (INR (S m)) (f 0%nat x)
                                                       * truncate (INR (S m)) (f 0%nat x))).
    { intro m.
      exact (@cut_law _ _ _ hm hlaw (fun y => truncate (INR (S m)) y * truncate (INR (S m)) y)
                          (mt (INR (S m))) m). }
    pose proof (truncated_square_sum P (f 0%nat) (h0 0%nat) M) as ts.
    refine (Rle_trans _ _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (tail_constant_pos j)) ts)).
    rewrite (sum_range_mult_l (tail_constant j)).
    refine (sum_range_le _ _ M _). intros m _. rewrite (eg m).
    refine (transport (fun z => z ≤ _) _ (Rle_refl _)). cring_paths.
  Qed.

  Theorem deviation_null `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
    (hm : forall k, IsMeasurableMap (f k)) (h0 : forall k x, 0 ≤ f k x)
    (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
    (hlaw : forall k, law P (f k) = law P (f 0)) `{!IsIntegrable (pmeasure P) (f 0%nat)}
    (j : nat) (e : R) (pe : 0 < e)
    : P (limsup_event (deviation j e)) = 0.
  Proof.
    exact (limsup_null_bounded P _ (measurable_deviation hm j e) _
             (deviation_sum_bound hm h0 hind hlaw j e pe)).
  Qed.

End EtemadiBounds.
