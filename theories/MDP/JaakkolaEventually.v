(** The theorem of Jaakkola, Jordan and Singh with step sizes at most 1
    only from some index [N] on, and with uniformly converging sums of
    squares. The process started at [N], over the filtration shifted by
    [N] ([MDP/TsitsiklisShift]), satisfies the hypotheses of
    [MDP/JaakkolaUnbounded]; its convergence is that of the original
    process. When the sums [Σ αₜ(i)²] and [Σ βₜ(i)²] converge uniformly
    almost surely, the terms [αₜ(i)] are at most 1 and the tails of
    [Σ βₜ(i)²] at most 1 from some [N] on, for every coordinate at once.

    Re-proved from FormalML (QLearn/jaakkola_vector,
    [Jaakkola_alpha_beta_unbounded_eventually_almost],
    [Jaakkola_alpha_beta_unbounded_uniformly], lines 4885-5325 read; the
    module names no author; IBM's FormalML project), with
    [uniform_converge_sum_sq] (QLearn/uniform_converge) in the tail bound.
    Changes: the index [N] given rather than merely existing; [β ≤ 1]
    from [β ≤ α], not a separate hypothesis; the tails of [Σ βₜ²] from
    [N] at most [ε] in place of their limits below [ε]; upstream's
    divergent [Σ βₜ] not needed; the uniform limits any functions, not
    the limits of the sums; one index for every coordinate by the sum of
    the coordinates' indices; coordinates [Fin n].

    Contents:
    1. Tails of a uniformly convergent series of squares
    2. Step sizes at most 1 from [N] on
    3. Uniformly converging sums of squares
    4. Examples

    Layer: MDP.
    Dependencies: JaakkolaUnbounded, TsitsiklisShift, TsitsiklisBeta,
    TsitsiklisNorm, DvoretzkyL2; Probability Filtration,
    LebesgueExpectation, ProbabilityMeasure; Measure UniformAE,
    CondExpVector, CondExpPos, CondExpL2, L2Hilbert, LpSpace,
    LpIntegrable, AELimit, AlmostEverywhere, MeasurableReal, Measure,
    ExtendedSeries, ExtendedReal, Borel, MeasurableMap, SigmaAlgebra;
    Analysis Sequences, AbsoluteSeries, ProductDivergent; Numbers
    Linarith; Reals Axioms, Ring, Order, Inequalities, Abs, Dist;
    Hierarchy Operations, Notations, Orders, RangeSum, Projective,
    FinInduction, FinNat, FinSeq, FinSets; Combinatorics FiniteTypes;
    HoTT Basics, Types, Truncations, ExcludedMiddle, Colimits.Quotient,
    Spaces.Nat.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat FinInduction FinSeq
  Operations Notations Orders RangeSum Projective.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences AbsoluteSeries ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries Measure
  MeasurableReal AlmostEverywhere AELimit LpIntegrable LpSpace L2Hilbert CondExpL2 CondExpPos CondExpVector
  UniformAE.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 TsitsiklisNorm TsitsiklisBeta TsitsiklisShift JaakkolaUnbounded.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Tails of a uniformly convergent series of squares *)

Section UniformTails.
  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}.

  (** From some [N₀] on, every tail of the series is at most 1. *)
  Lemma uniform_ae_tail_le (a : nat -> X -> R) (L : X -> R)
    (h : uniform_ae_cv mu (fun m x => sum_range (fun k => a k x * a k x) m) L)
    : {N0 : nat & forall N, (N0 <= N)%nat
                  -> ae mu (fun x => forall M, sum_range (fun k => a (k + N)%nat x * a (k + N)%nat x) M ≤ 1)}.
  Proof.
    destruct (h (/ 2) (Rinv_pos _ Rlt_0_2)) as [N0 hN]. exists N0. intros N hN0.
    refine (ae_countable mu _ (fun M => _)).
    refine (ae_mono mu _ _ (fun x v => _)
              (ae_and mu _ _ (hN N hN0) (hN (M + N)%nat (leq_trans hN0 (leq_add_l N M))))).
    destruct v as [v1 v2]. cbn beta in v1, v2. unfold Rdist in v1, v2.
    pose proof (sum_range_add_tail (fun k => a k x * a k x) M N) as e. cbn beta in e.
    pose proof (Rle_abs (sum_range (fun k => a k x * a k x) (M + N) - L x)).
    pose proof (Rle_abs (- (sum_range (fun k => a k x * a k x) N - L x))) as k. rewrite Rabs_Ropp in k.
    set (s1 := sum_range (fun k => a k x * a k x) N) in *.
    set (s2 := sum_range (fun k => a k x * a k x) (M + N)) in *.
    assert (et : sum_range (fun k => a (k + N)%nat x * a (k + N)%nat x) M = s2 - s1) by (rewrite e; ring_paths).
    rewrite et. linarith.
  Qed.
End UniformTails.

(** The sum of a [nat] for each coordinate, at least each of them. *)
Fixpoint fin_nat_sum (m : nat) : (Fin m -> nat) -> nat
  := match m with
     | 0%nat => fun _ => 0%nat
     | S m => fun f => (fin_nat_sum m (fun i => f (inl i)) + f (inr tt))%nat
     end.

Lemma fin_nat_sum_ge (m : nat) (f : Fin m -> nat) (i : Fin m) : (f i <= fin_nat_sum m f)%nat.
Proof.
  induction m as [| m IH]; [exact (Empty_rec i) |].
  destruct i as [i | []].
  - exact (leq_trans (IH (fun j => f (inl j)) i) (leq_add_r _ _)).
  - exact (leq_add_l _ _).
Qed.

(** * 2. Step sizes at most 1 from [N] on *)

Section Eventually.
  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context {n : nat} (x alpha beta w Fd : nat -> Fin n -> X -> R) (g A : R)
    (hg0 : 0 < g) (hg1 : g < 1) (hA : 0 ≤ A)
    `{hw : forall t i, IsLp (pmeasure P) 2 (w t i)}
    (mx0 : forall i, @IsMeasurableMap X R (F 0%nat) _ (x 0%nat i))
    (ma : forall i, IsAdapted F (fun t => alpha t i))
    (mb : forall i, IsAdapted F (fun t => beta t i))
    (mF : forall t i, @IsMeasurableMap X R (F (S t)) _ (Fd t i))
    (mw : forall t i, @IsMeasurableMap X R (F (S t)) _ (w t i))
    (ha0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ alpha t i z))
    (hb0 : ae (pmeasure P) (fun z => forall t i, 0 ≤ beta t i z))
    (hba : ae (pmeasure P) (fun z => forall t i, beta t i z ≤ alpha t i z))
    (ha : ae (pmeasure P) (fun z => forall i, cv_infty (sum_range (fun t => alpha t i z))))
    (hce : forall t i, cond_exp (pmeasure P) (F t) (filtration_sigma t) (filtration_sub t)
                         (l2_class (pmeasure P) (w t i)) = zero_l2 (pmeasure P))
    (hv : forall t i, {h : X -> ennreal
                       & prod (is_cond_exp_pos (pmeasure P) (F t) (fun z => of_real (w t i z * w t i z)) h)
                           (ae (pmeasure P) (fun z => h z ≤ of_real
                              (A * ((1 + vmax_abs n (fun j => x t j z)) * (1 + vmax_abs n (fun j => x t j z))))))})
    (hF : ae (pmeasure P) (fun z => forall t i, Rabs (Fd t i z) ≤ g * vmax_abs n (fun j => x t j z)))
    (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z)).

  (** [αₜ ≤ 1] from [N] on, and the tails of [Σ βₜ²] from [N] on at most [ε]. *)
  Theorem jaakkola_eventually (N : nat) (eps : R)
    (ha1 : ae (pmeasure P) (fun z => forall t i, (N <= t)%nat -> alpha t i z ≤ 1))
    (hT : forall i, ae (pmeasure P) (fun z => forall M, sum_range (fun k => beta (k + N)%nat i z
                                                                       * beta (k + N)%nat i z) M ≤ eps))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof.
    pose proof (x_adapted_beta F x alpha beta w Fd mx0 ma mb mF mw hrec) as mx.
    assert (ha01 : ae (pmeasure P) (fun z => forall t i, (0 ≤ alpha (t + N)%nat i z)
                                                        * (alpha (t + N)%nat i z ≤ 1))).
    { refine (ae_mono _ _ _ _ (ae_and _ _ _ ha0 ha1)). intros z [h0 h1] t i.
      exact (h0 (t + N)%nat i, h1 (t + N)%nat i (leq_add_l N t)). }
    pose proof (jaakkola_unbounded P (fun t => F (t + N)%nat) (fun t => x (t + N)%nat) (fun t => alpha (t + N)%nat)
                  (fun t => beta (t + N)%nat) (fun t => w (t + N)%nat) (fun t => Fd (t + N)%nat) g A hg0 hg1 hA
                  (hw := fun t => hw (t + N)%nat) (fun i => mx i N) (fun i t => ma i (t + N)%nat)
                  (fun i t => mb i (t + N)%nat) (fun t => mF (t + N)%nat) (fun t => mw (t + N)%nat) ha01
                  (ae_mono _ _ _ (fun z h t i => h (t + N)%nat i) hb0)
                  (ae_mono _ _ _ (fun z h t i => h (t + N)%nat i) hba)
                  (ae_mono _ _ _ (fun z h i => cv_infty_shift_r _ N (h i)) ha)
                  (fun t => hce (t + N)%nat) (fun t => hv (t + N)%nat)
                  (ae_mono _ _ _ (fun z h t i => h (t + N)%nat i) hF) (fun t => hrec (t + N)%nat) eps hT) as h.
    refine (ae_mono _ _ _ _ h). intros z hz i. exact (Un_cv_unshift (fun t => x t i z) 0 N (hz i)).
  Qed.

  (** * 3. Uniformly converging sums of squares *)

  Theorem jaakkola_uniformly (La Lb : Fin n -> X -> R)
    (hLa : forall i, uniform_ae_cv (pmeasure P) (fun m z => sum_range (fun k => alpha k i z * alpha k i z) m) (La i))
    (hLb : forall i, uniform_ae_cv (pmeasure P) (fun m z => sum_range (fun k => beta k i z * beta k i z) m) (Lb i))
    : ae (pmeasure P) (fun z => forall i, Un_cv (fun t => x t i z) 0).
  Proof.
    pose (sa i := uniform_ae_sum_square_le_one (pmeasure P) (fun t z => alpha t i z)
                    (fun t => ae_mono _ _ _ (fun z h => h t i) ha0) (La i) (hLa i)).
    pose (sb i := uniform_ae_tail_le (pmeasure P) (fun t z => beta t i z) (Lb i) (hLb i)).
    set (N := (fin_nat_sum n (fun i => (sa i).1) + fin_nat_sum n (fun i => (sb i).1))%nat).
    refine (jaakkola_eventually N 1 _ (fun i => (sb i).2 N (leq_trans (fin_nat_sum_ge n _ i) (leq_add_l _ _)))).
    refine (ae_countable (pmeasure P) (fun t z => forall i, (N <= t)%nat -> alpha t i z ≤ 1) (fun t => _)).
    refine (ae_forall_fin (pmeasure P) n _ (fun i => _)).
    destruct (dec (N <= t)%nat) as [ht | ht].
    - refine (ae_mono _ _ _ (fun z v _ => v) ((sa i).2 t _)).
      exact (leq_trans (leq_trans (fin_nat_sum_ge n (fun i => (sa i).1) i) (leq_add_r _ _)) ht).
    - exact (ae_of_all _ _ (fun z ht' => Empty_rec (ht ht'))).
  Qed.
End Eventually.

(** * 4. Examples *)

Example fin_nat_sum_two (f : Fin 2 -> nat) : fin_nat_sum 2 f = (0 + f (inl (inr tt)) + f (inr tt))%nat := idpath.
