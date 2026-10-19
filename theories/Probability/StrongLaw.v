(** The strong law of large numbers. For square-integrable, pairwise
    independent [f₀, f₁, ...] with variances at most [B], the event
    [tail_event ε K] that [|S_{(K+1)²}|] or [gap (K + 1)] reaches
    [(K + 1)² ε] has probability at most [10 B / (ε² (K + 1)²)]
    (StrongLawBounds), a convergent series (InverseSquares), so by the
    first Borel-Cantelli lemma it happens infinitely often only on a null
    set. The union of these null sets over [ε = 1/(j + 1)] is null. Off
    it, for each [ε] both bounds hold from some square on, so
    [|S_{n+1} / (n + 1)| < 2 ε] from there on (StrongLawBounds) and
    [S_{n+1} / (n + 1) → 0] (Rajchman). StrongLawIID derives the
    form for identically distributed random variables.

    Original; Chung, *A Course in Probability Theory*, Theorem 5.1.2
    (Rajchman), and Durrett, *Probability: Theory and Examples*,
    section 2.3 (Theorem 2.3.5), for the statements.

    Contents:
    1. The tail events and the exceptional set
    2. The strong law

    Layer: Probability.
    Dependencies: StrongLawBounds, UnionBound, BorelCantelli, VarianceSum,
    MarkovIntegral, LebesgueExpectation, Independence,
    ProbabilityMeasure; Measure IntegralLinear, Integrable,
    MeasurableReal, MeasureMonotone, FiniteMeasure, Measure, ExtendedReal,
    Borel, MeasurableMap, SigmaAlgebra; Analysis SquareSums,
    InverseSquares, AbsoluteSeries, LimitAlgebra, Series, Sequences; Numbers Linarith;
    Reals Axioms, Ring, Order, Inequalities, Abs, AbsTriangle,
    Archimedean, Sum; Hierarchy Operations, Notations, Orders, Monoid,
    Ring, OrderedRing, HPropLattice, Subsets, RangeSum; HoTT Basics,
    Types, Truncations.Core, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring OrderedRing
  HPropLattice Subsets RangeSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle Archimedean Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series LimitAlgebra AbsoluteSeries InverseSquares
  SquareSums.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  FiniteMeasure MeasureMonotone MeasurableReal Integrable IntegralLinear.
From Quince.Probability Require Import ProbabilityMeasure Independence
  LebesgueExpectation MarkovIntegral VarianceSum BorelCantelli UnionBound StrongLawBounds.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section StrongLaw.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
    (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
    (hind : forall i j, i <> j -> IndependentRV P (f i) (f j)).

  (** * 1. The tail events and the exceptional set *)

  Lemma prob_join_le (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    : P (U ⊔ V) ≤ P U + P V.
  Proof.
    pose proof (measure_join_meet P U V mU mV) as e.
    assert (z : 0 ≤ P (U ⊓ V)) by (apply measure_nonneg; exact (measurable_meet U V mU mV)).
    rewrite <- e. exact (Rle_plus_nonneg _ _ z).
  Qed.

  Definition tail_event (e : R) (k : nat) : X -> HProp
    := ge_event (fun x => Rabs (partial P f (S k * S k) x)) (INR (S k) * INR (S k) * e)
       ⊔ ge_event (gap P f (S k)) (INR (S k) * INR (S k) * e).

  Example tail_event_at (e : R) (k : nat) (x : X)
    : tail_event e k x
      = (ge_event (fun x => Rabs (partial P f (S k * S k) x)) (INR (S k) * INR (S k) * e)
         ⊔ ge_event (gap P f (S k)) (INR (S k) * INR (S k) * e)) x
    := idpath.

  Lemma measurable_partial_abs (n : nat) : IsMeasurableMap (fun x => Rabs (partial P f n x)).
  Proof.
    pose proof (fun j => measurable_centered P f hm j) as hc.
    exact (@measurable_real_abs _ _ _ _ _ _ (measurable_sum_range (centered P f) hc n)).
  Qed.

  Lemma measurable_gap (K : nat) : IsMeasurableMap (gap P f K).
  Proof.
    pose proof (fun j => measurable_centered P f hm j) as hc.
    exact (measurable_sum_range (fun i x => Rabs (centered P f (K * K + i) x))
             (fun i => @measurable_real_abs _ _ _ _ _ _ (hc _)) (S (K + K))).
  Qed.

  Lemma measurable_tail_event (e : R) (k : nat) : is_measurable (tail_event e k).
  Proof.
    exact (measurable_join _ _
             (@measurable_ge_event _ _ _ _ _ _ (measurable_partial_abs (S k * S k)) _)
             (@measurable_ge_event _ _ _ _ _ _ (measurable_gap (S k)) _)).
  Qed.

  Lemma tail_event_bound (B : R) (hB : forall k, variance P (f k) ≤ B) (e : R) (pe : 0 < e)
    (k : nat)
    : P (tail_event e k) ≤ (1 + 3 * 3) * B / (e * e) * / (INR (S k) * INR (S k)).
  Proof.
    refine (Rle_trans _ _ _
              (prob_join_le _ _
                 (@measurable_ge_event _ _ _ _ _ _ (measurable_partial_abs (S k * S k)) _)
                 (@measurable_ge_event _ _ _ _ _ _ (measurable_gap (S k)) _)) _).
    pose proof (square_tail_bound P f hm hs hind B hB k e pe) as a.
    pose proof (gap_tail_bound P f hm hs B hB k e pe) as b.
    assert (z : (1 + 3 * 3) * B / (e * e) * / (INR (S k) * INR (S k))
                = B / (e * e) * / (INR (S k) * INR (S k))
                  + 3 * 3 * B / (e * e) * / (INR (S k) * INR (S k))) by ring_paths.
    rewrite z. exact (Rplus_le_compat _ _ _ _ a b).
  Qed.

  Theorem tail_event_null (B : R) (hB : forall k, variance P (f k) ≤ B) (e : R) (pe : 0 < e)
    : P (limsup_event (tail_event e)) = 0.
  Proof.
    set (D := (1 + 3 * 3) * B / (e * e)).
    destruct inverse_squares_summable as [s hs'].
    assert (hb : forall i, Rabs (P (tail_event e i)) ≤ D * / (INR (S i) * INR (S i))).
    { intro i. rewrite Rabs_pos_eq.
      - exact (tail_event_bound B hB e pe i).
      - apply measure_nonneg. exact (measurable_tail_event e i). }
    destruct (sum_cv_compare _ _ hb (D * s) (infinite_sum_scal D _ _ hs')) as [l hl].
    exact (borel_cantelli_1 P (tail_event e) (measurable_tail_event e) l hl).
  Qed.

  (** The exceptional set: some [1/(j + 1)] is exceeded infinitely often. *)
  Definition exceptional : X -> HProp
    := sup (fun j => limsup_event (tail_event (/ INR (S j)))).

  Example exceptional_at (x : X)
    : exceptional x = sup (fun j => limsup_event (tail_event (/ INR (S j)))) x
    := idpath.

  Lemma measurable_exceptional : is_measurable exceptional.
  Proof. exact (measurable_sup _ (fun j => measurable_limsup _ (measurable_tail_event _))). Qed.

  Theorem exceptional_null (B : R) (hB : forall k, variance P (f k) ≤ B)
    : P exceptional = 0.
  Proof.
    set (g := fun j => P (limsup_event (tail_event (/ INR (S j))))).
    assert (z : forall j, g j = 0)
      by (intro j; exact (tail_event_null B hB _ (Rinv_pos _ (INR_S_pos j)))).
    assert (zs : forall n, sum_f_R0 g n = 0).
    { induction n as [| n IH].
      - change (0 + g 0%nat = 0). rewrite z. ring_paths.
      - change (sum_f_R0 g n + g (S n) = 0). rewrite IH, z. ring_paths. }
    apply Rle_antisym.
    - exact (prob_sup_le P _ (fun j => measurable_limsup _ (measurable_tail_event _)) 0
               (Un_cv_ext _ _ _ (fun n => (zs n)^) (Un_cv_const 0))).
    - apply measure_nonneg. exact measurable_exceptional.
  Qed.

  (** Off [limsup (tail_event e)], both bounds hold from some square on. *)
  Lemma eventually_below (e : R) (x : X) (hx : ~ limsup_event (tail_event e) x)
    : merely {m : nat & forall K, (m <= K)%nat ->
        prod (Rabs (partial P f (S K * S K) x) < INR (S K) * INR (S K) * e)
             (gap P f (S K) x < INR (S K) * INR (S K) * e)}.
  Proof.
    destruct (LEM (merely {m : nat & ~ sup (fun k => tail_event e (m + k)%nat) x}) _)
      as [w | nw].
    2:{ destruct hx. intro m.
        destruct (LEM (sup (fun k => tail_event e (m + k)%nat) x) _) as [s | ns].
        - exact s.
        - destruct (nw (tr (m; ns))). }
    strip_truncations. destruct w as [m hm']. apply tr. exists m. intros K hK.
    assert (nt : ~ tail_event e K x).
    { intro t. apply hm'. rewrite <- (nat_add_sub_r_cancel hK) in t. exact (tr (K - m; t)). }
    split.
    - destruct (Rle_lt_dec (INR K.+1 * INR K.+1 * e) (Rabs (partial P f (K.+1 * K.+1) x)))
        as [l | l].
      + destruct (nt (tr (inl l))).
      + exact l.
    - destruct (Rle_lt_dec (INR K.+1 * INR K.+1 * e) (gap P f K.+1 x)) as [l | l].
      + destruct (nt (tr (inr l))).
      + exact l.
  Qed.

  (** * 2. The strong law *)

  Theorem strong_law (B : R) (hB : forall k, variance P (f k) ≤ B) (x : X) (hx : ~ exceptional x)
    : Un_cv (fun n => partial P f (S n) x * / INR (S n)) 0.
  Proof.
    intros eps peps.
    assert (two : 0 < 2) by (pose proof Rlt_0_1; linarith).
    pose proof (archimedes_inv _ (Rmult_lt_0_compat _ _ peps (Rinv_pos _ two))) as w.
    strip_truncations. destruct w as [j hj].
    pose proof (Rinv_pos _ (INR_S_pos j)) as pe. set (e := / INR (S j)) in *.
    assert (hx' : ~ limsup_event (tail_event e) x).
    { intro l. apply hx.
      exact (tr (exist (fun i => limsup_event (tail_event (/ INR (S i))) x) j l)). }
    pose proof (eventually_below e x hx') as w. strip_truncations. destruct w as [m hm'].
    apply tr. exists (S m * S m)%nat. intros n hn.
    pose proof (average_below P f e pe x m hm' n hn) as a.
    unfold Dist.Rdist.
    assert (z : partial P f n.+1 x / INR n.+1 - 0 = partial P f n.+1 x / INR n.+1)
      by ring_paths.
    rewrite z.
    assert (ee : eps = 2 * (eps * / 2)) by (field_paths; exact (Rlt_Req_neq' _ two)).
    rewrite ee. linarith.
  Qed.

  Corollary strong_law_almost_surely (B : R) (hB : forall k, variance P (f k) ≤ B)
    : {N : X -> HProp & prod (prod (is_measurable N) (P N = 0))
        (forall x, ~ N x -> Un_cv (fun n => partial P f (S n) x * / INR (S n)) 0)}.
  Proof.
    exact (exceptional; ((measurable_exceptional, exceptional_null B hB), strong_law B hB)).
  Qed.

End StrongLaw.
