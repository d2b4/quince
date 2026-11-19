(** The Borel-Cantelli lemmas. The event [limsup Uₙ] that infinitely
    many [Uₙ] occur is [⋂ₘ ⋃ₖ U (m + k)]. If [Σ P Uₙ] converges, then
    [P (limsup Uₙ) = 0]: it is at most the tail [Σ_{k} P (U (m + k))]
    for every [m] (Probability/UnionBound), and the tails tend to [0].
    If the [Uₙ] are mutually independent and the partial sums of
    [Σ P Uₙ] are unbounded, then [P (limsup Uₙ) = 1]: the complements
    of a block [U m, ..., U (m + n)] have probability
    [∏ (1 - pₖ) ≤ 1 / (1 + Σ pₖ)] (Probability/IndependentComplements),
    so [P (⋂ₖ U (m + k)ᶜ) = 0] and [P (⋃ₖ U (m + k)) = 1] for every [m],
    and continuity from above gives the limit. The bound comes from
    [∏ (1 - pₖ) (1 + Σ pₖ) ≤ 1], with no exponential.

    Original; Durrett, *Probability: Theory and Examples*, section 2.3,
    for the statements.

    Contents:
    1. The event [limsup Uₙ]
    2. A product bound
    3. The first lemma
    4. The second lemma

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets
 RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Sum.
From Quince.Analysis Require Import Sequences Series LimitAlgebra LimitOrder.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure MeasureMonotone MeasureContinuity.
From Quince.Probability Require Import ProbabilityMeasure Independence IndependentComplements
  UnionBound.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The event [limsup Uₙ] *)

Definition limsup_event `{Funext} {X : Type} (U : nat -> X -> HProp) : X -> HProp
  := inf_seq (fun m => sup (fun k => U (m + k)%nat)).

Example limsup_event_at `{Funext} {X : Type} (U : nat -> X -> HProp) (x : X)
  : limsup_event U x = Build_HProp (forall m, sup (fun k => U (m + k)%nat) x)
  := idpath.

(** * 2. A product bound *)

Lemma prod_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (q : nat -> R) (hq : forall k, 0 ≤ q k) (hq1 : forall k, q k ≤ 1) (n : nat)
  : prod (0 ≤ prod_upto (fun k => 1 - q k) n)
         (prod_upto (fun k => 1 - q k) n * (1 + sum_f_R0 q n) ≤ 1).
Proof.
  induction n as [| n [IH0 IH]].
  - change (sum_f_R0 q O) with ((0 : R) + q O).
    change (prod_upto (fun k => 1 - q k) O) with (1 - q O).
    pose proof (hq O) as a. pose proof (hq1 O) as b.
    refine (_, _); [linarith |].
    assert (e : (1 - q O) * (1 + (0 + q O)) = 1 - q O * q O) by cring_paths.
    rewrite e. pose proof (Rmult_le_pos _ _ a a). linarith.
  - change (prod_upto (fun k => 1 - q k) (S n))
      with (prod_upto (fun k => 1 - q k) n * (1 - q (S n))).
    change (sum_f_R0 q (S n)) with (sum_f_R0 q n + q (S n)).
    pose proof (cond_pos_sum q n hq) as pS. pose proof (hq (S n)) as a.
    pose proof (hq1 (S n)) as b.
    set (A := prod_upto (fun k => 1 - q k) n) in *. set (S' := sum_f_R0 q n) in *.
    set (t := q (S n)) in *.
    assert (b' : 0 ≤ 1 - t) by linarith.
    refine (Rmult_le_pos _ _ IH0 b', _).
    (* [A (1 - t) (1 + S' + t) = A (1 + S') - A t (S' + t)] *)
    assert (e : A * (1 - t) * (1 + (S' + t)) = A * (1 + S') - (A * t) * (S' + t))
      by cring_paths.
    rewrite e. assert (st : 0 ≤ S' + t) by linarith.
    pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ IH0 a) st) as c.
    clearbody A S' t. clear e. linarith.
Qed.

(** A non-negative [A] with [A (1 + S) ≤ 1] and [S ≥ 1 / ε] is at most [ε]. *)
Lemma small_of_prod `{lem : ExcludedMiddle} `{ua : Univalence}
    (A S e : R) (pA : 0 ≤ A) (pe : 0 < e) (h : A * (1 + S) ≤ 1)
  (hS : / e ≤ S)
  : A ≤ e.
Proof.
  assert (k : A * / e ≤ 1).
  { refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ pA _) h). linarith. }
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pe) k) as k'.
  assert (q : e * (A * / e) = A) by (cfield_paths; exact (Rlt_neq _ pe)).
  rewrite q, Rmult_1_r in k'. exact k'.
Qed.

Section BorelCantelli.

  Lemma measurable_tail_sup
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (U : nat -> X -> HProp)
      (mU : forall k, is_measurable (U k)) (m : nat) : is_measurable (sup (fun k => U (m + k)%nat)).
  Proof. exact (measurable_sup _ (fun k => mU _)). Qed.

  Lemma measurable_limsup `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (U : nat -> X -> HProp)
      (mU : forall k, is_measurable (U k)) : is_measurable (limsup_event U).
  Proof. exact (measurable_inf_seq _ (measurable_tail_sup U mU)). Qed.

  (** * 3. The first lemma *)

  Theorem borel_cantelli_1 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (U : nat -> X -> HProp)
      (mU : forall k, is_measurable (U k)) (l : R) (hs : infinite_sum (fun k => P (U k)) l)
    : P (limsup_event U) = 0.
  Proof.
    set (p := fun k => P (U k)) in *.
    (* the tail series from [m] sums to [l - Σ_{k<m} p k] *)
    assert (tail : forall m, infinite_sum (fun k => P (U (m + k)%nat)) (l - sum_range p m)).
    { intro m. unfold infinite_sum.
      refine (Un_cv_ext _ _ _ _ (CV_minus _ _ _ _ (Un_cv_shift _ _ m hs)
                                   (Un_cv_const (sum_range p m)))).
      intro n. cbv beta.
      change (sum_f_R0 p (n + m)%nat) with (sum_range p (S (n + m))).
      rewrite (nat_add_comm n m), <- nat_add_succ_r, <- (sum_tail p m n).
      change (fun k => P (U (m + k)%nat)) with (fun k => p (m + k)%nat). cring_paths. }
    assert (bnd : forall m, P (limsup_event U) ≤ l - sum_range p m).
    { intro m. refine (Rle_trans _ _ _ _ (prob_sup_le P _ (fun k => mU _) _ (tail m))).
      refine (measure_mono P _ _ (measurable_limsup U mU) (measurable_tail_sup U mU m) _).
      intros x w. exact (w m). }
    assert (cv : Un_cv (fun m => l - sum_range p m) (l - l))
      by exact (CV_minus _ _ _ _ (Un_cv_const l) (Un_cv_unshift_S _ _ hs)).
    apply Rle_antisym.
    - exact (Rle_rewrite_r (Rplus_opp_r l) (Un_cv_le _ _ _ _ (Un_cv_const _) cv bnd)).
    - exact (measure_nonneg _ (measurable_limsup U mU)).
  Qed.

  (** * 4. The second lemma *)

  Lemma tail_compl_null `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (U : nat -> X -> HProp)
      (mU : forall k, is_measurable (U k)) (h : MutuallyIndependent P U)
    (hd : forall M : R, merely {n : nat & M ≤ sum_f_R0 (fun k => P (U k)) n}) (m : nat)
    : P (inf_seq (fun k => complement (U (m + k)%nat))) = 0.
  Proof.
    set (p := fun k => P (U k)) in *.
    assert (hp : forall k, 0 ≤ p k) by (intro k; exact (measure_nonneg _ (mU k))).
    assert (hp1 : forall k, p k ≤ 1) by (intro k; exact (prob_le_one P _ (mU k))).
    set (I := inf_seq (fun k => complement (U (m + k)%nat))).
    assert (mI : is_measurable I)
      by exact (measurable_inf_seq _ (fun k => measurable_compl _ (mU _))).
    assert (mJ : forall n, is_measurable (inter_upto (fun k => complement (U (m + k)%nat)) n)).
    { intro n. induction n as [| n IH].
      - exact (measurable_compl _ (mU _)).
      - exact (measurable_meet _ _ IH (measurable_compl _ (mU _))). }
    assert (sub : forall n, subset I (inter_upto (fun k => complement (U (m + k)%nat)) n)).
    { intro n. induction n as [| n IH]; intros x w; [exact (w O) | exact (IH x w, w (S n))]. }
    apply Rle_antisym; [| exact (measure_nonneg _ mI)].
    apply Rle_0_epsilon. intros eps pe.
    pose proof (Rhalf_pos eps pe) as pe2.
    refine (Trunc_rec _ (hd (/ (eps / 2) + sum_range p m))). intros [n hn].
    pose proof (prod_bound (fun k => p (m + k)%nat) (fun k => hp _) (fun k => hp1 _) n)
      as [A0 A1].
    pose proof (measure_mono P _ _ mI (mJ n) (sub n)) as le.
    rewrite (block_compl P U mU h m n) in le.
    (* the block's sum is at least [Σ_{k ≤ n} p k - Σ_{k < m} p k ≥ 2 / ε] *)
    assert (hS : / (eps / 2) ≤ sum_f_R0 (fun k => p (m + k)%nat) n).
    { pose proof (sum_tail p m n) as t. pose proof (sum_range_le_length p hp (S n) (m + S n)%nat (leq_add_l _ _)) as a.
      change (sum_range p (S n)) with (sum_f_R0 p n) in a.
      rewrite <- t in a. clearbody p. clear t. linarith. }
    pose proof (small_of_prod _ _ _ A0 pe2 A1 hS) as sm.
    change (P I ≤ prod_upto (fun k => 1 - p (m + k)%nat) n) in le.
    set (A := prod_upto (fun k => 1 - p (m + k)%nat) n) in *.
    clearbody I p A. clear - le sm pe. linarith.
  Qed.

  Theorem borel_cantelli_2 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (U : nat -> X -> HProp)
      (mU : forall k, is_measurable (U k)) (h : MutuallyIndependent P U)
    (hd : forall M : R, merely {n : nat & M ≤ sum_f_R0 (fun k => P (U k)) n})
    : P (limsup_event U) = 1.
  Proof.
    set (V := fun m => sup (fun k => U (m + k)%nat)).
    (* the complement of [V m] is the tail of complements *)
    assert (cV : forall m, complement (V m) = inf_seq (fun k => complement (U (m + k)%nat))).
    { intro m. apply path_subset; intros x w.
      - intros k u. exact (w (tr (k; u))).
      - intro s. strip_truncations. destruct s as [k u]. exact (w k u). }
    assert (one : forall m, P (V m) = 1).
    { intro m. pose proof (prob_compl P (V m) (measurable_tail_sup U mU m)) as c.
      rewrite cV, (tail_compl_null P U mU h hd m) in c.
      set (a := P (V m)) in *. clearbody a.
      assert (e : (0 : R) + a = 1 - a + a) by exact (ap (fun w => w + a) c).
      assert (e1 : a = 0 + a) by cring_paths. assert (e2 : 1 - a + a = 1) by cring_paths.
      exact (e1 @ e @ e2). }
    assert (dec : forall n, subset (V (S n)) (V n)).
    { intros n x w. strip_truncations. destruct w as [k u].
      exact (tr (S k; transport (fun j => U j x) (nat_add_succ_r n k)^ u)). }
    pose proof (measure_continuous_above P V (measurable_tail_sup U mU) dec) as c.
    exact (UL_sequence _ _ _ c (Un_cv_ext _ _ _ (fun n => (one n)^) (Un_cv_const 1))).
  Qed.

End BorelCantelli.
