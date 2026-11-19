(** The two tail bounds behind the strong law of large numbers, by
    Rajchman's argument through the squares. Every [n] lies between
    consecutive squares, [n = K² + d] with [d ≤ 2K] (SquareSums). For square-integrable
    [f₀, f₁, ...] with variances at most [B], write [Sₙ] for the centred
    sum [Σ_{k < n} (fₖ - E fₖ)] and [gap K] for [Σ_{K² ≤ j < (K + 1)²}
    |fⱼ - E fⱼ|], so that [|S_{K² + d}| ≤ |S_{K²}| + gap K]. For pairwise
    independent [fₖ], [E S_{K²}² ≤ K² B] (VarianceSum), so Markov gives
    [P (|S_{K²}| ≥ K² ε) ≤ B / (ε² K²)]. By the finite Cauchy-Schwarz
    bound [(Σ_{i < m} aᵢ)² ≤ m Σ aᵢ²] (SquareSums),
    [gap K² ≤ (2K + 1) Σ (fⱼ - E fⱼ)²],
    whose expectation is at most [(2K + 1)² B ≤ 9 K² B], so
    [P (gap K ≥ K² ε) ≤ 9 B / (ε² K²)]. Pathwise, if [|S_{K²}|] and
    [gap K] stay below [K² e] for every [K] past [m], then writing
    [n + 1 = K² + d] gives [|Sₙ₊₁| < 2 K² e ≤ 2 (n + 1) e].

    The bound [B] is a hypothesis of each theorem rather than a section
    variable: as a section variable its universes are fixed, and
    unifying [variance] with the expectations produced by VarianceSum
    then fails and unfolds the integral.

    Original; Chung, *A Course in Probability Theory*, Theorem 5.1.2, for
    the method.

    Contents:
    1. The two tail bounds
    2. Averages between squares

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import SquareSums AbsoluteSeries.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear.
From Quince.Probability Require Import ProbabilityMeasure Independence LebesgueExpectation
  MarkovIntegral VarianceSum.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
(** * 1. The two tail bounds *)

Section Bounds.

  (** The centred partial sum [Σ_{k < n} (fₖ - E fₖ)]. *)
  Definition partial `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R) (f : nat -> X -> R)
      (n : nat) (x : X) : R := sum_range (fun k => centered P f k x) n.

  Example partial_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R) (f : nat -> X -> R)
      (x : X) : partial P f 0 x = 0 := idpath.

  (** The gap sum [Σ_{K² ≤ j < (K + 1)²} |fⱼ - E fⱼ|]. *)
  Definition gap `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R) (f : nat -> X -> R)
      (K : nat) (x : X) : R
    := sum_range (fun i => Rabs (centered P f (K * K + i) x)) (S (K + K)).

  Example gap_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R) (f : nat -> X -> R)
      (x : X) : gap P f 0 x = 0 + Rabs (centered P f 0 x) := idpath.

  Lemma gap_control `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R) (f : nat -> X -> R)
      (K d : nat) (hd : (d <= K + K)%nat) (x : X)
    : Rabs (partial P f (K * K + d) x) ≤ Rabs (partial P f (K * K) x) + (gap P f) K x.
  Proof.
    unfold partial. rewrite (sum_range_add (fun k => centered P f k x) (K * K) d).
    refine (Rle_trans _ _ _ (Rabs_triang _ _) (Rplus_le_compat_l _ _ _ _)).
    refine (Rle_trans _ _ _ (Rabs_sum_range_le _ d) _).
    exact (sum_range_le_length _ (fun i => Rabs_pos _) d _ (leq_succ_r hd)).
  Qed.

  Lemma B_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (B : R) (hB : forall k, variance P (f k) ≤ B) : 0 ≤ B.
  Proof.
    pose proof (hB 0%nat) as h. unfold variance in h.
    refine (Rle_trans _ _ _ _ h). apply expectation_nonneg; [exact _ |].
    intro x. apply Rle_0_sqr.
  Qed.

  Theorem square_tail_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
      (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
      (B : R) (hB : forall k, variance P (f k) ≤ B) (k : nat) (eps : R) (pe : 0 < eps)
    : P (ge_event (fun x => Rabs (partial P f (S k * S k) x)) (INR (S k) * INR (S k) * eps))
      ≤ B / (eps * eps) * / (INR (S k) * INR (S k)).
  Proof.
    set (n := (k.+1 * k.+1)%nat).
    assert (ev : expectation P (fun x => (partial P f) n x * (partial P f) n x) ≤ INR n * B).
    { refine (transport (fun w => w ≤ INR n * B) (expectation_sum_square P f hm hs hind n)^ _).
      refine (sum_range_le_const _ B _ n). intro i. exact (hB i). }
    pose proof (INR_S_pos k) as pc. set (c := INR k.+1) in *.
    assert (pa : 0 < c * c) by exact (Rmult_lt_0_compat _ _ pc pc).
    assert (ea : INR n = c * c) by exact (INR_mul_nat _ _).
    rewrite ea in ev. set (t := c * c * eps).
    assert (pt : 0 < t) by exact (Rmult_lt_0_compat _ _ pa pe).
    pose proof (integrable_sum_square P f hm hs n).
    pose proof (measurable_sum_range (centered P f) (measurable_centered P f hm) n).
    assert (m : t * t * P (ge_event (fun x => Rabs (partial P f n x)) t)
                ≤ expectation P (fun x => (partial P f) n x * (partial P f) n x)).
    { refine (markov P _ (fun x => Rle_0_sqr _) _ (measurable_ge_event _ t) (t * t) _).
      intros x e. exact (sqr_le_of_abs _ _ (Rlt_le_incl _ _ pt) e). }
    assert (e : c * c * B * / (t * t) = B / (eps * eps) * / (c * c)).
    { unfold t. cfield_paths. split; refine (Rlt_neq _ _); assumption. }
    rewrite <- e. exact (le_div_of_mult _ _ _ (Rmult_lt_0_compat _ _ pt pt) (Rle_trans _ _ _ m ev)).
  Qed.

  Theorem gap_tail_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (f : nat -> X -> R)
      (hm : forall k, IsMeasurableMap (f k))
      (hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
      (B : R) (hB : forall k, variance P (f k) ≤ B) (k : nat) (eps : R) (pe : 0 < eps)
    : P (ge_event (gap P f (S k)) (INR (S k) * INR (S k) * eps))
      ≤ 3 * 3 * B / (eps * eps) * / (INR (S k) * INR (S k)).
  Proof.
    set (K := S k). set (q := S (K + K)%nat). set (y := fun i x => centered P f (K * K + i)%nat x).
    pose proof (fun i => integrable_centered_sq P f hm hs (K * K + i)%nat) as hy.
    pose proof (fun j => measurable_centered P f hm j) as hmc.
    pose proof (integrable_sum_range P (fun i x => y i x * y i x) hy q) as hsum.
    (* [E[q Σ yᵢ²] ≤ q (q B)] *)
    assert (ev : expectation P (fun x => INR q * sum_range (fun i => y i x * y i x) q)
                 ≤ INR q * (INR q * B)).
    { refine (transport (fun w => w ≤ INR q * (INR q * B)) (expectation_scal P (INR q) _)^ _).
      refine (Rmult_le_compat_l _ _ _ (INR_nonneg q) _).
      refine (transport (fun w => w ≤ INR q * B) (expectation_sum_range P _ hy q)^ _).
      refine (sum_range_le_const _ B _ q). intro i. exact (hB (K * K + i)%nat). }
    assert (hg : IsMeasurableMap (gap P f K))
      by exact (measurable_sum_range (fun i x => Rabs (y i x)) (fun i => _) q).
    set (t := INR K * INR K * eps).
    pose proof (INR_S_pos k) as pc. change (INR k.+1) with (INR K) in pc. set (c := INR K) in *.
    assert (pa : 0 < c * c) by exact (Rmult_lt_0_compat _ _ pc pc).
    assert (pt : 0 < t) by exact (Rmult_lt_0_compat _ _ pa pe).
    (* Markov, with [gap² ≤ q Σ yᵢ²] *)
    assert (m : t * t * P (ge_event (gap P f K) t)
                ≤ expectation P (fun x => INR q * sum_range (fun i => y i x * y i x) q)).
    { refine (markov P _ _ _ (measurable_ge_event _ t) (t * t) _).
      - intro x. refine (Rmult_le_pos _ _ (INR_nonneg q) _).
        exact (sum_range_le_length _ (fun i => Rle_0_sqr _) 0 q (leq_zero_l _)).
      - intros x e. refine (Rle_trans _ _ _ (sqr_le_of_abs _ _ (Rlt_le_incl _ _ pt) _) _).
        { exact (Rle_trans _ _ _ e (Rle_abs _)). }
        assert (ee : sum_range (fun i => Rabs (y i x) * Rabs (y i x)) q
                     = sum_range (fun i => y i x * y i x) q).
        { apply (ap (fun h => sum_range h q)). apply path_forall. intro i.
          rewrite <- Rabs_mult. exact (Rabs_pos_eq _ (Rle_0_sqr _)). }
        rewrite <- ee. exact (sum_square_le (fun i => Rabs (y i x)) q). }
    (* [q = 2K + 1 ≤ 3K] *)
    pose proof (B_nonneg P f B hB) as pB.
    assert (eq : INR q = 1 + (c + c)).
    { change (1 + INR (K + K)%nat = 1 + (c + c)). rewrite INR_add. reflexivity. }
    assert (c1 : 1 ≤ c).
    { unfold c, K. change (1 ≤ 1 + INR k). pose proof (INR_nonneg k). linarith. }
    assert (Mle : INR q ≤ 3 * c) by (rewrite eq; linarith).
    assert (p3 : 0 ≤ 3 * c) by linarith.
    assert (MM : INR q * (INR q * B) ≤ 3 * c * (3 * c * B)).
    { refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (INR_nonneg q)
                                 (Rmult_le_compat_r _ _ _ pB Mle)) _).
      exact (Rmult_le_compat_r _ _ _ (Rmult_le_pos _ _ p3 pB) Mle). }
    assert (e : 3 * c * (3 * c * B) * / (t * t) = 3 * 3 * B / (eps * eps) * / (c * c)).
    { unfold t. cfield_paths. split; refine (Rlt_neq _ _); assumption. }
    rewrite <- e.
    exact (le_div_of_mult _ _ _ (Rmult_lt_0_compat _ _ pt pt)
             (Rle_trans _ _ _ m (Rle_trans _ _ _ ev MM))).
  Qed.

  (** * 2. Averages between squares *)

  (** Once both bounds hold from the square [(m + 1)²] on, the average
      [Sₙ₊₁ / (n + 1)] is below [2 e]. *)
  Lemma average_below `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} (P : (X -> HProp) -> R) (f : nat -> X -> R)
      (e : R) (pe : 0 < e) (x : X) (m : nat)
    (h : forall K, (m <= K)%nat ->
        prod (Rabs (partial P f (S K * S K) x) < INR (S K) * INR (S K) * e)
             (gap P f (S K) x < INR (S K) * INR (S K) * e))
    (n : nat) (hn : (S m * S m <= n)%nat)
    : Rabs (partial P f (S n) x * / INR (S n)) < 2 * e.
  Proof.
    (* [n + 1 = K² + d] with [d ≤ 2K] *)
    destruct (square_decomposition n.+1) as [K [d [en hd]]].
    assert (rn : INR n.+1 = INR K * INR K + INR d)
      by (rewrite en, INR_add, INR_mul_nat; reflexivity).
    assert (rd : INR d ≤ INR K + INR K) by (rewrite <- INR_add; exact (INR_le _ _ hd)).
    assert (rm : INR m.+1 * INR m.+1 ≤ INR n) by (rewrite <- INR_mul_nat; exact (INR_le _ _ hn)).
    (* [K > m], as [K ≤ m] gives [n + 1 ≤ K² + 2K < (m + 1)² ≤ n] *)
    assert (noK : forall K0, K0 = K -> (K0 <= m)%nat -> Empty).
    { intros K0 p l. destruct p. pose proof (INR_le _ _ l) as cm. pose proof (INR_nonneg K0) as c0.
      change (INR m.+1) with (1 + INR m) in rm. change (INR n.+1) with (1 + INR n) in rn.
      set (c := INR K0) in *. set (M := INR m) in *.
      assert (sq : (1 + c) * (1 + c) ≤ (1 + M) * (1 + M)).
      { refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ _ _) (Rmult_le_compat_r _ _ _ _ _));
          linarith. }
      assert (ex : (1 + c) * (1 + c) = c * c + (c + c) + 1) by cring_paths.
      rewrite ex in sq. generalize dependent ((1 + M) * (1 + M)). generalize dependent (c * c).
      intros. assert (rn1 : 1 + INR n ≤ r + INR d) by (rewrite rn; exact (Rle_refl _)).
      refine (Rlt_not_le (INR n) r0 _ rm). linarith. }
    destruct K as [| K].
    { destruct (noK 0%nat idpath (leq_zero_l _)). }
    destruct (leq_dichotomy m K) as [l | l].
    2:{ destruct (noK (S K) idpath l). }
    (* [|Sₙ₊₁| ≤ |S_{K²}| + gap K < 2 K² e ≤ 2 (n + 1) e] *)
    destruct (h K l) as [a1 a2].
    pose proof (gap_control P f (S K) d hd x) as gc.
    assert (pn : partial P f n.+1 x = (partial P f) (S K * S K + d) x) by (rewrite en; reflexivity).
    rewrite pn. clear pn.
    pose proof (INR_S_pos n) as pa. pose proof (INR_nonneg d) as d0.
    rewrite Rabs_mult, (Rabs_pos_eq (/ INR n.+1) (Rlt_le_incl _ _ (Rinv_pos _ pa))).
    assert (e2 : 2 * e = 2 * e * INR n.+1 * / INR n.+1)
      by (cfield_paths; exact (Rlt_neq _ pa)).
    rewrite e2. refine (Rmult_lt_compat_r _ _ _ (Rinv_pos _ pa) _).
    rewrite rn. set (c := INR (S K)) in *.
    assert (ce : 0 ≤ (c * c) * e) by exact (Rmult_le_pos _ _ (Rle_0_sqr _) (Rlt_le_incl _ _ pe)).
    assert (de : 0 ≤ INR d * e) by exact (Rmult_le_pos _ _ d0 (Rlt_le_incl _ _ pe)).
    assert (ee : 2 * e * (c * c + INR d) = 2 * (c * c * e) + 2 * (INR d * e)) by cring_paths.
    rewrite ee. linarith.
  Qed.

End Bounds.
