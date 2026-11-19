(** Power series in several variables, centred at [0]. A series is
    its family of coefficients [a : (Fin n -> nat) -> R]; its part of
    degree [d] at [x] is [mhom a d x = Σ_(|α| = d) a_α x^α], and its sum
    is taken by degree: the series has sum [s] at [x] when
    [Σ_d mhom a d x = s] ([mps_sum]). It converges absolutely at [x]
    when the series of the parts of [|a|] at [|x|] converges.

    The convergence theorem is on the diamond: if [|a_α| r^|α| ≤ M] for
    every [α] and [|x_1| + ... + |x_n| < r], the part of degree [d] of
    the absolute series is at most [M q^d], with
    [q = (|x_1| + ... + |x_n|) / r] ([mhom_abs_bound], through
    [msum_mpow_le]), so the series converges absolutely, with sum at
    most [M / (1 - q)] ([mps_abs_cv], [mps_cv]). Gantumur states the
    bound on the polydisc [|x_i| < r_i]; that form is
    [MultiPolydisc.v]. The sum is linear in the coefficients.

    Original, following Gantumur, MATH 580 Lecture Notes 2 (2011),
    (23)–(24), p. 6, and the paragraph before Exercise 11, pp. 6–7, and
    docs/hints/05-analysis.md (Power series (c), forms F1 and F2; the
    sum by degree and the diamond are the hint's, not the notes').

    Contents:
    1. Finite sums over the variables
    2. The parts of each degree
    3. Convergence on the diamond
    4. Linearity

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow Sum.
From Quince.Combinatorics Require Import ListSum.
From Quince.Hierarchy Require Import CRingTactic CFieldTactic.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series AbsoluteSeries GeometricSeries
  MultiIndex Multinomial.
Local Open Scope hierarchy_scope.

(** * 1. Finite sums over the variables *)

Lemma sum_fin_scal_R `{ua : Univalence} (n : nat) (c : R) (x : Fin n -> R)
  : sum_fin n (fun i => c * x i) = c * sum_fin n x.
Proof.
  induction n as [| n IH].
  - change (0 = c * 0). cring_paths.
  - change (sum_fin n (fun i => c * x (inl i)) + c * x (inr tt)
            = c * (sum_fin n (fun i => x (inl i)) + x (inr tt))).
    rewrite IH. cring_paths.
Qed.

Lemma sum_fin_nonneg_R `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (x : Fin n -> R) (h : forall i, 0 ≤ x i)
  : 0 ≤ sum_fin n x.
Proof.
  induction n as [| n IH].
  - change (0 ≤ 0). linarith.
  - change (0 ≤ sum_fin n (fun i => x (inl i)) + x (inr tt)).
    pose proof (IH (fun i => x (inl i)) (fun i => h _)). pose proof (h (inr tt)). linarith.
Qed.

Section MultiPowerSeries.

  (** * 2. The parts of each degree *)

  Definition mhom {n : nat} (a : (Fin n -> nat) -> R) (d : nat) (x : Fin n -> R) : R
    := msum n d (fun α => a α * mpow x α).

  Definition mps_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (a : (Fin n -> nat) -> R) (x : Fin n -> R) (s : R) : Type
    := infinite_sum (fun d => mhom a d x) s.

  (** The coefficients are bounded by [M / r^|α|], the shape of
      [Radius.ps_bounded]. *)
  Definition mps_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (a : (Fin n -> nat) -> R) (r : R) : Type
    := merely {M : R & forall α, Rabs (a α) * pow r (mdeg α) ≤ M}.

  Lemma mhom_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (a : (Fin n -> nat) -> R) (d : nat) (x : Fin n -> R)
    : Rabs (mhom a d x) ≤ mhom (fun α => Rabs (a α)) d (fun i => Rabs (x i)).
  Proof.
    refine (Rle_trans _ _ _ (msum_abs_le _ _ _) _). apply msum_le; intros α.
    rewrite Rabs_mult, mpow_abs. exact (Rle_refl _).
  Qed.

  Lemma mhom_abs_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (a : (Fin n -> nat) -> R) (d : nat) (x : Fin n -> R)
    : 0 ≤ mhom (fun α => Rabs (a α)) d (fun i => Rabs (x i)).
  Proof.
    apply msum_nonneg; intros α.
    apply Rmult_le_pos; [apply Rabs_pos | apply mpow_nonneg; intros i; apply Rabs_pos].
  Qed.

  Lemma mhom_scal_x `{ua : Univalence}
      {n : nat} (a : (Fin n -> nat) -> R) (d : nat) (t : R) (x : Fin n -> R)
    : mhom a d (fun i => t * x i) = pow t d * mhom a d x.
  Proof.
    unfold mhom. rewrite <- msum_scal. apply msum_ext; intros α hα.
    rewrite mpow_scal, hα. cring_paths.
  Qed.

  (** * 3. Convergence on the diamond *)

  Lemma mhom_abs_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (a : (Fin n -> nat) -> R) (r M : R) (hr : 0 < r)
    (hM : forall α, Rabs (a α) * pow r (mdeg α) ≤ M) (d : nat) (x : Fin n -> R)
    : mhom (fun α => Rabs (a α)) d (fun i => Rabs (x i))
      ≤ M * pow (sum_fin n (fun i => Rabs (x i)) / r) d.
  Proof.
    assert (M0 : 0 ≤ M).
    { pose proof (hM (fun _ => 0%nat)) as h. pose proof (Rabs_pos (a (fun _ => 0%nat))) as X.
      pose proof (pow_le r (mdeg (fun _ : Fin n => 0%nat)) (Rlt_le_incl _ _ hr)) as X0.
      pose proof (Rmult_le_pos _ _ X X0). linarith. }
    assert (rinv : r * / r = 1).
    { assert (rn : r <> 0). { intros e. rewrite e in hr. linarith. }
      cfield_paths. exact rn. }
    refine (Rle_trans _ (msum n d (fun α => M * mpow (fun i => / r * Rabs (x i)) α)) _ _ _).
    - apply msum_le; intros α. rewrite mpow_scal.
      assert (e : Rabs (a α) * mpow (fun i => Rabs (x i)) α
                  = (Rabs (a α) * pow r (mdeg α))
                    * (pow (/ r) (mdeg α) * mpow (fun i => Rabs (x i)) α)).
      { transitivity (Rabs (a α) * pow (r * / r) (mdeg α) * mpow (fun i => Rabs (x i)) α).
        - rewrite rinv, pow_1_l. cring_paths.
        - rewrite pow_mult_distrib. cring_paths. }
      rewrite e. apply Rmult_le_compat_r; [| exact (hM α)].
      apply Rmult_le_pos.
      + apply pow_le, Rlt_le_incl, Rinv_pos, hr.
      + apply mpow_nonneg; intros i; apply Rabs_pos.
    - rewrite msum_scal. apply Rmult_le_compat_l; [exact M0 |].
      refine (Rle_trans _ _ _ (msum_mpow_le _ _ _ _) _).
      + intros i. apply Rmult_le_pos; [apply Rlt_le_incl, Rinv_pos, hr | apply Rabs_pos].
      + rewrite sum_fin_scal_R.
        apply (transport (fun t => pow t d ≤ _) (Rmult_comm _ _)). exact (Rle_refl _).
  Qed.

  (** F2: absolute convergence on the diamond, with the geometric bound. *)
  Theorem mps_abs_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (a : (Fin n -> nat) -> R) (r M : R) (hr : 0 < r)
    (hM : forall α, Rabs (a α) * pow r (mdeg α) ≤ M) (x : Fin n -> R)
    (hx : sum_fin n (fun i => Rabs (x i)) < r)
    : {s : R & (infinite_sum (fun d => mhom (fun α => Rabs (a α)) d (fun i => Rabs (x i))) s
                * (s ≤ M * / (1 - sum_fin n (fun i => Rabs (x i)) / r)))%type}.
  Proof.
    set (q := sum_fin n (fun i => Rabs (x i)) / r).
    assert (q0 : 0 ≤ q).
    { apply Rmult_le_pos; [apply sum_fin_nonneg_R; intros i; apply Rabs_pos
                          | apply Rlt_le_incl, Rinv_pos, hr]. }
    assert (q1 : q < 1).
    { assert (rn : r <> 0). { intros e. rewrite e in hr. linarith. }
      assert (e : q = 1 - (r - sum_fin n (fun i => Rabs (x i))) / r).
      { unfold q. cfield_paths. exact rn. }
      rewrite e. pose proof (Rmult_lt_0_compat _ _ (Rlt_minus_pos _ _ hx) (Rinv_pos _ hr)).
      change ((r - sum_fin n (fun i => Rabs (x i))) / r)
        with ((r - sum_fin n (fun i => Rabs (x i))) * / r). linarith. }
    assert (G : infinite_sum (fun d => M * pow q d) (M * / (1 - q))).
    { apply infinite_sum_scal, GP_infinite. rewrite (Rabs_right q q0). exact q1. }
    destruct (sum_cv_compare _ _ (fun d => transport (fun t => t ≤ M * pow q d)
                (Rabs_right _ (mhom_abs_nonneg a d x))^ (mhom_abs_bound a r M hr hM d x)) _ G)
      as [s hs].
    exists s. split; [exact hs |].
    exact (infinite_sum_le _ _ _ _ (fun d => mhom_abs_bound a r M hr hM d x) hs G).
  Qed.

  Theorem mps_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (a : (Fin n -> nat) -> R) (r M : R) (hr : 0 < r)
    (hM : forall α, Rabs (a α) * pow r (mdeg α) ≤ M) (x : Fin n -> R)
    (hx : sum_fin n (fun i => Rabs (x i)) < r)
    : {s : R & mps_sum a x s}.
  Proof.
    destruct (mps_abs_cv a r M hr hM x hx) as [l [hl _]].
    exact (sum_cv_compare _ _ (fun d => mhom_abs_le a d x) l hl).
  Qed.

  Theorem mps_cv_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (a : (Fin n -> nat) -> R) (r : R) (hr : 0 < r)
    (hb : mps_bounded a r) (x : Fin n -> R) (hx : sum_fin n (fun i => Rabs (x i)) < r)
    : merely {s : R & mps_sum a x s}.
  Proof.
    strip_truncations. destruct hb as [M hM]. exact (tr (mps_cv a r M hr hM x hx)).
  Qed.

  (** * 4. Linearity *)

  Lemma mhom_plus `{ua : Univalence}
      {n : nat} (a b : (Fin n -> nat) -> R) (d : nat) (x : Fin n -> R)
    : mhom (fun α => a α + b α) d x = mhom a d x + mhom b d x.
  Proof.
    unfold mhom. rewrite <- msum_plus. apply msum_ext; intros α _. cring_paths.
  Qed.

  Lemma mhom_scal `{ua : Univalence}
      {n : nat} (c : R) (a : (Fin n -> nat) -> R) (d : nat) (x : Fin n -> R)
    : mhom (fun α => c * a α) d x = c * mhom a d x.
  Proof.
    unfold mhom. rewrite <- msum_scal. apply msum_ext; intros α _. cring_paths.
  Qed.

  Lemma mps_sum_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (a b : (Fin n -> nat) -> R) (x : Fin n -> R) (s t : R)
    (ha : mps_sum a x s) (hb : mps_sum b x t)
    : mps_sum (fun α => a α + b α) x (s + t).
  Proof.
    refine (infinite_sum_ext _ _ _ (fun d => (mhom_plus a b d x)^) _).
    exact (infinite_sum_plus _ _ _ _ ha hb).
  Qed.

  Lemma mps_sum_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (c : R) (a : (Fin n -> nat) -> R) (x : Fin n -> R) (s : R)
    (ha : mps_sum a x s)
    : mps_sum (fun α => c * a α) x (c * s).
  Proof.
    refine (infinite_sum_ext _ _ _ (fun d => (mhom_scal c a d x)^) _).
    exact (infinite_sum_scal _ _ _ ha).
  Qed.

End MultiPowerSeries.

(** In one variable the part of degree [1] is [a_1 x]. *)
Example mhom_one_variable (a : (Fin 1 -> nat) -> R) (x : Fin 1 -> R)
  : mhom a 1 x = 0 + 0 + a (fin_snoc (fun i : Fin 0 => Empty_rec i) 1%nat) * (1 * pow (x (inr tt)) 1)
  := idpath.
