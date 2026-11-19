(** A power series in several variables recentred at a point of its
    diamond. Let [|a_α| r^|α| ≤ M] with [r > 0], and let
    [|c_1| + … + |c_n| < r]. The recentred coefficients are the sums
    [b_β = Σ_d Σ_(|α| = d) C(α, β) a_α c^(α - β)] ([rterm],
    [mps_recentre]). Each converges ([mps_recentre_cv]); for [y ≥ 0]
    with [Σ_i (|c_i| + y_i) < r],
    [|b_β| y^β ≤ M / (1 - Σ_i (|c_i| + y_i) / r)]
    ([mps_recentre_bounded]); and for [Σ_i (|c_i| + |h_i|) < r], the
    series of [a] at [c + h] and the series of [b] at [h] have the same
    sum ([mps_recentre_sum]).

    Original, written in docs/hints/05-analysis.md, Power series (e),
    form H1, route step 2 and lemma 2, following the estimate in the
    proof of T. Gantumur, MATH 580 Lecture Notes 2: The
    Cauchy-Kovalevskaya theorem (2011), Lemma 4, pp. 2–3 (one complex
    variable, on a disc). Departures: several real variables, the
    diamond in place of the disc, and the bound at any [y], of which
    the hint's [y = (s, …, s)], [M r / (r - κ - n s)], is a case.

    Contents:
    1. The recentred coefficients
    2. Convergence and the bound
    3. The sum

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow Sum.
From Quince.Combinatorics Require Import ListSum BinomialCoefficient.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Hierarchy Require Import CRingTactic CFieldTactic.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series LimitAlgebra LimitOrder AbsoluteSeries
  MultiIndex MultiPowerSeries MultiPolydisc MultiCauchyProduct MultiSubst MultiSumExchange TriSeries
  MultiBinomial.
Local Open Scope hierarchy_scope.

(** * 1. The recentred coefficients *)

(** The part of degree [d] of the series of [b_β]. *)
Definition rterm {n : nat} (a : (Fin n -> nat) -> R) (c : Fin n -> R) (β : Fin n -> nat)
  (d : nat) : R
  := msum n d (fun α => a α * mchoose α β * mpow c (fun i => (α i - β i)%nat)).

(** In one variable, at [β = (0)] and degree [1], the one term is
    [a_1 · C(1, 0) · c^1]. *)
Example rterm_one_variable (a : (Fin 1 -> nat) -> R) (c : Fin 1 -> R)
  : rterm a c (fin_snoc (fun i : Fin 0 => Empty_rec i) 0%nat) 1
    = 0 + 0 + a (fin_snoc (fun i : Fin 0 => Empty_rec i) 1%nat) * (1 * INR 1)
                * (1 * pow (c (inr tt)) 1)
  := idpath.

(** [b] is the family of recentred coefficients of [a] at [c]. *)
Definition mps_recentre `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (a : (Fin n -> nat) -> R) (c : Fin n -> R)
  (b : (Fin n -> nat) -> R) : Type
  := forall β, infinite_sum (fun d => rterm a c β d) (b β).

Lemma mchoose_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} : forall (α β : Fin n -> nat), 0 ≤ mchoose α β.
Proof.
  induction n as [| n IH]; intros α β.
  - change (0 ≤ 1). linarith.
  - change (0 ≤ mchoose (fun i => α (inl i)) (fun i => β (inl i))
                 * INR (nat_choose (α (inr tt)) (β (inr tt)))).
    exact (Rmult_le_pos _ _ (IH _ _) (INR_nonneg _)).
Qed.

Lemma mbinom_abs `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (c h : Fin n -> R) (α β : Fin n -> nat)
  : Rabs (mbinom c h α β) = mbinom (fun i => Rabs (c i)) (fun i => Rabs (h i)) α β.
Proof.
  unfold mbinom. rewrite !Rabs_mult, !mpow_abs, (Rabs_right _ (mchoose_nonneg α β)).
  reflexivity.
Qed.

Lemma sum_fin_plus_R `{ua : Univalence} (n : nat) (x z : Fin n -> R)
  : sum_fin n (fun i => x i + z i) = sum_fin n x + sum_fin n z.
Proof.
  induction n as [| n IH].
  - change (0 = 0 + 0). cring_paths.
  - change (sum_fin n (fun i => x (inl i) + z (inl i)) + (x (inr tt) + z (inr tt))
            = sum_fin n (fun i => x (inl i)) + x (inr tt)
              + (sum_fin n (fun i => z (inl i)) + z (inr tt))).
    rewrite IH. cring_paths.
Qed.

Section Recentre.

  (** * 2. Convergence and the bound *)

  Lemma rterm_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (a : (Fin n -> nat) -> R) (c : Fin n -> R)
      (y : Fin n -> R) (hy : forall i, 0 ≤ y i) (β : Fin n -> nat) (d : nat)
    : Rabs (rterm a c β d) * mpow y β
      ≤ mhom (fun α => Rabs (a α)) d (fun i => Rabs (Rabs (c i) + y i)).
  Proof.
    pose proof (mpow_nonneg y β hy) as P0.
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ P0 (msum_abs_le _ _ _)) _).
    rewrite Rmult_comm, <- msum_scal. apply msum_le; intros α.
    assert (e : mpow y β * Rabs (a α * mchoose α β * mpow c (fun i => (α i - β i)%nat))
                = Rabs (a α) * mbinom (fun i => Rabs (c i)) y α β).
    { unfold mbinom. rewrite !Rabs_mult, mpow_abs, (Rabs_right _ (mchoose_nonneg α β)).
      cring_paths. }
    rewrite e. apply Rmult_le_compat_l; [apply Rabs_pos |].
    refine (Rle_trans _ _ _ (mbinom_le _ _ (fun i => Rabs_pos _) hy α β) _).
    apply Rle_of_path, mpow_ext; intros i.
    symmetry. exact (Rabs_right _ (Rplus_le_0_compat _ _ (Rabs_pos _) (hy i))).
  Qed.

  (** H1's bound, at any [y]. *)
  Theorem mps_recentre_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (a : (Fin n -> nat) -> R) (r M : R) (hr : 0 < r)
      (hM : forall α, Rabs (a α) * pow r (mdeg α) ≤ M) (c : Fin n -> R)
      (y : Fin n -> R) (hy : forall i, 0 ≤ y i)
    (hyr : sum_fin n (fun i => Rabs (Rabs (c i) + y i)) < r)
    (b : (Fin n -> nat) -> R) (hb : mps_recentre a c b) (β : Fin n -> nat)
    : Rabs (b β) * mpow y β
      ≤ M * / (1 - sum_fin n (fun i => Rabs (Rabs (c i) + y i)) / r).
  Proof.
    destruct (mps_abs_cv a r M hr hM (fun i => Rabs (c i) + y i) hyr) as [S [hS le]].
    refine (Rle_trans _ S _ _ le). rewrite Rmult_comm.
    refine (Un_cv_le (fun m => mpow y β * Rabs (sum_f_R0 (rterm a c β) m)) _ _ _
              (CV_scal _ _ _ (cv_cvabs _ _ (hb β))) hS (fun m => _)).
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (mpow_nonneg y β hy)
                                (sum_f_R0_abs_le _ _)) _).
    rewrite <- sum_f_R0_scal. apply sum_Rle; intros d _.
    rewrite Rmult_comm. exact (rterm_abs_le a c y hy β d).
  Qed.

  (** The series of each recentred coefficient converges. *)
  Lemma rterm_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (a : (Fin n -> nat) -> R) (r M : R) (hr : 0 < r)
      (hM : forall α, Rabs (a α) * pow r (mdeg α) ≤ M) (c : Fin n -> R)
      (hc : sum_fin n (fun i => Rabs (c i)) < r) (β : Fin n -> nat)
    : {B : R & infinite_sum (fun d => rterm a c β d) B}.
  Proof.
    set (κ := sum_fin n (fun i => Rabs (c i))) in *.
    set (N1 := sum_fin n (fun _ : Fin n => 1)).
    assert (N0 : 0 ≤ N1) by (apply sum_fin_nonneg_R; intros; exact (Rlt_le_incl _ _ Rlt_0_1)).
    assert (N1n : N1 + 1 <> 0) by (intros e; linarith).
    set (s := (r - κ) / (2 * (N1 + 1))).
    assert (s0 : 0 < s).
    { unfold s. apply Rdiv_pos; [linarith | linarith]. }
    assert (sN : 2 * (s * N1) + 2 * s = r - κ)
      by (unfold s; cfield_paths; split; [intros e; pose proof Rlt_0_2; linarith | exact N1n]).
    assert (hyr : sum_fin n (fun i => Rabs (Rabs (c i) + s)) < r).
    { rewrite (sum_fin_ext n _ (fun i => Rabs (c i) + s * 1)).
      - rewrite sum_fin_plus_R, sum_fin_scal_R. change (κ + s * N1 < r).
        linarith.
      - intros i. rewrite (Rabs_right _ (Rplus_le_0_compat _ _ (Rabs_pos _) (Rlt_le_incl _ _ s0))).
        cring_paths. }
    destruct (mps_abs_cv a r M hr hM (fun i => Rabs (c i) + s) hyr) as [S [hS _]].
    pose (P := mpow (fun _ : Fin n => s) β).
    assert (P0 : 0 < P) by (unfold P; rewrite mpow_const; exact (pow_lt _ _ s0)).
    assert (Pn : P <> 0) by (intros e; rewrite e in P0; linarith).
    refine (sum_cv_compare _ (fun d => / P * mhom (fun α => Rabs (a α)) d
                                          (fun i => Rabs (Rabs (c i) + s))) (fun d => _) (/ P * S)
              (infinite_sum_scal _ _ _ hS)).
    pose proof (rterm_abs_le a c (fun _ => s) (fun _ => Rlt_le_incl _ _ s0) β d) as B.
    fold P in B.
    assert (e : Rabs (rterm a c β d) = / P * (Rabs (rterm a c β d) * P))
      by (cfield_paths; exact Pn).
    rewrite e. exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ P0)) B).
  Qed.

  Theorem mps_recentre_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (a : (Fin n -> nat) -> R) (r M : R) (hr : 0 < r)
      (hM : forall α, Rabs (a α) * pow r (mdeg α) ≤ M) (c : Fin n -> R)
      (hc : sum_fin n (fun i => Rabs (c i)) < r)
    : {b : (Fin n -> nat) -> R & mps_recentre a c b}.
  Proof. exact ((fun β => pr1 (rterm_cv a r M hr hM c hc β)); fun β => pr2 (rterm_cv a r M hr hM c hc β)). Qed.

End Recentre.

(** * 3. The sum *)

(** H1's equality: at [c + h], the series of [a] sums to the sum of the
    series of [b] at [h]. *)
Theorem mps_recentre_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (a : (Fin n -> nat) -> R) (r M : R) (hr : 0 < r)
  (hM : forall α, Rabs (a α) * pow r (mdeg α) ≤ M) (c h : Fin n -> R)
  (hh : sum_fin n (fun i => Rabs (Rabs (c i) + Rabs (h i))) < r)
  (b : (Fin n -> nat) -> R) (hb : mps_recentre a c b)
  (L : R) (hL : mps_sum a (fun i => c i + h i) L)
  : mps_sum b h L.
Proof.
  pose (T := fun d e => msum n d (fun α => a α * msum n e (mbinom c h α))).
  assert (hT : forall d e, (d < e)%nat -> T d e = 0).
  { intros d e l. refine (_ @ msum_zero n d). apply msum_ext; intros α hα.
    rewrite (msum_mbinom_high c h α e (transport (fun t => (t < e)%nat) hα^ l)). cring_paths. }
  assert (row : forall d, sum_f_R0 (fun e => T d e) d = mhom a d (fun i => c i + h i)).
  { intros d. unfold T. rewrite <- msum_sum. apply msum_ext; intros α hα.
    rewrite sum_f_R0_scal, (mpow_plus_expand n c h α d (transport (fun t => (t <= d)%nat) hα^
                                                          (leq_refl d))).
    reflexivity. }
  assert (absle : forall d, sum_f_R0 (fun e => Rabs (T d e)) d
                            ≤ mhom (fun α => Rabs (a α)) d (fun i => Rabs (Rabs (c i) + Rabs (h i)))).
  { intros d.
    refine (Rle_trans _ (sum_f_R0 (fun e => msum n d (fun α => Rabs (a α)
              * msum n e (mbinom (fun i => Rabs (c i)) (fun i => Rabs (h i)) α))) d) _ _ _).
    - apply sum_Rle; intros e _. refine (Rle_trans _ _ _ (msum_abs_le _ _ _) _).
      apply msum_le; intros α. rewrite Rabs_mult. apply Rmult_le_compat_l; [apply Rabs_pos |].
      refine (Rle_trans _ _ _ (msum_abs_le _ _ _) _). apply msum_le; intros β.
      rewrite mbinom_abs. exact (Rle_refl _).
    - rewrite <- msum_sum. unfold mhom. apply Rle_of_path, msum_ext; intros α hα.
      rewrite sum_f_R0_scal, (mpow_plus_expand n _ _ α d (transport (fun t => (t <= d)%nat) hα^
                                                           (leq_refl d))).
      apply ap. apply mpow_ext; intros i. symmetry.
      exact (Rabs_right _ (Rplus_le_0_compat _ _ (Rabs_pos _) (Rabs_pos _))). }
  destruct (mps_abs_cv a r M hr hM (fun i => Rabs (c i) + Rabs (h i)) hh) as [S [hS _]].
  destruct (sum_cv_compare (fun d => sum_f_R0 (fun e => Rabs (T d e)) d) _
              (fun d => Rle_rewrite_l (Rabs_right _ (cond_pos_sum _ _ (fun _ => Rabs_pos _)))^
                          (absle d)) S hS) as [K hK].
  assert (col : forall e, infinite_sum (fun d => T d e) (mhom b e h)).
  { intros e.
    refine (infinite_sum_ext (fun d => msum n e (fun β => rterm a c β d * mpow h β)) _ _
              (fun d => _) (infinite_sum_msum n e _ _ (fun β => _))).
    - unfold T. symmetry.
      transitivity (msum n d (fun α => msum n e (fun β =>
                      a α * mchoose α β * mpow c (fun i => (α i - β i)%nat) * mpow h β))).
      + apply msum_ext; intros α _. rewrite <- msum_scal. apply msum_ext; intros β _.
        unfold mbinom. cring_paths.
      + rewrite msum_msum. apply msum_ext; intros β _. unfold rterm.
        rewrite Rmult_comm, <- msum_scal. apply msum_ext; intros; cring_paths.
    - refine (infinite_sum_ext _ _ _ (fun d => Rmult_comm _ _)
                (transport (infinite_sum _) (Rmult_comm _ _) (infinite_sum_scal _ _ _ (hb β)))). }
  exact (tri_series_swap T hT K hK _ col L (infinite_sum_ext _ _ _ (fun d => (row d)^) hL)).
Qed.
