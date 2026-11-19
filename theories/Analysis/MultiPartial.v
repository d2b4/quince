(** The termwise partial derivative of a power series in several
    variables is its partial derivative. If [|a_α| r^|α| ≤ M] for every
    [α], then for [0 < ρ < r] the family [∂_i a] of [MultiDeriv.v] has
    [|(∂_i a)_α| ρ^|α| ≤ M / (r - ρ)] ([mps_deriv_coef_bound]): its
    coefficient is at most [(|α| + 1) M / r^(|α|+1)], and
    [(m + 1) q^m ≤ 1 / (1 - q)]. So [∂_i a] converges on the same
    diamond [|x_1| + ... + |x_n| < r], and if [f] and [g] are the sums
    of [a] and of [∂_i a] there, then [g x] is the [i]-th partial
    derivative of [f] at [x] ([mps_partial]): on the segment
    [t ∈ [-δ, δ]] of the coordinate line through [x], the partial sums
    of the derivatives converge uniformly by the Weierstrass M-test,
    and [derivable_pt_lim_cvu] (under [ExcludedMiddle]) passes the
    derivative to the limit.

    Original, following Lebl, Tasty Bits of Several Complex Variables,
    version 4.4, Exercise 1.2.1 and the paragraph before it, p. 21 (the
    term-by-term derivative converges as the series does, then the
    derivative of a uniform limit), Gantumur, MATH 580 Lecture Notes 2
    (2011), Theorem 5, p. 3 (one variable), and
    docs/hints/05-analysis.md (Power series (d), form G1, route step 2).
    The bound [M / (r - ρ)] is sharper than the hint's
    [M r / (r - ρ)²].

    Contents:
    1. The coefficients of the derivative
    2. Series with a term [0] in front
    3. The partial derivative of the sum

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow Sum Archimedean.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import FreeModule.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Series AbsoluteSeries GeometricSeries Derivatives
  ChainRule UniformConvergence UniformDerivative PartialIncrement MultiIndex MultiPowerSeries
  MultiMajorant MultiDeriv.
Local Open Scope hierarchy_scope.

(** * 1. The coefficients of the derivative *)

Lemma mps_deriv_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (i : Fin n) (a : (Fin n -> nat) -> R) (B : nat -> R)
  (hB0 : forall m, 0 ≤ B m) (hB : forall β, Rabs (a β) ≤ B (mdeg β)) (α : Fin n -> nat)
  : Rabs (mps_deriv n i a α) ≤ INR (S (mdeg α)) * B (S (mdeg α)).
Proof.
  revert i a B hB0 hB α; induction n as [| n IH]; intros i a B hB0 hB α; [destruct i |].
  destruct i as [i' | []].
  - change (Rabs (mps_deriv n i' (fun β => a (fin_snoc β (α (inr tt)))) (fun j => α (inl j)))
            ≤ INR (S (mdeg (fun j => α (inl j)) + α (inr tt)))
              * B (S (mdeg (fun j => α (inl j)) + α (inr tt)))).
    refine (Rle_trans _ _ _ (IH i' _ (fun m => B (m + α (inr tt))%nat) (fun m => hB0 _)
                               (fun β => hB _) _) _).
    change (INR (S (mdeg (fun j => α (inl j)))) * B (S (mdeg (fun j => α (inl j))) + α (inr tt))%nat
            ≤ INR (S (mdeg (fun j => α (inl j)) + α (inr tt)))
              * B (S (mdeg (fun j => α (inl j))) + α (inr tt))%nat).
    apply Rmult_le_compat_r; [apply hB0 |].
    change (1 + INR (mdeg (fun j => α (inl j)))
            ≤ 1 + INR (mdeg (fun j => α (inl j)) + α (inr tt))%nat).
    rewrite INR_add. pose proof (INR_nonneg (α (inr tt))). linarith.
  - change (Rabs (INR (S (α (inr tt))) * a (fin_snoc (fun j => α (inl j)) (S (α (inr tt)))))
            ≤ INR (S (mdeg (fun j => α (inl j)) + α (inr tt)))
              * B (S (mdeg (fun j => α (inl j)) + α (inr tt)))).
    rewrite Rabs_mult, (Rabs_right _ (INR_nonneg _)).
    pose proof (hB (fin_snoc (fun j => α (inl j)) (S (α (inr tt))))) as h.
    rewrite mdeg_snoc, nat_add_succ_r in h.
    refine (Rle_trans _ (INR (S (α (inr tt))) * B (S (mdeg (fun j => α (inl j)) + α (inr tt))))
              _ _ _).
    + apply Rmult_le_compat_l; [apply INR_nonneg | exact h].
    + apply Rmult_le_compat_r; [apply hB0 |].
      change (1 + INR (α (inr tt)) ≤ 1 + INR (mdeg (fun j => α (inl j)) + α (inr tt))%nat).
      rewrite INR_add. pose proof (INR_nonneg (mdeg (fun j => α (inl j)))). linarith.
Qed.

Lemma INR_S_pow_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (q : R) (h0 : 0 ≤ q) (h1 : q < 1) (m : nat)
  : INR (S m) * pow q m ≤ / (1 - q).
Proof.
  assert (hq : Rabs q < 1) by (rewrite (Rabs_right _ h0); exact h1).
  refine (Rle_trans _ (sum_f_R0 (fun k => pow q k) m) _ _ _).
  - rewrite Rmult_comm, <- sum_cte. apply sum_Rle; intros k hk.
    apply pow_le_pow_le_one; [exact h0 | apply Rlt_le_incl, h1 | exact hk].
  - exact (sum_range_le_lim _ (fun k => pow_le q k h0) _ (GP_infinite q hq) (S m)).
Qed.

Lemma bound_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (a : (Fin n -> nat) -> R) (r M : R) (hr : 0 < r)
  (hM : forall α, Rabs (a α) * pow r (mdeg α) ≤ M)
  : 0 ≤ M.
Proof.
  pose proof (hM (fun _ => 0%nat)) as h. pose proof (Rabs_pos (a (fun _ => 0%nat))) as X.
  pose proof (pow_le r (mdeg (fun _ : Fin n => 0%nat)) (Rlt_le_incl _ _ hr)) as X0.
  pose proof (Rmult_le_pos _ _ X X0). linarith.
Qed.

Theorem mps_deriv_coef_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (a : (Fin n -> nat) -> R) (r M rho : R)
  (hrho : 0 < rho) (hrr : rho < r) (hM : forall α, Rabs (a α) * pow r (mdeg α) ≤ M)
  (i : Fin n) (α : Fin n -> nat)
  : Rabs (mps_deriv n i a α) * pow rho (mdeg α) ≤ M / (r - rho).
Proof.
  assert (hr : 0 < r) by linarith.
  assert (rn : r <> 0) by (intros e; rewrite e in hr; linarith).
  assert (rrn : r - rho <> 0) by (intros e; linarith).
  pose proof (bound_nonneg a r M hr hM) as M0.
  assert (hB : forall β, Rabs (a β) ≤ M / pow r (mdeg β)).
  { intros β. pose proof (pow_lt r (mdeg β) hr) as P.
    assert (pn : pow r (mdeg β) <> 0) by (intros e; rewrite e in P; linarith).
    assert (e : Rabs (a β) = (Rabs (a β) * pow r (mdeg β)) / pow r (mdeg β)).
    { cfield_paths. exact pn. }
    rewrite e. apply Rmult_le_compat_r; [apply Rlt_le_incl, Rinv_pos, P | apply hM]. }
  assert (hB0 : forall m, 0 ≤ M / pow r m).
  { intros m. apply Rmult_le_pos; [exact M0 | apply Rlt_le_incl, Rinv_pos, pow_lt, hr]. }
  pose proof (mps_deriv_bound n i a (fun m => M / pow r m) hB0 hB α) as P.
  set (m := mdeg α) in *.
  refine (Rle_trans _ (INR (S m) * (M / pow r (S m)) * pow rho m) _ _ _).
  { apply Rmult_le_compat_r; [apply pow_le, Rlt_le_incl, hrho | exact P]. }
  assert (q0 : 0 ≤ rho / r) by (apply Rmult_le_pos; [apply Rlt_le_incl, hrho | apply Rlt_le_incl, Rinv_pos, hr]).
  assert (q1 : rho / r < 1).
  { assert (e : rho / r = 1 - (r - rho) * / r) by (cfield_paths; exact rn).
    rewrite e. pose proof (Rmult_lt_0_compat _ _ (Rlt_minus_pos _ _ hrr) (Rinv_pos _ hr)). linarith. }
  assert (pn : pow r m <> 0) by (intros e; pose proof (pow_lt r m hr) as X; rewrite e in X; linarith).
  assert (e1 : INR (S m) * (M / pow r (S m)) * pow rho m = M / r * (INR (S m) * pow (rho / r) m)).
  { rewrite pow_S. change (rho / r) with (rho * / r). rewrite pow_mult_distrib.
    rewrite <- (Rmult_1_l (pow (/ r) m)).
    assert (e2 : pow (/ r) m = / pow r m).
    { assert (e3 : pow r m * pow (/ r) m = 1).
      { rewrite <- pow_mult_distrib. assert (e4 : r * / r = 1) by (cfield_paths; exact rn).
        rewrite e4. apply pow_1_l. }
      transitivity (/ pow r m * (pow r m * pow (/ r) m)); [cfield_paths; exact pn | rewrite e3; cring_paths]. }
    rewrite Rmult_1_l, e2. cfield_paths. exact (rn, pn). }
  rewrite e1.
  refine (Rle_trans _ (M / r * / (1 - rho / r)) _ _ _).
  - apply Rmult_le_compat_l; [apply Rmult_le_pos; [exact M0 | apply Rlt_le_incl, Rinv_pos, hr] |].
    exact (INR_S_pow_le _ q0 q1 m).
  - assert (e5 : M / r * / (1 - rho / r) = M / (r - rho)).
    { assert (qn : 1 - rho / r <> 0) by (intros e; linarith).
      cfield_paths. exact (rn, (qn, rrn)). }
    rewrite e5. exact (Rle_refl _).
Qed.

(** * 2. Series with a term [0] in front *)

(** A series with a term [0] put in front has the same sum. *)
Lemma infinite_sum_cons0 `{lem : ExcludedMiddle} `{ua : Univalence}
    (h : nat -> R) (l : R) (hl : infinite_sum h l)
  : infinite_sum (fun d => match d with O => 0 | S m => h m end) l.
Proof.
  apply Un_cv_unshift_S. refine (Un_cv_ext (fun N => sum_f_R0 h N) _ _ _ hl).
  intros N. rewrite (decomp_sum _ (S N) _). cbn [nat_pred].
  change (sum_f_R0 h N = 0 + sum_f_R0 h N). cring_paths.
Qed.

(** * 3. The partial derivative of the sum *)

Section Partial.

  Context `{Funext}.

  Theorem mps_partial `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (a : (Fin n -> nat) -> R) (r M : R) (hr : 0 < r)
    (hM : forall α, Rabs (a α) * pow r (mdeg α) ≤ M) (i : Fin n)
    (f g : fvec (R := R) n -> R)
    (hf : forall x, sum_fin n (fun j => Rabs (x j)) < r -> mps_sum a x (f x))
    (hg : forall x, sum_fin n (fun j => Rabs (x j)) < r -> mps_sum (mps_deriv n i a) x (g x))
    (x : fvec n) (hx : sum_fin n (fun j => Rabs (x j)) < r)
    : rpartial f x i (g x).
  Proof.
    pose proof (sum_fin_nonneg_R n (fun j => Rabs (x j)) (fun j => Rabs_pos _)) as s0.
    set (sigma := sum_fin n (fun j => Rabs (x j))) in *.
    set (delta := (r - sigma) / (1 + 1 + 1)).
    assert (d0 : 0 < delta).
    { unfold delta. apply Rmult_lt_0_compat; [linarith | apply Rinv_pos; linarith]. }
    assert (ed : r = sigma + (1 + 1 + 1) * delta).
    { unfold delta. cfield_paths. intros e. linarith. }
    set (rho := sigma + (1 + 1) * delta).
    assert (rho0 : 0 < rho) by (unfold rho; linarith).
    assert (rhor : rho < r) by (unfold rho; linarith).
    set (K := M / (r - rho)).
    pose proof (mps_deriv_coef_bound a r M rho rho0 rhor hM i) as hD.
    set (q := (sigma + delta) / rho).
    assert (q0 : 0 ≤ q).
    { apply Rmult_le_pos; [linarith | apply Rlt_le_incl, Rinv_pos, rho0]. }
    assert (q1 : q < 1).
    { assert (rn : rho <> 0) by (intros e; linarith).
      assert (e : q = 1 - delta * / rho) by (unfold q, rho; cfield_paths; exact rn).
      rewrite e. pose proof (Rmult_lt_0_compat _ _ d0 (Rinv_pos _ rho0)). linarith. }
    assert (hline : forall t, - delta ≤ t -> t ≤ delta ->
                    sum_fin n (fun j => Rabs (mline x i t j)) ≤ sigma + delta).
    { intros t h1 h2. pose proof (sum_fin_abs_mline n x i t) as X. fold sigma in X.
      pose proof (Rabs_le t delta h1 h2). refine (Rle_trans _ _ _ X _). change (sigma + Rabs t ≤ sigma + delta). linarith. }
    pose (Dd := fun d t => match d with O => 0 | S m => mhom (mps_deriv n i a) m (mline x i t) end).
    assert (cv : derivable_pt_lim (fun t => f (mline x i t)) 0 (g (mline x i 0))).
    { refine (derivable_pt_lim_cvu
                (fun N t => sum_f_R0 (fun d => mhom a d (mline x i t)) N)
                (fun N t => sum_f_R0 (fun d => Dd d t) N)
                (fun t => f (mline x i t)) (fun t => g (mline x i t)) (- delta) delta
                _ _ _ 0 _ _).
      - intros N y h1 h2. apply (derivable_pt_lim_sum (fun d t => mhom a d (mline x i t)) Dd).
        intros [| m].
        + refine (derivable_pt_lim_ext (fun _ => mhom a 0 x) _ _ _ _ (derivable_pt_lim_const _ _)).
          intros t. apply mhom_deg0.
        + apply derivable_unshift.
          refine (derivable_pt_lim_ext (fun s => mhom a (S m) (mline (mline x i y) i s)) _ _ _ _
                    (mhom_deriv n i a m (mline x i y))).
          intros s. apply mhom_ext_x. intros j. unfold mline. cring_paths.
      - intros y h1 h2. apply hf. pose proof (hline y h1 h2). linarith.
      - assert (K0 : 0 ≤ K).
        { unfold K. apply Rmult_le_pos;
            [exact (bound_nonneg a r M hr hM) | apply Rlt_le_incl, Rinv_pos; linarith]. }
        assert (hq : Rabs q < 1) by (rewrite (Rabs_right _ q0); exact q1).
        refine (weierstrass_m Dd (fun d => match d with O => 0 | S m => K * pow q m end)
                  (- delta) delta (K * / (1 - q))
                  (infinite_sum_cons0 (fun m => K * pow q m) _
                     (infinite_sum_scal K _ _ (GP_infinite q hq))) _ _ _).
        { intros [| m] y h1 h2.
          { change (Rabs 0 ≤ 0). rewrite Rabs_R0. exact (Rle_refl _). }
          change (Rabs (mhom (mps_deriv n i a) m (mline x i y)) ≤ K * pow q m).
          refine (Rle_trans _ _ _ (mhom_abs_le _ m _) _).
          refine (Rle_trans _ _ _
                    (mhom_abs_bound (mps_deriv n i a) rho K rho0 hD m (mline x i y)) _).
          apply Rmult_le_compat_l; [exact K0 |]. apply pow_incr.
          { apply Rmult_le_pos; [apply sum_fin_nonneg_R; intros; apply Rabs_pos
                                | apply Rlt_le_incl, Rinv_pos, rho0]. }
          apply Rmult_le_compat_r; [apply Rlt_le_incl, Rinv_pos, rho0 | exact (hline y h1 h2)]. }
        { intros y h1 h2. apply infinite_sum_cons0. apply hg.
          refine (Rle_lt_trans _ _ _ (hline y h1 h2) _). linarith. }
      - linarith.
      - exact d0. }
    assert (e : mline x i 0 = x).
    { apply path_forall; intros j. unfold mline. apply plus_zero_mult_l. }
    rewrite e in cv. exact cv.
  Qed.

End Partial.
