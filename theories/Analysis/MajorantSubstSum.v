(** The sum of a substituted power series in one variable. If [Σ c_n tⁿ] converges
    absolutely to [u], then [Σ_n (c^k)_n tⁿ = u^k], by Mertens' theorem and induction on
    [k] ([ps_power_sum]). Let [A ≫ a] and [C ≫ c] with [C 0 = 0], let [Σ C_n yⁿ = ρ] with
    [y ≥ 0], let [Σ A_k ρ^k] converge to [S_A], and let [|t| ≤ θ y] with [0 ≤ θ < 1]. Then
    [Σ c_n tⁿ] converges absolutely, to some [u] with [|u| ≤ ρ] ([ps_subst_inner_cv],
    [ps_subst_inner_le]), [Σ a_k u^k] converges ([ps_subst_outer_cv]), and the series of
    [ps_subst a c] at [t] converges to [Σ a_k u^k] ([ps_subst_sum]). The proof: the partial
    sum up to [D] of the substituted series is [Σ_(k ≤ D) a_k Σ_(n ≤ D) (c^k)_n tⁿ], since
    [(c^k)_n = 0] for [n < k], and it differs from [Σ_(k ≤ D) a_k u^k] by at most
    [θ^(D+1) S_A].

    Original, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), p. 5, where the fact that a convergent series composed with
    [f] gives the series of [f (u)] is used without a statement.

    Contents:
    1. Powers of a convergent series
    2. The sum of a substituted series

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import LimitAlgebra.
From Quince.Analysis Require Import LimitOrder.
From Quince.Analysis Require Import PowLimit.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import AbsoluteSeries.
From Quince.Analysis Require Import CauchyProduct.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiSumExchange.
From Quince.Analysis Require Import TriSeries.
From Quince.Analysis Require Import Majorant.
From Quince.Analysis Require Import MajorantSubst.
From Quince.Analysis Require Import MajorantBound.

Local Open Scope hierarchy_scope.

(** * 1. Powers of a convergent series *)

(** [Σ_n (c^k)_n tⁿ = u^k] when [Σ c_n tⁿ] converges absolutely to [u]. *)
Theorem ps_power_sum `{lem : ExcludedMiddle} `{ua : Univalence} (c : nat -> R) (t u s : R)
    (hc : infinite_sum (fun n => c n * pow t n) u)
    (habs : infinite_sum (fun n => Rabs (c n * pow t n)) s)
  : forall k, infinite_sum (fun n => ps_power c k n * pow t n) (pow u k).
Proof.
  intros k. induction k as [|k IH].
  - rewrite pow_0. refine (Un_cv_ext (fun _ => 1) _ 1 (fun N => _) (Un_cv_const 1)).
    exact (ps_partial_power_0 c t N)^.
  - rewrite pow_S.
    refine (infinite_sum_ext _ _ _ (fun n => _) (cauchy_product _ _ s u (pow u k) habs hc IH)).
    exact (cauchy_coef_pow c (ps_power c k) t n).
Qed.

(** * 2. The sum of a substituted series *)

Section Substitution.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}
      (a A : nat -> R) (hA : ps_majorises A a) (c C : nat -> R) (hC : ps_majorises C c)
    (hC0 : C O = 0) (y : R) (hy : 0 ≤ y) (θ : R) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (ρ : R) (hρ : infinite_sum (fun n => C n * pow y n) ρ)
    (SA : R) (hSA : infinite_sum (fun k => A k * pow ρ k) SA)
    (t : R) (ht : Rabs t ≤ θ * y).

  Let hθ1' : θ ≤ 1 := Rlt_le_incl _ _ hθ1.

  Let C_nonneg (n : nat) : 0 ≤ C n := ps_majorises_nonneg C c hC n.

  Let c0 : c O = 0.
  Proof.
    apply Rabs_eq_0. apply Rle_antisym; [| exact (Rabs_pos _)].
    rewrite <- hC0. exact (hC O).
  Qed.

  Let ρ_nonneg : 0 ≤ ρ.
  Proof.
    refine (Un_cv_le (fun _ => 0) _ 0 ρ (Un_cv_const 0) hρ (fun N => _)).
    exact (cond_pos_sum _ N (fun n => Rmult_le_pos _ _ (C_nonneg n) (pow_le y n hy))).
  Qed.

  Lemma ps_theta_le (d D : nat -> R) (h : ps_majorises D d) (n : nat)
    : Rabs (d n * pow t n) ≤ pow θ n * (D n * pow y n).
  Proof.
    rewrite Rabs_mult, pow_abs.
    refine (Rle_trans _ (D n * pow (θ * y) n) _ _ _).
    - refine (Rle_trans _ (D n * pow (Rabs t) n) _ _ _).
      + exact (Rmult_le_compat_r _ _ _ (pow_le _ n (Rabs_pos t)) (h n)).
      + exact (Rmult_le_compat_l _ _ _ (ps_majorises_nonneg D d h n)
                 (pow_incr _ _ n (Rabs_pos t) ht)).
    - rewrite pow_mult_distrib. apply Rle_of_path. cring_paths.
  Qed.

  Let theta_le_1 (d D : nat -> R) (h : ps_majorises D d) (n : nat)
    : Rabs (d n * pow t n) ≤ D n * pow y n.
  Proof.
    refine (Rle_trans _ _ _ (ps_theta_le d D h n) _).
    pose proof (Rmult_le_compat_r _ _ _
                  (Rmult_le_pos _ _ (ps_majorises_nonneg D d h n) (pow_le y n hy))
                  (pow_le_one θ n hθ0 hθ1')) as q.
    assert (e : 1 * (D n * pow y n) = D n * pow y n) by cring_paths.
    rewrite e in q. exact q.
  Qed.

  Lemma ps_subst_inner_abs_cv : {s : R & infinite_sum (fun n => Rabs (c n * pow t n)) s}.
  Proof.
    refine (sum_cv_compare _ (fun n => C n * pow y n) (fun n => _) ρ hρ).
    rewrite (Rabs_right _ (Rabs_pos _)). exact (theta_le_1 c C hC n).
  Qed.

  Lemma ps_subst_inner_cv : {u : R & infinite_sum (fun n => c n * pow t n) u}.
  Proof.
    destruct ps_subst_inner_abs_cv as [s hs].
    exact (sum_cv_compare _ _ (fun n => Rle_refl _) s hs).
  Qed.

  Context (u : R) (hu : infinite_sum (fun n => c n * pow t n) u).

  Lemma ps_subst_inner_le : Rabs u ≤ ρ.
  Proof.
    refine (Un_cv_le _ _ _ _ (cv_cvabs _ _ hu) hρ (fun N => _)).
    refine (Rle_trans _ _ _ (sum_f_R0_abs_le _ _) _).
    apply sum_Rle. intros n _. exact (theta_le_1 c C hC n).
  Qed.

  Lemma ps_subst_outer_cv : {L : R & infinite_sum (fun k => a k * pow u k) L}.
  Proof.
    destruct (ps_majorises_cv A a hA ρ SA u ps_subst_inner_le hSA) as [L [hL _]].
    exact (L; hL).
  Qed.

  (** The partial sums of the substituted series. *)
  Lemma ps_subst_partial (D : nat)
    : sum_f_R0 (fun n => ps_subst a c n * pow t n) D
      = sum_f_R0 (fun k => a k * sum_f_R0 (fun n => ps_power c k n * pow t n) D) D.
  Proof.
    transitivity (sum_f_R0 (fun n => sum_f_R0 (fun k => a k * ps_power c k n * pow t n) D) D).
    - apply sum_eq. intros n hn. unfold ps_subst. rewrite Rmult_comm, scal_sum.
      symmetry. apply (sum_f_R0_extend _ n D hn). intros k hk.
      rewrite (ps_power_low c c0 k n hk). cring_paths.
    - rewrite sum_square_swap. apply sum_eq. intros k _.
      rewrite <- sum_f_R0_scal. apply sum_eq. intros n _. cring_paths.
  Qed.

  (** [|S_D − T_D| ≤ θ^(D+1) S_A]. *)
  Lemma ps_subst_partial_diff (D : nat)
    : Rabs (sum_f_R0 (fun n => ps_subst a c n * pow t n) D
            - sum_f_R0 (fun k => a k * pow u k) D)
      ≤ pow θ (S D) * SA.
  Proof.
    destruct ps_subst_inner_abs_cv as [s hs].
    assert (hρabs : infinite_sum (fun n => Rabs (C n * pow y n)) ρ).
    { refine (infinite_sum_ext _ _ _ (fun n => _) hρ).
      exact (Rabs_right _ (Rmult_le_pos _ _ (C_nonneg n) (pow_le y n hy)))^. }
    rewrite ps_subst_partial, <- minus_sum.
    refine (Rle_trans _ _ _ (sum_f_R0_abs_le _ _) _).
    refine (Rle_trans _ (sum_f_R0 (fun k => pow θ (S D) * (A k * pow ρ k)) D) _ _ _).
    - apply sum_Rle. intros k _.
      pose proof (ps_power_sum c t u s hu hs k) as hP.
      pose proof (ps_power_sum C y ρ ρ hρ hρabs k) as hQ.
      pose proof (infinite_sum_tail_theta _ _ _ _ θ hθ0 hθ1' hP hQ
                    (fun n => Rmult_le_pos _ _ (ps_power_nonneg C C_nonneg k n) (pow_le y n hy))
                    (ps_theta_le _ _ (ps_power_majorises C c hC k)) D) as T.
      rewrite Rabs_minus_sym in T.
      assert (e1 : a k * sum_f_R0 (fun n => ps_power c k n * pow t n) D - a k * pow u k
                   = a k * (sum_f_R0 (fun n => ps_power c k n * pow t n) D - pow u k))
        by cring_paths.
      rewrite e1, Rabs_mult.
      refine (Rle_trans _ (A k * (pow θ (S D) * pow ρ k)) _ _ _).
      + refine (Rle_trans _ (Rabs (a k) * (pow θ (S D) * pow ρ k)) _ _ _).
        * exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) T).
        * apply Rmult_le_compat_r; [| exact (hA k)].
          exact (Rmult_le_pos _ _ (pow_le θ _ hθ0) (pow_le ρ k ρ_nonneg)).
      + apply Rle_of_path. cring_paths.
    - rewrite sum_f_R0_scal. apply Rmult_le_compat_l; [exact (pow_le θ _ hθ0) |].
      refine (sum_range_le_lim _ (fun k => _) SA hSA (S D)).
      exact (Rmult_le_pos _ _ (ps_majorises_nonneg _ _ hA k) (pow_le ρ k ρ_nonneg)).
  Qed.

  (** The series of [ps_subst a c] at [t] sums to [Σ_k a_k u^k]. *)
  Theorem ps_subst_sum (L : R) (hL : infinite_sum (fun k => a k * pow u k) L)
    : infinite_sum (fun n => ps_subst a c n * pow t n) L.
  Proof.
    assert (habs : Rabs θ < 1) by (rewrite (Rabs_right _ hθ0); exact hθ1).
    pose proof (CV_scal SA _ _ (Un_cv_shift_S _ _ (pow_lt_1_zero θ habs))) as Z.
    refine (Un_cv_squeeze (fun D => sum_f_R0 (fun k => a k * pow u k) D - SA * pow θ (S D)) _
              (fun D => sum_f_R0 (fun k => a k * pow u k) D + SA * pow θ (S D)) L
              (transport (Un_cv _) _ (CV_minus _ _ _ _ hL Z))
              (transport (Un_cv _) _ (CV_plus _ _ _ _ hL Z)) (fun D => _) (fun D => _));
      [cring_paths | cring_paths | |];
      pose proof (ps_subst_partial_diff D) as h;
      pose proof (Rle_abs (sum_f_R0 (fun n => ps_subst a c n * pow t n) D
                           - sum_f_R0 (fun k => a k * pow u k) D)) as h1;
      pose proof (Rle_abs (- (sum_f_R0 (fun n => ps_subst a c n * pow t n) D
                              - sum_f_R0 (fun k => a k * pow u k) D))) as h2;
      rewrite Rabs_Ropp in h2; linarith.
  Qed.

End Substitution.
