(** The sum of a composite power series in several variables. Let [a]
    be a family in [N] variables and [g_1, …, g_N] families in [n]
    variables, with majorants [A ≫ a] and [G_i ≫ g_i] where each [G_i]
    has no constant term. Let [y_j ≥ 0], [0 ≤ θ < 1], let the series of
    [G_i] sum to [ρ_i] at [y] and the series of [A] converge at
    [ρ = (ρ_1, …, ρ_N)]. Then at every [x] with [|x_j| ≤ θ y_j]:
    - the series of each [g_i] converges absolutely, to some [u_i] with
      [|u_i| ≤ θ ρ_i] ([mps_subst_inner_cv], [mps_subst_inner_le]);
    - the series of [a] converges at [u] ([mps_subst_outer_cv]);
    - the series of the composite family [a ∘ g] of [MultiSubst.v]
      converges at [x] to the sum of the series of [a] at [u]
      ([mps_subst_sum]).
    With [y = (s, …, s)], the composite family is bounded at radius
    [θ s] ([MultiSubstBound.v]).

    The proof is route step 5 of the hint: the partial sum of [a ∘ g]
    up to degree [D] is [Σ_(|β| ≤ D) a_β Σ_(d ≤ D) (g^β)_d(x)], which
    differs from [Σ_(|β| ≤ D) a_β u^β] by at most
    [θ^(D+1) Σ_e (A)_e(ρ)], since [(g^β)_d(x)] is at most [θ^d] times
    [(G^β)_d(y)], whose series sums to [ρ^β].

    Original, written in docs/hints/05-analysis.md, Power series (d),
    form G3, route step 5 and lemma 8 ([mps_subst_sum]); T. Gantumur, MATH 580 Lecture
    Notes 2: The Cauchy-Kovalevskaya theorem (2011), pp. 5 and 7, uses
    it without a statement.

    Contents:
    1. The inner series
    2. The sum of the composite

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)


From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow Sum.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Analysis Require Import Sequences Series LimitAlgebra LimitOrder PowLimit
  AbsoluteSeries MultiIndex MultiPowerSeries MultiCauchyProduct MultiMajorant MultiPower
  MultiSubst MultiPowerSum MultiSumExchange.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The inner series *)

Section Substitution.

  Context {N n : nat} (a A : (Fin N -> nat) -> R) (hA : mps_majorises A a)
    (g G : Fin N -> (Fin n -> nat) -> R) (hG : forall i, mps_majorises (G i) (g i))
    (hG0 : forall i δ, (mdeg δ < 1)%nat -> G i δ = 0)
    (y : Fin n -> R) (hy : forall j, 0 ≤ y j) (θ : R) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (ρ : Fin N -> R) (hρ : forall i, mps_sum (G i) y (ρ i))
    (SA : R) (hSA : mps_sum A ρ SA)
    (x : Fin n -> R) (hx : forall j, Rabs (x j) ≤ θ * y j).

  Let hθ1' : θ ≤ 1 := Rlt_le_incl _ _ hθ1.

  Let G_nonneg (i : Fin N) (δ : Fin n -> nat) : 0 ≤ G i δ
    := mps_majorises_nonneg _ _ (hG i) δ.

  Let g_low (i : Fin N) (δ : Fin n -> nat) (h : (mdeg δ < 1)%nat) : g i δ = 0.
  Proof.
    apply Rabs_eq_0, Rle_antisym; [| apply Rabs_pos].
    exact (Rle_rewrite_r (hG0 i δ h) (hG i δ)).
  Qed.

  Let mhom_nonneg (c : (Fin n -> nat) -> R) (hc : forall α, 0 ≤ c α) (d : nat)
    : 0 ≤ mhom c d y.
  Proof.
    apply msum_nonneg; intros α. apply Rmult_le_pos; [exact (hc α) | exact (mpow_nonneg _ _ hy)].
  Qed.

  Let mhom_low (c : (Fin n -> nat) -> R) (hc : forall δ, (mdeg δ < 1)%nat -> c δ = 0)
    (z : Fin n -> R) : mhom c 0 z = 0.
  Proof.
    refine (_ @ msum_zero n 0). apply msum_ext; intros α hα.
    rewrite (hc α (transport (fun t => (t < 1)%nat) hα^ (leq_refl 1))). cring_paths.
  Qed.

  Let ρ_nonneg (i : Fin N) : 0 ≤ ρ i
    := infinite_sum_nonneg _ _ (mhom_nonneg _ (G_nonneg i)) (hρ i).

  (** The degree-[d] part at [x] is at most [θ^d] times the majorant's
      at [y]. *)
  Lemma mhom_theta_le (c C : (Fin n -> nat) -> R) (hc : forall α, Rabs (c α) ≤ C α) (d : nat)
    : mhom (fun α => Rabs (c α)) d (fun j => Rabs (x j)) ≤ pow θ d * mhom C d y.
  Proof.
    rewrite <- mhom_scal_x. apply msum_le; intros α.
    refine (Rle_trans _ (Rabs (c α) * mpow (fun j => θ * y j) α) _ _ _).
    - apply Rmult_le_compat_l; [apply Rabs_pos |].
      apply mpow_le; [intros; apply Rabs_pos | exact hx].
    - apply Rmult_le_compat_r; [| exact (hc α)].
      apply mpow_nonneg; intros j. exact (Rmult_le_pos _ _ hθ0 (hy j)).
  Qed.

  Lemma mps_subst_inner_abs_cv (i : Fin N)
    : {s : R & infinite_sum (fun d => mhom (fun α => Rabs (g i α)) d (fun j => Rabs (x j))) s}.
  Proof.
    refine (sum_cv_compare _ (fun d => mhom (G i) d y) (fun d => _) (ρ i) (hρ i)).
    rewrite Rabs_right; [| apply mhom_abs_nonneg].
    refine (Rle_trans _ _ _ (mhom_theta_le _ _ (hG i) d) _).
    pose proof (pow_le_one θ d hθ0 hθ1') as t1. pose proof (mhom_nonneg _ (G_nonneg i) d) as m0.
    pose proof (Rmult_le_compat_r _ _ _ m0 t1) as h. linarith.
  Qed.

  Lemma mps_subst_inner_cv (i : Fin N) : {u : R & mps_sum (g i) x u}.
  Proof.
    destruct (mps_subst_inner_abs_cv i) as [s hs].
    exact (sum_cv_compare _ _ (fun d => mhom_abs_le (g i) d x) s hs).
  Qed.

  Lemma mps_subst_inner_le (i : Fin N) (u : R) (hu : mps_sum (g i) x u) : Rabs u ≤ θ * ρ i.
  Proof.
    refine (Un_cv_le _ _ _ _ (cv_cvabs _ _ hu) (CV_scal θ _ _ (hρ i)) (fun m => _)).
    refine (Rle_trans _ _ _ (sum_f_R0_abs_le _ _) _).
    rewrite <- sum_f_R0_scal. apply sum_Rle; intros d _.
    destruct d as [| d].
    - rewrite (mhom_low _ (g_low i) x), (mhom_low _ (hG0 i) y), Rabs_R0. apply Rle_of_path. cring_paths.
    - refine (Rle_trans _ _ _ (mhom_abs_le _ _ _) _).
      refine (Rle_trans _ _ _ (mhom_theta_le _ _ (hG i) _) _).
      change (pow θ (S d)) with (θ * pow θ d).
      pose proof (pow_le_one θ d hθ0 hθ1') as t1.
      pose proof (mhom_nonneg _ (G_nonneg i) (S d)) as m0.
      pose proof (Rmult_le_compat_l _ _ _ hθ0 (Rmult_le_compat_r _ _ _ m0 t1)) as h.
      apply (Rle_trans _ _ _ (Rle_of_path _ _ (Rmult_assoc _ _ _)^)).
      apply (Rle_trans _ _ _ h). apply Rle_of_path. cring_paths.
  Qed.

  (** * 2. The sum of the composite *)

  Context (u : Fin N -> R) (hu : forall i, mps_sum (g i) x (u i)).

  Let u_le (i : Fin N) : Rabs (u i) ≤ ρ i.
  Proof.
    pose proof (mps_subst_inner_le i (u i) (hu i)) as h.
    pose proof (Rmult_le_compat_r _ _ _ (ρ_nonneg i) hθ1') as h2. linarith.
  Qed.

  Lemma mps_subst_outer_cv : {L : R & mps_sum a u L}.
  Proof.
    refine (sum_cv_compare _ (fun e => mhom A e ρ) (fun e => _) SA hSA).
    refine (Rle_trans _ _ _ (mhom_abs_le _ _ _) _). apply msum_le; intros β.
    refine (Rle_trans _ (Rabs (a β) * mpow ρ β) _ _ _).
    - apply Rmult_le_compat_l; [apply Rabs_pos |].
      apply mpow_le; [intros; apply Rabs_pos | exact u_le].
    - apply Rmult_le_compat_r; [exact (mpow_nonneg _ _ ρ_nonneg) | exact (hA β)].
  Qed.

  Let G_abs_cv (i : Fin N)
    : {s : R & infinite_sum (fun d => mhom (fun α => Rabs (G i α)) d (fun j => Rabs (y j))) s}.
  Proof.
    exists (ρ i). refine (infinite_sum_ext _ _ _ (fun d => _) (hρ i)).
    apply msum_ext; intros α _. rewrite (Rabs_right _ (G_nonneg i α)).
    apply ap. apply prod_fin_ext; intros j. rewrite (Rabs_right _ (hy j)). reflexivity.
  Qed.

  Let gβ_le (β : Fin N -> nat) (γ : Fin n -> nat)
    : Rabs (mps_mpower N g β γ) ≤ mps_mpower N G β γ
    := mps_mpower_le N γ g G (fun i δ _ => hG i δ) β γ (mle_refl γ).

  Let Gβ_nonneg (β : Fin N -> nat) (γ : Fin n -> nat) : 0 ≤ mps_mpower N G β γ.
  Proof.
    refine (Rle_trans _ _ _ (Rabs_pos _) (mps_mpower_le N γ G G (fun i δ _ => _) β γ (mle_refl γ))).
    rewrite (Rabs_right _ (G_nonneg i δ)). exact (Rle_refl _).
  Qed.

  (** The partial sums of [a ∘ g] up to degree [D]. *)
  Lemma mps_subst_partial (D : nat)
    : sum_f_R0 (fun d => mhom (mps_subst N n a g) d x) D
      = sum_f_R0 (fun e => msum N e (fun β => a β
                   * sum_f_R0 (fun d => mhom (mps_mpower N g β) d x) D)) D.
  Proof.
    transitivity (sum_f_R0 (fun d => sum_f_R0 (fun e => msum N e (fun β => a β
                   * mhom (mps_mpower N g β) d x)) D) D).
    - apply sum_eq; intros d hd. unfold mhom.
      transitivity (msum n d (fun γ => sum_f_R0 (fun e => msum N e (fun β => a β
                     * (mps_mpower N g β γ * mpow x γ))) D)).
      + apply msum_ext; intros γ hγ.
        rewrite <- (mps_subst_trunc N n a g g_low γ D (transport (fun t => (t <= D)%nat) hγ^ hd)).
        rewrite Rmult_comm, scal_sum. apply sum_eq; intros e _.
        rewrite Rmult_comm, <- msum_scal. apply msum_ext; intros; cring_paths.
      + rewrite msum_sum. apply sum_eq; intros e _. rewrite msum_msum.
        apply msum_ext; intros β _. rewrite <- msum_scal. apply msum_ext; intros; cring_paths.
    - rewrite sum_square_swap. apply sum_eq; intros e _.
      rewrite <- msum_sum. apply msum_ext; intros β _. apply sum_f_R0_scal.
  Qed.

  (** [|S_D - T_D| ≤ θ^(D+1) Σ_e (A)_e(ρ)]. *)
  Lemma mps_subst_partial_diff (D : nat)
    : Rabs (sum_f_R0 (fun d => mhom (mps_subst N n a g) d x) D
            - sum_f_R0 (fun e => mhom a e u) D)
      ≤ pow θ (S D) * SA.
  Proof.
    rewrite mps_subst_partial, <- minus_sum.
    refine (Rle_trans _ _ _ (sum_f_R0_abs_le _ _) _).
    refine (Rle_trans _ (sum_f_R0 (fun e => pow θ (S D) * mhom A e ρ) D) _ _ _).
    - apply sum_Rle; intros e _. unfold mhom. rewrite <- msum_minus, <- msum_scal.
      refine (Rle_trans _ _ _ (msum_abs_le _ _ _) _). apply msum_le; intros β.
      pose proof (fst (mhom_mpower_sum N x g u hu mps_subst_inner_abs_cv β)) as hP.
      pose proof (fst (mhom_mpower_sum N y G ρ hρ G_abs_cv β)) as hQ.
      pose proof (infinite_sum_tail_theta _ _ _ _ θ hθ0 hθ1' hP hQ
                    (fun d => mhom_nonneg _ (Gβ_nonneg β) d)
                    (fun d => Rle_trans _ _ _ (mhom_abs_le _ d x)
                                (mhom_theta_le _ _ (gβ_le β) d)) D) as T.
      rewrite Rabs_minus_sym in T.
      assert (e1 : a β * sum_f_R0 (fun d => msum n d (fun γ => mps_mpower N g β γ * mpow x γ)) D
                   - a β * mpow u β
                   = a β * (sum_f_R0 (fun d => mhom (mps_mpower N g β) d x) D - mpow u β))
        by (unfold mhom; cring_paths).
      rewrite e1, Rabs_mult.
      refine (Rle_trans _ (A β * (pow θ (S D) * mpow ρ β)) _ _ _).
      + refine (Rle_trans _ (Rabs (a β) * (pow θ (S D) * mpow ρ β)) _ _ _).
        * exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) T).
        * apply Rmult_le_compat_r; [| exact (hA β)].
          exact (Rmult_le_pos _ _ (pow_le θ _ hθ0) (mpow_nonneg _ _ ρ_nonneg)).
      + apply Rle_of_path. cring_paths.
    - rewrite sum_f_R0_scal. apply Rmult_le_compat_l; [exact (pow_le θ _ hθ0) |].
      refine (sum_range_le_lim _ (fun e => _) SA hSA (S D)).
      apply msum_nonneg; intros β.
      exact (Rmult_le_pos _ _ (mps_majorises_nonneg _ _ hA β) (mpow_nonneg _ _ ρ_nonneg)).
  Qed.

  (** G3: the series of [a ∘ g] sums at [x] to the sum of the series of
      [a] at [u]. *)
  Theorem mps_subst_sum (L : R) (hL : mps_sum a u L) : mps_sum (mps_subst N n a g) x L.
  Proof.
    assert (habs : Rabs θ < 1) by (rewrite (Rabs_right _ hθ0); exact hθ1).
    pose proof (CV_scal SA _ _ (Un_cv_shift_S _ _ (pow_lt_1_zero θ habs))) as Z.
    refine (Un_cv_squeeze (fun D => sum_f_R0 (fun e => mhom a e u) D - SA * pow θ (S D)) _
              (fun D => sum_f_R0 (fun e => mhom a e u) D + SA * pow θ (S D)) L
              (transport (Un_cv _) _ (CV_minus _ _ _ _ hL Z))
              (transport (Un_cv _) _ (CV_plus _ _ _ _ hL Z)) (fun D => _) (fun D => _));
      [cring_paths | cring_paths | |];
      pose proof (mps_subst_partial_diff D) as h;
      pose proof (Rle_abs (sum_f_R0 (fun d => mhom (mps_subst N n a g) d x) D
                           - sum_f_R0 (fun e => mhom a e u) D)) as h1;
      pose proof (Rle_abs (- (sum_f_R0 (fun d => mhom (mps_subst N n a g) d x) D
                              - sum_f_R0 (fun e => mhom a e u) D))) as h2;
      rewrite Rabs_Ropp in h2; linarith.
  Qed.

End Substitution.

End Classical.
