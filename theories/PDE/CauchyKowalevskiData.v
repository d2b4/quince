(** The right sides of the Cauchy–Kowalevski problem for general data at one point
    (docs/hints/28-pde.md, The Cauchy–Kowalevski theorem by majorants, sub-node (h1b1)). For
    data families [d_t] in the [n] spatial variables, one for each argument slot [t] of
    [f_j], and [e : Fin n → Fin N] naming the slots of the spatial variables, the tuple
    [T_t = y_t + d_t (y ∘ e)] ([ck_data_T]) and the composites [g_j = f_j ∘ T]
    ([ck_data_f]). If the [d_t] have no constant term and [|(f_j)_β| r^|β| ≤ M],
    [|(d_t)_β| r_d^|β| ≤ M_d], there is [s > 0] with [|(g_j)_β| s^|β| ≤ 2 M], and where
    [|x_i| ≤ s] the point [T (x)] has [2 Σ |T_t (x)| ≤ r] and the series of [g_j] sums at
    [x] to that of [f_j] at [T (x)] ([ck_data_f_bounded]). For the unknown [w = u − ψ (x')], the data are [ψ_k − ψ_k (0)] at
    the slots [u_k] and [∂_i ψ_k − ∂_i ψ_k (0)] at the slots [p_ik].

    Original, written in docs/hints/28-pde.md, step 10 (h1), "General data at one point":
    Warnick, Handout: The Cauchy–Kovalevskaya Theorem (Michaelmas 2019), p. 1, and Gantumur,
    MATH 580 Lecture Notes 2 (McGill, 2011), proof of Corollary 20, p. 11, take zero data
    without proof. The bound is [MultiSubstBound.mps_subst_coef_le] with the majorants
    [y_t + |d_t| (y ∘ e)], at a point so close to [0] that their sums lie in the half
    diamond of [f_j] ([MultiSliceScale.mps_sum_scale_le]); the sum is
    [MultiSubstSum.mps_subst_sum] there.

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Combinatorics Require Import FiniteSumRing.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiMajorant.
From Quince.Analysis Require Import MultiSubst.
From Quince.Analysis Require Import MultiSubstSum.
From Quince.Analysis Require Import MultiSubstBound.
From Quince.Analysis Require Import MultiSubstConst.
From Quince.Analysis Require Import MultiPowerSum.
From Quince.Analysis Require Import MultiVar.
From Quince.Analysis Require Import MultiSliceScale.
From Quince.Analysis Require Import MultiSumExchange.
From Quince.Analysis Require Import MultiMultBound.
From Quince.PDE Require Import CauchyKowalevskiSums.
From Quince.PDE Require Import CauchyKowalevskiShift.
From Quince.PDE Require Import CauchyKowalevskiShiftBound.
From Quince.PDE Require Import CauchyKowalevskiLift.
Local Open Scope hierarchy_scope.

(** * 1. The tuple and the composites *)

(** [T_t = y_t + d_t (y ∘ e)]. *)
Definition ck_data_T {n N : nat} (e : Fin n -> Fin N) (d : Fin N -> (Fin n -> nat) -> R)
  (t : Fin N) : (Fin N -> nat) -> R
  := fun δ => mvar t δ + mps_lift e (d t) δ.

(** Its majorant [y_t + |d_t| (y ∘ e)]. *)
Definition ck_data_major `{lem : ExcludedMiddle} `{ua : Univalence} {n N : nat}
  (e : Fin n -> Fin N) (d : Fin N -> (Fin n -> nat) -> R) (t : Fin N) : (Fin N -> nat) -> R
  := fun δ => mvar t δ + mps_lift e (fun β => Rabs (d t β)) δ.

(** [g_j = f_j ∘ T]. *)
Definition ck_data_f {n m N : nat} (e : Fin n -> Fin N) (d : Fin N -> (Fin n -> nat) -> R)
  (f : Fin m -> (Fin N -> nat) -> R) (j : Fin m) : (Fin N -> nat) -> R
  := mps_subst N N (f j) (ck_data_T e d).

(** [T_t] at an index [δ]. *)
Example ck_data_T_at (e : Fin 1 -> Fin 3) (d : Fin 3 -> (Fin 1 -> nat) -> R) (t : Fin 3)
  (δ : Fin 3 -> nat)
  : ck_data_T e d t δ = mvar t δ + mps_subst 1 3 (d t) (fun i => mvar (e i)) δ
  := idpath.

Example ck_data_major_at `{lem : ExcludedMiddle} `{ua : Univalence} (e : Fin 1 -> Fin 3)
  (d : Fin 3 -> (Fin 1 -> nat) -> R) (t : Fin 3) (δ : Fin 3 -> nat)
  : ck_data_major e d t δ = mvar t δ + mps_lift e (fun β => Rabs (d t β)) δ
  := idpath.

(** [(g_j)_0 = (f_j)_0]: the data do not change the constant term. *)
Example ck_data_f_zero `{ua : Univalence} (e : Fin 1 -> Fin 3) (d : Fin 3 -> (Fin 1 -> nat) -> R)
  (f : Fin 1 -> (Fin 3 -> nat) -> R) (j : Fin 1)
  : ck_data_f e d f j (fun _ => 0%nat) = f j (fun _ => 0%nat)
  := mps_subst_const 3 3 (f j) _ _ (mdeg_zero 3).

Section Data.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n m N : nat} (e : Fin n -> Fin N)
    (d : Fin N -> (Fin n -> nat) -> R) (f : Fin m -> (Fin N -> nat) -> R).

  Lemma ck_data_majorises (t : Fin N) : mps_majorises (ck_data_major e d t) (ck_data_T e d t).
  Proof.
    intros δ. unfold ck_data_T, ck_data_major.
    refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
    rewrite (Rabs_right _ (mvar_nonneg t δ)).
    pose proof (mps_lift_majorises e (d t) (fun β => Rabs (d t β)) (fun β => Rle_refl _) δ).
    linarith.
  Qed.

  Context (hd0 : forall t δ, (mdeg δ < 1)%nat -> d t δ = 0).

  Lemma ck_data_major_low (t : Fin N) (δ : Fin N -> nat) (hδ : (mdeg δ < 1)%nat)
    : ck_data_major e d t δ = 0.
  Proof.
    unfold ck_data_major.
    rewrite (mvar_low t δ hδ), (mps_lift_const e _ δ (leq_antisym (leq_pred' hδ) (leq_zero_l _))).
    rewrite (hd0 t (fun _ => 0%nat) (transport (fun k => (k < 1)%nat) (mdeg_zero n)^ (leq_refl 1))).
    rewrite Rabs_R0. cring_paths.
  Qed.

  Context (M r : R) (hM : 0 < M) (hr : 0 < r)
    (hfM : forall j β, Rabs (f j β) * pow r (mdeg β) ≤ M)
    (Md rd : R) (hMd : 0 ≤ Md) (hrd : 0 < rd) (hdM : forall t β, Rabs (d t β) * pow rd (mdeg β) ≤ Md).

  (** The composites are bounded at some [s > 0], and sum where [|x_i| ≤ s] to [f_j] at
      [T (x)], which lies in [f_j]'s half diamond. *)
  Theorem ck_data_f_bounded
    : {s : R & ((0 < s)
       * (forall j β, Rabs (ck_data_f e d f j β) * pow s (mdeg β) ≤ 2 * M)
       * (forall x, (forall i, Rabs (x i) ≤ s) -> forall j (D : Fin N -> R) (L : R),
            (forall t, mps_sum (d t) (fun i => x (e i)) (D t))
            -> mps_sum (f j) (fun t => (x t + D t)%hierarchy) L -> mps_sum (ck_data_f e d f j) x L)
       * (forall x, (forall i, Rabs (x i) ≤ s) -> forall D : Fin N -> R,
            (forall t, mps_sum (d t) (fun i => x (e i)) (D t))
            -> 2 * sum_fin N (fun t => Rabs (x t + D t)) ≤ r))%type}.
  Proof.
    pose proof (ck_half (lem := lem)) as [[hh hh1] _].
    pose proof (INR_nonneg n) as hn. pose proof (INR_nonneg N) as hN.
    (* The data's absolute series converge at [(s0, …, s0)], with sums at most [2 M_d]. *)
    pose (s0 := rd / (2 * (INR n + 1))).
    assert (hs0 : 0 < s0) by (refine (Rmult_lt_0_compat _ _ hrd (Rinv_pos _ _)); linarith).
    assert (hD0 : 2 * sum_fin n (fun i => Rabs ((fun _ : Fin n => s0) i)) ≤ rd).
    { rewrite (Rabs_right _ (Rlt_le_incl _ _ hs0)), sum_fin_const, <- INR_of_nat.
      assert (e1 : 2 * (INR n + 1) * s0 = rd)
        by (unfold s0; cfield_paths; split; intros p; linarith).
      assert (e2 : 2 * (INR n + 1) * s0 = 2 * (INR n * s0) + 2 * s0) by cring_paths. linarith. }
    assert (ex0 : (fun i : Fin n => Rabs ((fun _ : Fin n => s0) i)) = (fun _ => s0))
      by (apply path_forall; intros i; exact (Rabs_right _ (Rlt_le_incl _ _ hs0))).
    assert (Sd : forall t,
               {S : R & prod (mps_sum (fun β => Rabs (d t β)) (fun _ => s0) S) (S ≤ 2 * Md)}).
    { intros t. destruct (mps_abs_cv_half (d t) rd Md hrd (hdM t) _ hD0) as [S [hS le]].
      rewrite ex0 in hS. exact (S; (hS, le)). }
    assert (hd0' : forall t δ, mdeg δ = 0%nat -> Rabs (d t δ) = 0).
    { intros t δ h. rewrite (hd0 t δ (transport (fun k => (k < 1)%nat) h^ (leq_refl 1))).
      exact Rabs_R0. }
    (* At [(lam s0, …, lam s0)], [lam ≤ 1], the sums are at most [lam · 2 M_d]. *)
    assert (Sc : forall t lam, 0 ≤ lam -> lam ≤ 1 ->
               {S : R & prod (prod (mps_sum (fun β => Rabs (d t β)) (fun _ => lam * s0) S)
                                   (0 ≤ S)) (S ≤ lam * (2 * Md))}).
    { intros t lam hl0 hl1.
      destruct (mps_sum_scale_le (fun β => Rabs (d t β)) (fun β => Rabs_pos _) (hd0' t)
                  (fun _ => s0) (fun _ => Rlt_le_incl _ _ hs0) _ (fst (Sd t).2) lam hl0 hl1)
        as [S [[hS hS0] le]].
      exact (S; (hS, hS0, Rle_trans _ _ _ le (Rmult_le_compat_l _ _ _ hl0 (snd (Sd t).2)))). }
    (* [μ] so small that the majorants' sums [ρ_t] at [(μ s0, …)] lie in [f_j]'s half
       diamond. *)
    pose (μ := Rmin (1 / 2) (r / (2 * (INR N + 1) * (s0 + 2 * Md + 1)))).
    assert (hK : 0 < s0 + 2 * Md + 1) by linarith.
    assert (hμ2 : 0 < r / (2 * (INR N + 1) * (s0 + 2 * Md + 1))).
    { refine (Rmult_lt_0_compat _ _ hr (Rinv_pos _ _)).
      assert (hN1 : 0 < INR N + 1) by linarith.
      exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 hN1) hK). }
    assert (hμ : 0 < μ) by exact (Rmin_pos _ _ hh hμ2).
    assert (hμh : μ ≤ 1 / 2) by exact (Rmin_l _ _).
    assert (hμr : μ ≤ r / (2 * (INR N + 1) * (s0 + 2 * Md + 1))) by exact (Rmin_r _ _).
    assert (hl0 : 0 ≤ 2 * μ) by linarith. assert (hl1 : 2 * μ ≤ 1) by linarith.
    assert (hm0 : 0 ≤ μ) by linarith. assert (hm1 : μ ≤ 1) by linarith.
    pose (Sl := fun t => Sc t (2 * μ) hl0 hl1).
    pose (Sm := fun t => Sc t μ hm0 hm1).
    pose (ρ := fun t => μ * s0 + (Sm t).1).
    assert (hρ : forall t, mps_sum (ck_data_major e d t) (fun _ => μ * s0) (ρ t)).
    { intros t. refine (mps_sum_plus _ _ _ _ _ (mps_sum_mvar t _) _).
      refine (mps_lift_sum e (fun β => Rabs (d t β)) (fun β => Rabs (d t β))
                (fun β => Rle_of_path _ _ (Rabs_Rabsolu _)) ((2 * μ) * s0) _ (Sl t).1
                (fst (fst (Sl t).2)) _ (fun j => _) _ (fst (fst (Sm t).2))).
      - exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 hμ) hs0)).
      - rewrite (Rabs_right _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hμ hs0))).
        assert (e1 : 1 / 2 * (2 * μ * s0) = μ * s0) by (cfield_paths; intros p; linarith).
        rewrite e1. exact (Rle_refl _). }
    pose (η := r / (2 * (INR N + 1))).
    assert (eη : 2 * (INR N + 1) * η = r) by (unfold η; cfield_paths; split; intros p; linarith).
    assert (ρ0 : forall t, 0 ≤ ρ t).
    { intros t. pose proof (snd (fst (Sm t).2)).
      pose proof (Rmult_le_pos _ _ hm0 (Rlt_le_incl _ _ hs0)). unfold ρ. linarith. }
    assert (ρη : forall t, ρ t ≤ η).
    { intros t. pose proof (snd (Sm t).2) as h1.
      assert (e1 : μ * s0 + μ * (2 * Md) + μ * 1 = μ * (s0 + 2 * Md + 1)) by cring_paths.
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hK) hμr) as h2.
      assert (e2 : r / (2 * (INR N + 1) * (s0 + 2 * Md + 1)) * (s0 + 2 * Md + 1) = η)
        by (unfold η; cfield_paths; repeat split; intros p; linarith).
      unfold ρ. linarith. }
    assert (hρD : 2 * sum_fin N (fun t => Rabs (ρ t)) ≤ r).
    { pose proof (sum_fin_le N (fun t => Rabs (ρ t)) (fun _ => η)
                    (fun t => transport (fun u => u ≤ η) (Rabs_right _ (ρ0 t))^ (ρη t))) as h.
      rewrite sum_fin_const, <- INR_of_nat in h.
      assert (hη : 0 < η) by (refine (Rmult_lt_0_compat _ _ hr (Rinv_pos _ _)); linarith).
      assert (e2 : 2 * (INR N + 1) * η = 2 * (INR N * η) + 2 * η) by cring_paths. linarith. }
    assert (exρ : (fun t => Rabs (ρ t)) = ρ)
      by (apply path_forall; intros t; exact (Rabs_right _ (ρ0 t))).
    assert (SA : forall j, {S : R & prod (mps_sum (fun β => Rabs (f j β)) ρ S) (S ≤ 2 * M)}).
    { intros j. destruct (mps_abs_cv_half (f j) r M hr (hfM j) ρ hρD) as [S [hS le]].
      rewrite exρ in hS. exact (S; (hS, le)). }
    assert (hs1 : 0 ≤ μ * s0) by exact (Rmult_le_pos _ _ hm0 (Rlt_le_incl _ _ hs0)).
    exists (1 / 2 * (μ * s0)). refine (_, _, _, _).
    - exact (Rmult_lt_0_compat _ _ hh (Rmult_lt_0_compat _ _ hμ hs0)).
    - intros j β. refine (Rle_trans _ _ _ _ (snd (SA j).2)).
      exact (mps_subst_coef_le (f j) _ _ _ (ck_data_major_low) _ hs1 (1 / 2)
               (Rlt_le_incl _ _ hh) hh1 ρ _ (fun β => Rle_refl _) ck_data_majorises hρ
               (fst (SA j).2) β).
    - intros x hx j D L hD hL.
      assert (hx' : forall i, Rabs (x i) ≤ 1 / 2 * (2 * μ * s0)).
      { intros i. pose proof (hx i).
        assert (e1 : 1 / 2 * (2 * μ * s0) = μ * s0) by (cfield_paths; intros p; linarith).
        rewrite e1.
        assert (e2 : μ * s0 = 1 / 2 * (μ * s0) + 1 / 2 * (μ * s0))
          by (cfield_paths; intros p; linarith).
        pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hh) hs1). linarith. }
      assert (hs' : 0 ≤ 2 * μ * s0) by exact (Rmult_le_pos _ _ hl0 (Rlt_le_incl _ _ hs0)).
      refine (mps_subst_sum (f j) _ (fun β => Rle_refl _) _ _ ck_data_majorises ck_data_major_low
                (fun _ => μ * s0) (fun _ => hs1) (1 / 2) (Rlt_le_incl _ _ hh) hh1 ρ hρ _
                (fst (SA j).2) x hx _ (fun t => _) L hL).
      exact (mps_sum_plus _ _ x _ _ (mps_sum_mvar t x)
               (mps_lift_sum e (d t) _ (fun β => Rle_refl _) _ hs' _ (fst (fst (Sl t).2)) x hx'
                  (D t) (hD t))).
    - intros x hx D hD.
      assert (hle : forall t, Rabs (x t + D t) ≤ ρ t).
      { intros t. refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
        assert (hxt : forall i, Rabs (x i) ≤ μ * s0).
        { intros i. pose proof (hx i).
          pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hh) hs1).
          assert (e2 : μ * s0 = 1 / 2 * (μ * s0) + 1 / 2 * (μ * s0))
            by (cfield_paths; intros p; linarith).
          linarith. }
        pose proof (mps_majorises_sum_le (fun β => Rabs (d t β)) (d t) (fun _ => μ * s0)
                      (Sm t).1 (fun i => x (e i)) (fun β => Rle_refl _) (fst (fst (Sm t).2))
                      (fun i => hxt (e i)) (D t) (hD t)).
        pose proof (hxt t). unfold ρ. linarith. }
      pose proof (sum_fin_le N _ ρ hle). rewrite exρ in hρD. linarith.
  Qed.

End Data.
