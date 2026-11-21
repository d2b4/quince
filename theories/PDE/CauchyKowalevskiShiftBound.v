(** The shifted right sides of [CauchyKowalevskiShift] are bounded, and their sums give those
    of [f] (docs/hints/28-pde.md, The Cauchy–Kowalevski theorem by majorants, step 11). For
    [0 < M], [0 < r] and [|(f_j)_β| r^|β| ≤ M], [f̃_j = f_j ∘ T − c_j] has the bound
    [|(f̃_j)_β| (s_0 / 2)^|β| ≤ 2 M] with [s_0 = r / (2 (N + 1) (1 + M))]
    ([ck_shift_f_bound]), and where [f̃_j] sums at a point [y] with [|y_t| ≤ s_0 / 2] to [L],
    [f_j] sums at [T (y)] to [L + c_j] ([ck_shift_f_sum]). Both come from the substitution
    theorem with the majorant [y_t + |c_t| y_zn] of [T] at [(s_0, …, s_0)]
    ([MultiSubstBound.mps_subst_coef_le], [MultiSubstSum.mps_subst_sum]).

    Written here, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), Theorem 18, p. 9, the first sentence of the proof, which
    reduces to [f_j (0) = 0]. Differences: the two problems are compared on sums, so that no
    associativity of formal substitution is needed; the constants [s_0] and [2 M] are
    written here.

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
From Quince.Reals Require Import Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Combinatorics Require Import FiniteSumRing.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiPower.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiSubst.
From Quince.Analysis Require Import MultiSubstSum.
From Quince.Analysis Require Import MultiSubstBound.
From Quince.Analysis Require Import MultiPowerSum.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiShift.
Local Open Scope hierarchy_scope.

Lemma ck_half `{lem : ExcludedMiddle} `{ua : Univalence}
  : ((0:R) < 1 / 2) * (1 / 2 < (1:R)) * (1 / 2 + 1 / 2 = (1:R)).
Proof.
  assert (e : (1:R) / 2 + 1 / 2 = 1)
    by (cfield_paths; intros p; assert (q : (0:R) < 2) by linarith; rewrite p in q; linarith).
  assert (h : (0:R) < 1 / 2)
    by exact (Rmult_lt_0_compat _ _ Rlt_0_1 (Rinv_pos 2 ltac:(linarith))).
  refine ((h, _), e). linarith.
Qed.

(** * 1. The bound and the sums *)

Section Bound.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat} (σ : Fin N -> ck_slot n' m)
    (zn : Fin N) (f : Fin m -> (Fin N -> nat) -> R) (M r : R) (hM : 0 < M) (hr : 0 < r)
    (hfM : forall j β, Rabs (f j β) * pow r (mdeg β) ≤ M).

  Local Notation ck_shift_c := (ck_shift_c σ f).
  Local Notation ck_shift := (ck_shift σ zn f).
  Local Notation ck_shift_major := (ck_shift_major σ zn f).
  Local Notation ck_shift_f := (ck_shift_f σ zn f).

  Local Notation s0 := (r / (2 * (INR N + 1) * (1 + M))).
  Local Notation D x := (sum_fin N (fun i => Rabs (x i))).
  Local Notation ρ0 := (fun t => s0 + Rabs (ck_shift_c t) * s0).

  Lemma ck_shift_c_le (t : Fin N) : Rabs (ck_shift_c t) ≤ M.
  Proof.
    unfold ck_shift_c. destruct (σ t) as [l | k | l k];
      try (rewrite Rabs_R0; exact (Rlt_le_incl _ _ hM)).
    pose proof (hfM k (fun _ => 0%nat)) as h. rewrite mdeg_zero in h.
    change (pow r 0) with 1 in h. rewrite Rmult_1_r in h. exact h.
  Qed.

  Lemma ck_shift_s0_pos : 0 < s0.
  Proof.
    pose proof (INR_nonneg N). refine (Rmult_lt_0_compat _ _ hr (Rinv_pos _ _)).
    refine (Rmult_lt_0_compat _ _ _ _); linarith.
  Qed.

  (** A point with every [|ρ_t| ≤ s_0 (1 + M)] lies in the diamond of radius [r / 2]. *)
  Lemma ck_shift_D_le (ρ : Fin N -> R) (h : forall t, Rabs (ρ t) ≤ s0 * (1 + M))
    : D ρ ≤ r / 2.
  Proof.
    refine (Rle_trans _ (sum_fin N (fun _ => s0 * (1 + M))) _ (sum_fin_le _ _ _ h) _).
    rewrite sum_fin_const, <- INR_of_nat. pose proof (INR_nonneg N).
    assert (e : INR N * (s0 * (1 + M)) + r / (2 * (INR N + 1)) = r / 2).
    { cfield_paths.
      refine (_, (_, _)); intros p;
        [assert (q : (0:R) < 2) by linarith | assert (q : 0 < INR N + 1) by linarith
        | assert (q : 0 < 1 + M) by linarith]; rewrite p in q; linarith. }
    assert (hp : 0 ≤ r / (2 * (INR N + 1))).
    { refine (Rmult_le_pos _ _ (Rlt_le_incl _ _ hr) (Rlt_le_incl _ _ (Rinv_pos _ _))).
      linarith. }
    linarith.
  Qed.

  Lemma ck_shift_D_lt (ρ : Fin N -> R) (h : forall t, Rabs (ρ t) ≤ s0 * (1 + M)) : D ρ < r.
  Proof.
    pose proof (ck_shift_D_le ρ h).
    assert (e : r / 2 + r / 2 = r)
      by (cfield_paths; intros p; assert (q : (0:R) < 2) by linarith; rewrite p in q; linarith).
    assert (0 < r / 2) by exact (Rmult_lt_0_compat _ _ hr (Rinv_pos 2 ltac:(linarith))).
    linarith.
  Qed.

  Lemma ck_shift_inv_le (x : R) (hx : x ≤ r / 2) : M * / (1 + - (x * / r)) ≤ 2 * M.
  Proof.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hr)) hx) as h.
    assert (e : r / 2 * / r = 1 / 2)
      by (cfield_paths; split; intros p;
          [assert (q : (0:R) < 2) by linarith; rewrite p in q | rewrite p in hr]; linarith).
    rewrite e in h. pose proof ck_half as [[hh _] e2].
    assert (hq : 1 / 2 ≤ 1 + - (x * / r)) by linarith.
    pose proof (Rinv_le_contravar _ _ hh hq) as hi.
    assert (e3 : / (1 / 2) = 2)
      by (cfield_paths; intros p; assert (q : (0:R) < 2) by linarith; rewrite p in q; linarith).
    rewrite e3 in hi.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hM) hi).
    assert (e4 : M * 2 = 2 * M) by cring_paths. linarith.
  Qed.

  (** [|f_j|] sums at such a point, non-negative, to at most [2 M]. *)
  Lemma ck_shift_abs_sum (j : Fin m) (ρ : Fin N -> R) (h0 : forall t, 0 ≤ ρ t)
    (h1 : forall t, ρ t ≤ s0 * (1 + M))
    : {SA : R & (mps_sum (fun β => Rabs (f j β)) ρ SA * (SA ≤ 2 * M))%type}.
  Proof.
    assert (h : forall t, Rabs (ρ t) ≤ s0 * (1 + M))
      by (intros t; rewrite (Rabs_right _ (h0 t)); exact (h1 t)).
    destruct (mps_abs_cv (f j) r M hr (hfM j) ρ (ck_shift_D_lt ρ h)) as [l [hl hle]].
    exists l. split.
    - refine (infinite_sum_ext _ _ _ (fun d => _) hl).
      apply mhom_ext_x. intros i. exact (Rabs_right _ (h0 i)).
    - exact (Rle_trans _ _ _ hle (ck_shift_inv_le _ (ck_shift_D_le ρ h))).
  Qed.

  (** The majorant [G] of [T] sums at [(s_0, …, s_0)] to [ρ_0 ≤ s_0 (1 + M)]. *)
  Lemma ck_shift_rho0 (t : Fin N) : (0 ≤ ρ0 t) * (ρ0 t ≤ s0 * (1 + M)).
  Proof.
    pose proof (ck_shift_c_le t). pose proof ck_shift_s0_pos. pose proof (Rabs_pos (ck_shift_c t)).
    pose proof (Rmult_le_pos _ _ (Rabs_pos (ck_shift_c t)) (Rlt_le_incl _ _ ck_shift_s0_pos)).
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ ck_shift_s0_pos) (ck_shift_c_le t)).
    assert (e : s0 * (1 + M) = s0 + M * s0) by cring_paths.
    split; linarith.
  Qed.

  (** [|(f̃_j)_β| (s_0 / 2)^|β| ≤ 2 M]. *)
  Lemma ck_shift_f_bound (j : Fin m) (β : Fin N -> nat)
    : Rabs (ck_shift_f j β) * pow (1 / 2 * s0) (mdeg β) ≤ 2 * M.
  Proof.
    destruct (dec (mdeg β = 0%nat)) as [h | h].
    - rewrite (CauchyKowalevskiShift.ck_shift_f0 σ zn f j β h), Rabs_R0.
      assert (e0 : 0 * pow (1 / 2 * s0) (mdeg β) = 0) by cring_paths.
      rewrite e0. pose proof hM. linarith.
    - assert (e : ck_shift_f j β = mps_subst N N (f j) ck_shift β).
      { unfold ck_shift_f, mone.
        destruct (dec (mdeg β = 0%nat)) as [h' | _]; [destruct (h h') | cring_paths]. }
      rewrite e.
      destruct (ck_shift_abs_sum j ρ0 (fun t => fst (ck_shift_rho0 t))
                  (fun t => snd (ck_shift_rho0 t))) as [SA [hSA hSA2]].
      refine (Rle_trans _ _ _ _ hSA2).
      exact (mps_subst_coef_le (f j) (fun β => Rabs (f j β)) ck_shift ck_shift_major
               (ck_shift_major_low σ zn f) s0 (Rlt_le_incl _ _ ck_shift_s0_pos) (1 / 2)
               (Rlt_le_incl _ _ (fst (fst ck_half))) (snd (fst ck_half)) ρ0 SA
               (fun β => Rle_refl _) (ck_shift_majorises σ zn f)
               (fun t => CauchyKowalevskiShift.ck_shift_major_sum σ zn f t (fun _ => s0)) hSA β).
  Qed.

  (** Where [f̃_j] sums at [y] to [L], with [|y_t| ≤ s_0 / 2], [f_j] sums at [T (y)] to
      [L + c_j]. *)
  Lemma ck_shift_f_sum (j : Fin m) (y : Fin N -> R) (hy : forall t, Rabs (y t) ≤ 1 / 2 * s0)
    (L' : R) (hL' : mps_sum (ck_shift_f j) y L')
    : mps_sum (f j) (fun t => y t + ck_shift_c t * y zn) (L' + f j (fun _ => 0%nat)).
  Proof.
    pose proof ck_shift_s0_pos as hs.
    assert (hu : forall t, Rabs (y t + ck_shift_c t * y zn) ≤ s0 * (1 + M)).
    { intros t. refine (Rle_trans _ _ _ (Rabs_triang _ _) _). rewrite Rabs_mult.
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ (fst (fst ck_half))) (Rlt_le_incl _ _ hs))
        as hh.
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (ck_shift_c t)) (hy zn)).
      pose proof (Rmult_le_compat_r _ _ _ hh (ck_shift_c_le t)).
      pose proof (hy t). pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hM) hh).
      assert (e : s0 * (1 + M) = 1 / 2 * s0 + M * (1 / 2 * s0) + (1 / 2 * s0 + M * (1 / 2 * s0))).
      { clear. generalize (r / (2 * (INR N + 1) * (1 + M))); intros S. cfield_paths.
        intros p; assert (q : (0:R) < 2) by linarith; rewrite p in q; linarith. }
      linarith. }
    destruct (mps_cv (f j) r M hr (hfM j) _ (ck_shift_D_lt _ hu)) as [L hL].
    destruct (ck_shift_abs_sum j ρ0 (fun t => fst (ck_shift_rho0 t))
                (fun t => snd (ck_shift_rho0 t))) as [SA [hSA _]].
    pose proof (mps_subst_sum (f j) (fun β => Rabs (f j β)) (fun β => Rle_refl _) ck_shift
                  ck_shift_major (ck_shift_majorises σ zn f) (ck_shift_major_low σ zn f) (fun _ => s0)
                  (fun _ => Rlt_le_incl _ _ hs) (1 / 2) (Rlt_le_incl _ _ (fst (fst ck_half)))
                  (snd (fst ck_half)) ρ0 (fun t => CauchyKowalevskiShift.ck_shift_major_sum σ zn f t _) SA hSA y hy _
                  (fun t => CauchyKowalevskiShift.ck_shift_sum σ zn f t y) L hL) as hS.
    pose proof (mps_sum_plus _ _ y _ _ hS
                  (mps_sum_scal (- f j (fun _ => 0%nat)) mone y 1 (mps_sum_mone y))) as hF.
    pose proof (infinite_sum_unique _ _ _ hF hL') as e.
    assert (e2 : L = L' + f j (fun _ => 0%nat)) by (rewrite <- e; cring_paths).
    rewrite <- e2. exact hL.
  Qed.

End Bound.
