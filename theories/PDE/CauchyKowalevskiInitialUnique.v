(** Uniqueness at one point in the Cauchy–Kowalevski theorem with general data
    (docs/hints/28-pde.md, The Cauchy–Kowalevski theorem by majorants, sub-node (h2a)): for
    the problem of [CauchyKowalevskiInitial.cauchy_kowalevski_initial], with data [ψ_j]
    and right sides [f_j] centred at [(0, ψ (0), ∂' ψ (0))], a solution [u_j] on a diamond
    [Σ |x_i| < t] that is the sum of a family [v_j] with [|(v_j)_α| t^|α| ≤ C] has the
    coefficients of the formal solution for the unknown [u − ψ (x')] plus [ψ_j] placed at
    [α_n = 0] ([ck_init_unique]); so two such solutions agree where both are the sums of
    their series. The change of unknown of [cauchy_kowalevski_initial] is run backwards:
    [w = u − ψ (x')] is the sum of [v − ψ] ([ck_iu_sum]), has partials ([ck_iu_partial])
    and zero data ([ck_iu_data]); its arguments are as small as wanted near [0]
    ([CauchyKowalevskiUnique.ck_unique_inner_small]), where the right sides [f_j ∘ T]
    take the values of [f_j], and [CauchyKowalevskiUnique.cauchy_kowalevski_unique]
    applies.

    Original, for T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya theorem
    (McGill, 2011), Corollary 20, p. 11, uniqueness, at one point of [Ω], through the
    uniqueness of Theorem 18, p. 9. Differences: real variables in place of complex ones;
    the solution is given by its families of coefficients, bounded as above, with the
    equation and the data stated on their sums, and the conclusion is equality of
    coefficients; [f_j] is a family of coefficients, as in [cauchy_kowalevski_initial];
    and the system is of first order.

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
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import SeriesValue.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import PartialIncrement.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiMajorant.
From Quince.Analysis Require Import MultiConstTerm.
From Quince.Analysis Require Import MultiZeroExt.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiZero.
From Quince.PDE Require Import CauchyKowalevskiData.
From Quince.PDE Require Import CauchyKowalevskiSums.
From Quince.PDE Require Import CauchyKowalevskiUnique.
From Quince.PDE Require Import CauchyKowalevskiGeneral.
From Quince.PDE Require Import CauchyKowalevskiInitial.
Local Open Scope hierarchy_scope.

Section InitialUnique.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat}
    (σ : Fin N <~> ck_slot n' m) (M r : R) (hM : 0 < M) (hr : 0 < r)
    (f : Fin m -> (Fin N -> nat) -> R)
    (hfM : forall j β, Rabs (f j β) * pow r (mdeg β) ≤ M)
    (ψ : Fin m -> (Fin n' -> nat) -> R)
    (hψ : forall k β, Rabs (ψ k β) * pow r (mdeg β) ≤ M)
    (v : Fin m -> (Fin (S n') -> nat) -> R) (C t : R) (ht : 0 < t)
    (hvC : forall j α, Rabs (v j α) * pow t (mdeg α) ≤ C)
    (U : Fin m -> (Fin (S n') -> R) -> R) (P : Fin m -> Fin (S n') -> (Fin (S n') -> R) -> R).

  Local Notation e := (fun i : Fin n' => σ^-1 (ck_z (inl i))).
  Local Notation d := (ck_init_d σ ψ).
  Local Notation D x := (sum_fin (S n') (fun i => Rabs (x i))).
  Local Notation Ψ k y := (series_value (fun d => mhom (ψ k) d y)).
  Local Notation Ψ' k i y := (series_value (fun d => mhom (mps_deriv n' i (ψ k)) d y)).
  Local Notation Md := (M + M / (r - r / 2)).
  Local Notation y x := (fun i : Fin n' => x (inl i)).

  Context
    (hU : forall j x, D x < t -> mps_sum (v j) x (U j x))
    (hP : forall j i x, D x < t -> rpartial (U j) x i (P j i x))
    (heq : forall j x, D x < t ->
       mps_sum (f j)
         (fun s => ck_arg x (fun k => (U k x - ψ k (fun _ => 0%nat))%hierarchy)
            (fun l k => (P k (inl l) x - mps_deriv n' l (ψ k) (fun _ => 0%nat))%hierarchy)
            (σ s))
         (P j (inr tt) x))
    (h0 : forall j x, D x < t -> x (inr tt) = 0 -> mps_sum (ψ j) (y x) (U j x)).

  (** The radius on which [ψ (x')] and its derivatives are sums. *)
  Local Notation t' := (Rmin t (r / 2)).
  (** The unknown [u − ψ (x')]: its coefficients, its values and its partials. *)
  Local Notation w := (fun j α => v j α - mps_zext (ψ j) α).
  Local Notation W := (fun j x => U j x - Ψ j (fun i : Fin n' => x (inl i))).
  Local Notation PW
    := (fun j i x => P j i x
                     - match i with inl l => Ψ' j l (fun k : Fin n' => x (inl k)) | inr _ => 0 end).

  Lemma ck_iu_t' : (0 < t') * (t' ≤ t) * (t' ≤ r / 2).
  Proof.
    destruct (ck_init_half M r hM hr) as [[h2 _] _].
    exact (Rmin_pos _ _ ht h2, Rmin_l t (r / 2), Rmin_r t (r / 2)).
  Qed.

  Lemma ck_iu_y (x : Fin (S n') -> R) (hx : D x < t')
    : (D x < t) * (sum_fin n' (fun i => Rabs (y x i)) < r / 2).
  Proof.
    destruct ck_iu_t' as [[_ h1] h2]. pose proof (Rabs_pos (x (inr tt))).
    assert (eD : D x = sum_fin n' (fun i => Rabs (y x i)) + Rabs (x (inr tt)))
      by reflexivity.
    rewrite eD in hx |- *. split; linarith.
  Qed.

  Lemma ck_iu_bound (j : Fin m) (α : Fin (S n') -> nat)
    : Rabs (w j α) * pow t' (mdeg α) ≤ C + M.
  Proof.
    destruct ck_iu_t' as [[h0' h1] h2].
    destruct (ck_init_half M r hM hr) as [[_ h2r] _].
    pose proof (pow_le t' (mdeg α) (Rlt_le_incl _ _ h0')) as hP0.
    pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (v j α))
                  (pow_incr _ _ (mdeg α) (Rlt_le_incl _ _ h0') h1)) as p1.
    pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (mps_zext (ψ j) α))
                  (pow_incr _ _ (mdeg α) (Rlt_le_incl _ _ h0')
                     (Rle_trans _ _ _ h2 (Rlt_le_incl _ _ h2r)))) as p2.
    pose proof (hvC j α) as h3.
    pose proof (mps_zext_bound (ψ j) r M (Rlt_le_incl _ _ hM) (hψ j) α) as h4.
    pose proof (Rmult_le_compat_r _ _ _ hP0 (Rabs_triang (v j α) (- mps_zext (ψ j) α)))
      as h5.
    rewrite Rabs_Ropp in h5.
    linarith.
  Qed.

  (** [u − ψ (x')] is the sum of [w] near [0]. *)
  Lemma ck_iu_sum (j : Fin m) (x : Fin (S n') -> R) (hx : D x < t')
    : mps_sum (w j) x (W j x).
  Proof.
    destruct (ck_iu_y x hx) as [hx1 hy2].
    destruct (ck_init_half M r hM hr) as [[_ h2r] _].
    pose proof (mps_sum_zext (ψ j) x _
                  (ck_init_psi_sum M r hr ψ hψ j (y x) (Rlt_trans _ _ _ hy2 h2r))) as hz.
    pose proof (mps_sum_plus _ _ x _ _ (hU j x hx1) (mps_sum_scal (-1) _ x _ hz)) as hs.
    assert (ef : (fun α => v j α + -1 * mps_zext (ψ j) α) = w j)
      by (apply path_forall; intros α; cbn; cring_paths).
    assert (ev : U j x + -1 * Ψ j (y x) = W j x) by (cbn; cring_paths).
    rewrite ef, ev in hs. exact hs.
  Qed.

  Lemma ck_iu_partial (j : Fin m) (i : Fin (S n')) (x : Fin (S n') -> R) (hx : D x < t')
    : rpartial (W j) x i (PW j i x).
  Proof.
    destruct (ck_iu_y x hx) as [hx1 hy2].
    destruct i as [l | []].
    - exact (derivable_pt_lim_minus _ _ _ _ _ (hP j (inl l) x hx1)
               (rpartial_restrict_inl (fun z => Ψ j z) x l _
                  (ck_init_psi_partial M r hM hr ψ hψ j l (y x) hy2))).
    - exact (derivable_pt_lim_minus _ _ _ _ _ (hP j (inr tt) x hx1)
               (rpartial_restrict_inr (fun z => Ψ j z) x)).
  Qed.

  (** [u − ψ (x')] vanishes at [x_n = 0]. *)
  Lemma ck_iu_data (j : Fin m) (x : Fin (S n') -> R) (hx : D x < t') (hn : x (inr tt) = 0)
    : W j x = 0.
  Proof.
    destruct (ck_iu_y x hx) as [hx1 hy2].
    destruct (ck_init_half M r hM hr) as [[_ h2r] _].
    pose proof (infinite_sum_unique _ _ _ (h0 j x hx1 hn)
                  (ck_init_psi_sum M r hr ψ hψ j (y x) (Rlt_trans _ _ _ hy2 h2r))) as e0.
    cbn. rewrite e0. cring_paths.
  Qed.

  (** The arguments of the problem for [u − ψ (x')] are sums of the families
      [ck_inner σ w]. *)
  Lemma ck_iu_arg_sum (s : Fin N) (x : Fin (S n') -> R) (hx : D x < t' / 2)
    : mps_sum (ck_inner σ w s) x (ck_arg x (fun k => W k x) (fun l k => PW k (inl l) x) (σ s)).
  Proof.
    destruct ck_iu_t' as [[h0' _] _].
    assert (hx' : D x < t') by (pose proof (ck_half_lt t' h0'); linarith).
    unfold ck_inner. destruct (σ s) as [l | k | l k].
    - exact (mps_sum_mvar l x).
    - exact (ck_iu_sum k x hx').
    - exact (ck_unique_deriv_sum r hr w (C + M) t' h0' ck_iu_bound W PW
               (fun j z hz => ck_iu_sum j z hz) (fun j i z hz => ck_iu_partial j i z hz)
               k (inl l) x hx).
  Qed.

  (** Uniqueness with general data: the coefficients of a solution are those of the formal
      solution of the problem for [u − ψ (x')], plus [ψ] placed at [α_n = 0]. *)
  Theorem ck_init_unique (j : Fin m) (α : Fin (S n') -> nat)
    : v j α = ck_coef σ (ck_data_f e d f) j α + mps_zext (ψ j) α.
  Proof.
    destruct ck_iu_t' as [[h0' _] _].
    pose proof (ck_half_lt t' h0') as hht.
    destruct (ck_init_half M r hM hr) as [[h2 h2r] hK].
    assert (hMd : 0 ≤ Md)
      by (pose proof (Rlt_le_incl _ _ hK); pose proof (Rlt_le_incl _ _ hM); linarith).
    destruct (ck_data_f_bounded e d f (ck_init_d_low σ ψ) M r hM hr hfM Md (r / 2) hMd h2
                (ck_init_d_bound σ M r hM hr ψ hψ)) as [sg [[[hsg hgM] hgsum] _]].
    destruct (ck_unique_inner_small σ r hr w (C + M) t' h0' ck_iu_bound W
                (fun j z hz => ck_iu_sum j z hz) (fun j z hz hn => ck_iu_data j z hz hn) sg hsg)
      as [c [[hc0 hct] [ρy [[hρy hρ0] hρs]]]].
    assert (hxc : forall x, D x < c -> D x < t' / 2) by (intros x hx; linarith).
    assert (hxc' : forall x, D x < c -> D x < t') by (intros x hx; linarith).
    assert (hwc : forall j α, Rabs (w j α) * pow c (mdeg α) ≤ C + M).
    { intros j' α'. refine (Rle_trans _ _ _ _ (ck_iu_bound j' α')).
      apply Rmult_le_compat_l; [exact (Rabs_pos _) |].
      apply (pow_incr _ _ _ (Rlt_le_incl _ _ hc0)). linarith. }
    assert (heqW : forall j x, D x < c ->
       mps_sum (ck_data_f e d f j)
         (fun s => ck_arg x (fun k => W k x) (fun l k => PW k (inl l) x) (σ s))
         (PW j (inr tt) x)).
    { intros j' x hx.
      destruct (ck_iu_y x (hxc' x hx)) as [hx1 hy2].
      set (Y := fun s => ck_arg x (fun k => W k x) (fun l k => PW k (inl l) x) (σ s)).
      assert (hYs : forall s, Rabs (Y s) ≤ sg).
      { intros s. refine (Rle_trans _ _ _ _ (hρs s)).
        refine (mps_majorises_sum_le (fun δ => Rabs (ck_inner σ w s δ)) (ck_inner σ w s)
                  (fun _ => c) (ρy s) x (fun δ => Rle_refl _) (hρy s) (fun i => _) _
                  (ck_iu_arg_sum s x (hxc x hx))).
        pose proof (Rabs_le_sum_fin_abs x i). linarith. }
      assert (hYe : (fun i => Y (e i)) = y x).
      { apply path_forall; intros i. unfold Y. rewrite (eisretr σ). reflexivity. }
      assert (hD : forall s, mps_sum (d s) (fun i => Y (e i)) (ck_init_D σ ψ (y x) s)).
      { intros s. rewrite hYe. exact (ck_init_D_sum σ M r hM hr ψ hψ (y x) hy2 s). }
      assert (eY : (fun s => Y s + ck_init_D σ ψ (y x) s)
                   = (fun s => ck_arg x (fun k => U k x - ψ k (fun _ => 0%nat))
                                 (fun l k => P k (inl l) x - mps_deriv n' l (ψ k) (fun _ => 0%nat))
                                 (σ s))).
      { apply path_forall; intros s. unfold Y, ck_init_D.
        destruct (σ s) as [l | k | l k]; cbn; cring_paths. }
      pose proof (heq j' x hx1) as hL. rewrite <- eY in hL.
      pose proof (hgsum Y hYs j' _ _ hD hL) as hg.
      assert (e0 : PW j' (inr tt) x = P j' (inr tt) x) by (cbn; cring_paths).
      rewrite e0. exact hg. }
    pose proof (cauchy_kowalevski_unique σ (ck_data_f e d f) (2 * M) sg hsg hgM w (C + M) c hc0
                  hwc W PW (fun j z hz => ck_iu_sum j z (hxc' z hz))
                  (fun j i z hz => ck_iu_partial j i z (hxc' z hz)) heqW
                  (fun j z hz hn => ck_iu_data j z (hxc' z hz) hn) j α) as hu.
    cbn in hu. rewrite <- hu. cring_paths.
  Qed.

End InitialUnique.
