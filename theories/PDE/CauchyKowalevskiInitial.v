(** The Cauchy–Kowalevski theorem with general data at one point (docs/hints/28-pde.md, The
    Cauchy–Kowalevski theorem by majorants, sub-node (h1b2)): the system
    [∂_n u_j = F_j (x, u, ∂' u)], [u_j (x', 0) = ψ_j (x')], where [ψ_j] is the sum of a
    family in the [n'] spatial variables with [|(ψ_j)_β| r^|β| ≤ M], and [F_j] is the sum of
    a family [f_j] centred at [(0, ψ (0), ∂' ψ (0))], with [|(f_j)_β| r^|β| ≤ M]. The unknown
    [w = u − ψ (x')] has zero data and solves the problem whose right sides are
    [g_j = f_j ∘ T] ([CauchyKowalevskiData.ck_data_f]) for the data [ck_init_d]: [ψ_k] less
    its constant term at the slot [u_k], [∂_i ψ_k] less its constant term at the slot
    [p_ik], and [0] at the spatial slots. [cauchy_kowalevski_initial] applies
    [CauchyKowalevskiGeneral.cauchy_kowalevski_small] to the [g_j], and adds back [ψ (x')],
    whose partial derivatives in [x] come from [MultiPartial.mps_partial] in [x']
    ([MultiConstTerm.rpartial_restrict_inl], [MultiConstTerm.rpartial_restrict_inr]).
    The formal solution of the [g_j] is bounded on some polydisc ([ck_init_coef_bound]).

    Original, written in docs/hints/28-pde.md, for Corollary 20 of Gantumur, MATH 580
    Lecture Notes 2 (McGill, 2011), p. 11, (53)–(54), in its first-order case
    [q_i = 1]: its proof applies Theorem 18 to data that need not vanish, and Warnick,
    Handout: The Cauchy–Kovalevskaya Theorem (Michaelmas 2019), p. 1, takes zero data;
    neither writes this change of unknown. Differences: over [R], not [C]; existence only;
    at the one point [0] of [Ω], with the solution a sum on a diamond [Σ |x_i| < ε] for some
    [ε > 0], not on an open set containing [Ω × {0}]; and [f_j] given by its expansion at
    [(0, ψ (0), ∂' ψ (0))].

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
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Combinatorics Require Import FiniteSumRing.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import SeriesValue.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import PartialIncrement.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiPartial.
From Quince.Analysis Require Import MultiConstTerm.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiZero.
From Quince.PDE Require Import CauchyKowalevskiShiftBound.
From Quince.PDE Require Import CauchyKowalevskiGeneral.
From Quince.PDE Require Import CauchyKowalevskiData.
Local Open Scope hierarchy_scope.

(** * 1. The data *)

(** The data at slot [t]: [0] at [z_l], [ψ_k − ψ_k (0)] at [u_k], and
    [∂_i ψ_k − ∂_i ψ_k (0)] at [p_ik]. *)
Definition ck_init_d {n' m N : nat} (σ : Fin N -> ck_slot n' m)
  (ψ : Fin m -> (Fin n' -> nat) -> R) (t : Fin N) : (Fin n' -> nat) -> R
  := match σ t with
     | ck_z _ => fun _ => 0
     | ck_u k => mps_nc (ψ k)
     | ck_p i k => mps_nc (mps_deriv n' i (ψ k))
     end.

Example ck_init_d_u (ψ : Fin 1 -> (Fin 1 -> nat) -> R)
  : ck_init_d (fun _ : Fin 1 => ck_u (n' := 1) (m := 1) (inr tt)) ψ (inr tt) = mps_nc (ψ (inr tt))
  := idpath.

(** The sums of the data at [y]: [ψ_k (y) − ψ_k (0)] at [u_k] and
    [∂_i ψ_k (y) − ∂_i ψ_k (0)] at [p_ik], each sum a [series_value]. *)
Definition ck_init_D `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat}
  (σ : Fin N -> ck_slot n' m) (ψ : Fin m -> (Fin n' -> nat) -> R) (y : Fin n' -> R)
  (t : Fin N) : R
  := match σ t with
     | ck_z _ => 0
     | ck_u k => series_value (fun d => mhom (ψ k) d y) + - ψ k (fun _ => 0%nat)
     | ck_p i k => series_value (fun d => mhom (mps_deriv n' i (ψ k)) d y)
                   + - mps_deriv n' i (ψ k) (fun _ => 0%nat)
     end.

Example ck_init_D_z `{lem : ExcludedMiddle} `{ua : Univalence}
  (ψ : Fin 1 -> (Fin 1 -> nat) -> R) (y : Fin 1 -> R)
  : ck_init_D (fun _ : Fin 1 => ck_z (n' := 1) (m := 1) (inr tt)) ψ y (inr tt) = 0
  := idpath.

Section Initial.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat}
    (σ : Fin N <~> ck_slot n' m) (M r : R) (hM : 0 < M) (hr : 0 < r)
    (f : Fin m -> (Fin N -> nat) -> R)
    (hfM : forall j β, Rabs (f j β) * pow r (mdeg β) ≤ M)
    (ψ : Fin m -> (Fin n' -> nat) -> R)
    (hψ : forall k β, Rabs (ψ k β) * pow r (mdeg β) ≤ M).

  Local Notation e := (fun i : Fin n' => σ^-1 (ck_z (inl i))).
  Local Notation d := (ck_init_d σ ψ).
  Local Notation D x := (sum_fin (S n') (fun i => Rabs (x i))).
  Local Notation Ψ k y := (series_value (fun d => mhom (ψ k) d y)).
  Local Notation Ψ' k i y := (series_value (fun d => mhom (mps_deriv n' i (ψ k)) d y)).
  Local Notation Md := (M + M / (r - r / 2)).

  Lemma ck_init_half : (0 < r / 2) * (r / 2 < r) * (0 < M / (r - r / 2)).
  Proof.
    pose proof (ck_half (lem := lem)) as [[hh _] _].
    assert (e1 : r - r / 2 = r / 2) by (cfield_paths; intros p; linarith).
    assert (h2 : 0 < r / 2) by (exact (Rmult_lt_0_compat _ _ hr (Rinv_pos _ Rlt_0_2))).
    refine (h2, _, _); [linarith |]. rewrite e1.
    exact (Rmult_lt_0_compat _ _ hM (Rinv_pos _ h2)).
  Qed.

  Lemma ck_init_psi_half (k : Fin m) (β : Fin n' -> nat)
    : Rabs (ψ k β) * pow (r / 2) (mdeg β) ≤ M.
  Proof.
    destruct ck_init_half as [[h2 h2r] _].
    refine (Rle_trans _ _ _ _ (hψ k β)).
    exact (Rmult_le_compat_l _ _ _ (Rabs_pos _)
             (pow_incr _ _ _ (Rlt_le_incl _ _ h2) (Rlt_le_incl _ _ h2r))).
  Qed.

  Lemma ck_init_d_low (t : Fin N) (δ : Fin n' -> nat) (h : (mdeg δ < 1)%nat) : d t δ = 0.
  Proof.
    unfold ck_init_d. destruct (σ t); [reflexivity | |]; exact (mps_nc_low _ δ h).
  Qed.

  Lemma ck_init_d_bound (t : Fin N) (β : Fin n' -> nat)
    : Rabs (d t β) * pow (r / 2) (mdeg β) ≤ Md.
  Proof.
    destruct ck_init_half as [[h2 h2r] hK].
    pose proof (Rlt_le_incl _ _ hM). pose proof (Rlt_le_incl _ _ hK).
    unfold ck_init_d. destruct (σ t) as [l | k | i k].
    - rewrite Rabs_R0. assert (e0 : (0 : R) * pow (r / 2) (mdeg β) = 0) by cring_paths.
      rewrite e0. linarith.
    - pose proof (mps_nc_bound (ψ k) (r / 2) M (Rlt_le_incl _ _ h2) (Rlt_le_incl _ _ hM)
                    (ck_init_psi_half k) β). linarith.
    - pose proof (mps_nc_bound (mps_deriv n' i (ψ k)) (r / 2) _ (Rlt_le_incl _ _ h2)
                    (Rlt_le_incl _ _ hK)
                    (mps_deriv_coef_bound (ψ k) r M (r / 2) h2 h2r (hψ k) i) β). linarith.
  Qed.

  Lemma ck_init_psi_sum (k : Fin m) (y : Fin n' -> R)
    (hy : sum_fin n' (fun i => Rabs (y i)) < r) : mps_sum (ψ k) y (Ψ k y).
  Proof. exact (series_value_sum _ (mps_cv (ψ k) r M hr (hψ k) y hy)). Qed.

  Lemma ck_init_dpsi_sum (k : Fin m) (i : Fin n') (y : Fin n' -> R)
    (hy : sum_fin n' (fun i => Rabs (y i)) < r / 2)
    : mps_sum (mps_deriv n' i (ψ k)) y (Ψ' k i y).
  Proof.
    destruct ck_init_half as [[h2 h2r] _].
    exact (series_value_sum _ (mps_cv _ (r / 2) _ h2
             (mps_deriv_coef_bound (ψ k) r M (r / 2) h2 h2r (hψ k) i) y hy)).
  Qed.

  Lemma ck_init_psi_partial (k : Fin m) (i : Fin n') (y : Fin n' -> R)
    (hy : sum_fin n' (fun i => Rabs (y i)) < r / 2)
    : rpartial (fun y => Ψ k y) y i (Ψ' k i y).
  Proof.
    destruct ck_init_half as [[h2 h2r] _].
    exact (mps_partial (ψ k) (r / 2) M h2 (ck_init_psi_half k) i _ _
             (fun z hz => ck_init_psi_sum k z (Rlt_trans _ _ _ hz h2r))
             (fun z hz => ck_init_dpsi_sum k i z hz) y hy).
  Qed.

  Lemma ck_init_D_sum (y : Fin n' -> R) (hy : sum_fin n' (fun i => Rabs (y i)) < r / 2)
    (t : Fin N) : mps_sum (d t) y (ck_init_D σ ψ y t).
  Proof.
    destruct ck_init_half as [[h2 h2r] _].
    unfold ck_init_d, ck_init_D. destruct (σ t) as [l | k | i k].
    - exact (mps_sum_zero_fam y).
    - exact (mps_nc_sum _ y _ (ck_init_psi_sum k y (Rlt_trans _ _ _ hy h2r))).
    - exact (mps_nc_sum _ y _ (ck_init_dpsi_sum k i y hy)).
  Qed.

  (** Corollary 20 of Gantumur at one point, first order, over [R]: on some diamond [Σ |x_i| < ε] there
      are functions [U_j], the sum of the formal solution for the right sides [f_j ∘ T]
      plus [ψ_j (x')], with partial derivatives [P_ji], such that [∂_n U_j] is the sum of
      [f_j] at [(x, U (x) − ψ (0), ∂' U (x) − ∂' ψ (0))], and [U_j (x', 0) = ψ_j (x')]. *)
  Theorem cauchy_kowalevski_initial
    : {ε : R & ((0 < ε) *
       {U : Fin m -> (Fin (S n') -> R) -> R &
        {P : Fin m -> Fin (S n') -> (Fin (S n') -> R) -> R &
         ((forall j x, D x < ε -> {W : R & {V : R &
             (mps_sum (ck_coef σ (ck_data_f e d f) j) x W
              * mps_sum (ψ j) (fun i => x (inl i)) V * (U j x = W + V)%hierarchy)%type}})
          * (forall j i x, D x < ε -> rpartial (U j) x i (P j i x))
          * (forall j x, D x < ε ->
               mps_sum (f j)
                 (fun t => ck_arg x
                    (fun k => (U k x - ψ k (fun _ => 0%nat))%hierarchy)
                    (fun l k => (P k (inl l) x - mps_deriv n' l (ψ k) (fun _ => 0%nat))%hierarchy)
                             (σ t))
                 (P j (inr tt) x))
          * (forall j x, D x < ε -> x (inr tt) = 0 ->
               mps_sum (ψ j) (fun i => x (inl i)) (U j x)))%type}})%type}.
  Proof.
    destruct ck_init_half as [[h2 h2r] hK].
    assert (hMd : 0 ≤ Md) by (pose proof (Rlt_le_incl _ _ hK); linarith).
    destruct (ck_data_f_bounded e d f ck_init_d_low M r hM hr hfM Md (r / 2) hMd h2
                ck_init_d_bound) as [s [[[hs hgM] hgsum] hgle]].
    assert (hM2 : 0 < 2 * M) by exact (Rmult_lt_0_compat _ _ Rlt_0_2 hM).
    destruct (cauchy_kowalevski_small σ (2 * M) s hM2 hs (ck_data_f e d f) hgM s hs)
      as [ε [hε [uf [pf [[[[hu hp] he] hd] hy]]]]].
    exists (Rmin ε (r / 2)). split; [exact (Rmin_pos _ _ hε h2) |].
    pose (y := fun x : Fin (S n') -> R => fun i => x (inl i)).
    assert (hx2 : forall x, D x < Rmin ε (r / 2) ->
                    (D x < ε) * (sum_fin n' (fun i => Rabs (y x i)) < r / 2)).
    { intros x hx. pose proof (Rmin_l ε (r / 2)). pose proof (Rmin_r ε (r / 2)).
      pose proof (Rabs_pos (x (inr tt))).
      assert (eD : D x = sum_fin n' (fun i => Rabs (y x i)) + Rabs (x (inr tt)))
        by reflexivity.
      rewrite eD in hx |- *. split; linarith. }
    exists (fun j x => uf j x + Ψ j (y x)).
    exists (fun j i x => pf j i x + match i with inl l => Ψ' j l (y x) | inr _ => 0 end).
    refine (_, _, _, _).
    - intros j x hx. destruct (hx2 x hx) as [hx1 hy2].
      exists (uf j x), (Ψ j (y x)).
      exact (hu j x hx1, ck_init_psi_sum j (y x) (Rlt_trans _ _ _ hy2 h2r), idpath).
    - intros j [l | []] x hx; destruct (hx2 x hx) as [hx1 hy2].
      + exact (derivable_pt_lim_plus _ _ _ _ _ (hp j (inl l) x hx1)
                 (rpartial_restrict_inl (fun z => Ψ j z) x l _
                    (ck_init_psi_partial j l (y x) hy2))).
      + exact (derivable_pt_lim_plus _ _ _ _ _ (hp j (inr tt) x hx1)
                 (rpartial_restrict_inr (fun z => Ψ j z) x)).
    - intros j x hx. destruct (hx2 x hx) as [hx1 hy2].
      set (Y := fun t => ck_arg x (fun k => uf k x) (fun l k => pf k (inl l) x) (σ t)).
      assert (hYe : (fun i => Y (e i)) = y x).
      { apply path_forall; intros i. unfold Y. rewrite (eisretr σ). reflexivity. }
      assert (hD : forall t, mps_sum (d t) (fun i => Y (e i)) (ck_init_D σ ψ (y x) t)).
      { intros t. rewrite hYe. exact (ck_init_D_sum (y x) hy2 t). }
      pose proof (hgle Y (fun i => hy x i hx1) _ hD) as hle.
      assert (hlt : sum_fin N (fun t => Rabs (Y t + ck_init_D σ ψ (y x) t)) < r).
      { pose proof (sum_fin_nonneg N (fun t => Rabs (Y t + ck_init_D σ ψ (y x) t))
                      (fun t => Rabs_pos _)). linarith. }
      destruct (mps_cv (f j) r M hr (hfM j) _ hlt) as [L hL].
      pose proof (hgsum Y (fun i => hy x i hx1) j _ L hD hL) as hg.
      pose proof (infinite_sum_unique _ _ _ hg (he j x hx1)) as eL.
      assert (eY : (fun t => Y t + ck_init_D σ ψ (y x) t)
                   = (fun t => ck_arg x (fun k => uf k x + Ψ k (y x) - ψ k (fun _ => 0%nat))
                                 (fun l k => pf k (inl l) x + Ψ' k l (y x)
                                             - mps_deriv n' l (ψ k) (fun _ => 0%nat)) (σ t))).
      { apply path_forall; intros t. unfold Y, ck_init_D.
        destruct (σ t) as [l | k | l k]; cbn; cring_paths. }
      rewrite eY, eL in hL.
      assert (e0 : pf j (inr tt) x = pf j (inr tt) x + 0) by cring_paths.
      rewrite <- e0. exact hL.
    - intros j x hx h0. destruct (hx2 x hx) as [hx1 hy2].
      rewrite (hd j x hx1 h0).
      assert (e0 : 0 + Ψ j (y x) = Ψ j (y x)) by cring_paths. rewrite e0.
      exact (ck_init_psi_sum j (y x) (Rlt_trans _ _ _ hy2 h2r)).
  Qed.

  (** The formal solution of the system with data is bounded on some polydisc. *)
  Theorem ck_init_coef_bound
    : {t : R & {K : R & ((0 < t)
       * (forall j α, Rabs (ck_coef σ (ck_data_f e d f) j α) * pow t (mdeg α) ≤ K))%type}}.
  Proof.
    destruct ck_init_half as [[h2 h2r] hK].
    assert (hMd : 0 ≤ Md) by (pose proof (Rlt_le_incl _ _ hK); linarith).
    destruct (ck_data_f_bounded e d f ck_init_d_low M r hM hr hfM Md (r / 2) hMd h2
                ck_init_d_bound) as [s [[[hs hgM] _] _]].
    assert (hM2 : 0 < 2 * M) by exact (Rmult_lt_0_compat _ _ Rlt_0_2 hM).
    exact (cauchy_kowalevski_coef_bound σ (2 * M) s hM2 hs (ck_data_f e d f) hgM).
  Qed.

End Initial.
