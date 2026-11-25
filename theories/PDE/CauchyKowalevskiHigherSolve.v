(** Higher-order Cauchy–Kowalevski at one point (docs/hints/28-pde.md, The
    Cauchy–Kowalevski theorem by majorants, sub-node (h1c2c3)). The solution [U] of the
    first-order system (55)–(57) of [CauchyKowalevskiHigher.cauchy_kowalevski_higher_system],
    with the data [∂'^(α') ψ_(i,k)] of [CauchyKowalevskiHigherData], has
    [∂_ℓ U_(i,(α',k)) = U_(i,(α' + e_ℓ,k))] for [|α'| + k < q i] ([ck_hi_spatial]), so that
    [U_(i,(α',k))] is the derivative [∂'^(α') ∂_n^k] of [U_(i,(0,0))]
    ([cauchy_kowalevski_higher]). The identity is proved on the coefficients of
    [CauchyKowalevskiHigherCoef] ([ck_hi_coef_spatial]), by induction on the index [t] in
    [x_n]: at [t = 0] it is that of the data ([ck_hi_coef_spatial_zero]); from [t] to
    [t + 1], (56) moves both sides to [k + 1], where either the induction hypothesis or,
    at the top order, (57) and commuting derivatives
    ([MultiDerivComm.mps_deriv_comm]) close it.

    Original, for T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya theorem
    (McGill, 2011), Corollary 20, (53)–(57), p. 11: existence at one point, for right
    sides and data given by bounded power series. The notes' proof introduces
    [u_(α,i) = ∂^α u_i] and does not show that the solution of (55)–(57) has this form;
    this file shows it. Uniqueness, and the open set [Ω] of initial points, are not
    proved here.

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import FinSnoc.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Pow.
From Quince.Combinatorics Require Import ListSum.
From Quince.Analysis Require Import PartialIncrement.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiIndexStep.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiDerivComm.
From Quince.Analysis Require Import Series.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiZero.
From Quince.PDE Require Import CauchyKowalevskiData.
From Quince.PDE Require Import CauchyKowalevskiInitial.
From Quince.PDE Require Import CauchyKowalevskiHigher.
From Quince.PDE Require Import CauchyKowalevskiHigherData.
From Quince.PDE Require Import CauchyKowalevskiHigherCoef.
Local Open Scope hierarchy_scope.

(** * 1. The spatial identities *)

Section Spatial.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m m' N : nat} (q : Fin m -> nat)
    (τ : Fin m' <~> ck_hi_ix n' q) (σ : Fin N <~> ck_slot n' m')
    (f : Fin m -> (Fin N -> nat) -> R) (ψ : ck_hi_ix n' q -> (Fin n' -> nat) -> R)
    (hψ : forall i α' k l h h',
       ψ (i; (minc l α'; (k; h'))) = mps_deriv n' l (ψ (i; (α'; (k; h)))))
    (ρ K : R) (hρ : 0 < ρ)
    (hc : forall x β, Rabs (ck_hi_coef q τ σ f ψ x β) * pow ρ (mdeg β) ≤ K)
    (ε : R) (hε : 0 < ε) (U : ck_hi_ix n' q -> (Fin (S n') -> R) -> R)
    (P : ck_hi_ix n' q -> Fin (S n') -> (Fin (S n') -> R) -> R).

  Local Notation c x := (ck_hi_coef q τ σ f ψ x).
  Local Notation D y := (sum_fin (S n') (fun i => Rabs (y i))).
  Local Notation R0 := (Rmin ε (ρ / 2)).

  Context
    (hs : forall x y, D y < ε -> {W : R & {V : R &
       (mps_sum (ck_coef σ (ck_data_f (fun l => σ^-1 (ck_z (inl l)))
                              (ck_init_d σ (fun a => ψ (τ a))) (ck_hi_f q τ τ^-1 σ^-1 f ψ))
                   (τ^-1 x)) y W
        * mps_sum (ψ x) (fun l => y (inl l)) V * (U x y = W + V)%hierarchy)%type}})
    (hp : forall x j y, D y < ε -> rpartial (U x) y j (P x j y))
    (h0 : forall x y, D y < ε -> y (inr tt) = 0 -> mps_sum (ψ x) (fun l => y (inl l)) (U x y))
    (h56 : forall i α' k h h' y, D y < ε ->
       P (i; (α'; (k; h))) (inr tt) y = U (i; (α'; (S k; h'))) y)
    (h57 : forall i α' k l h h', nat_add (mdeg α') k = q i -> mlast_nz α' = inl l ->
       forall y, D y < ε ->
       P (i; (α'; (k; h))) (inr tt) y = P (i; (mdec l α'; (S k; h'))) (inl l) y).

  (** [c_x] depends on the multi-index of [x], not on the proof of its bound. *)
  Lemma ck_hi_coef_ix (i : Fin m) (α1 α2 : Fin n' -> nat) (k : nat) (e : α1 = α2)
    (h1 : (nat_add (mdeg α1) k <= q i)%nat) (h2 : (nat_add (mdeg α2) k <= q i)%nat)
    : c (i; (α1; (k; h1))) = c (i; (α2; (k; h2))).
  Proof. destruct e. destruct (path_ishprop h1 h2). reflexivity. Qed.

  (** At [x_n]-index [0] the identity is that of the data, [hψ]. *)
  Lemma ck_hi_coef_spatial_zero (i : Fin m) (α' : Fin n' -> nat) (k : nat) (l : Fin n')
    (h : (nat_add (mdeg α') k <= q i)%nat) (h' : (nat_add (mdeg (minc l α')) k <= q i)%nat)
    (β' : Fin n' -> nat)
    : mps_deriv (S n') (inl l) (c (i; (α'; (k; h)))) (fin_snoc β' 0%nat)
      = c (i; (minc l α'; (k; h'))) (fin_snoc β' 0%nat).
  Proof.
    assert (e0 : (fun β => c (i; (α'; (k; h))) (fin_snoc β 0%nat)) = ψ (i; (α'; (k; h))))
      by exact (path_forall _ _ (ck_hi_coef_init q τ σ f ψ ρ hρ ε hε U hs h0 _)).
    change (mps_deriv n' l (fun β => c (i; (α'; (k; h))) (fin_snoc β 0%nat)) β'
            = c (i; (minc l α'; (k; h'))) (fin_snoc β' 0%nat)).
    rewrite e0, (ck_hi_coef_init q τ σ f ψ ρ hρ ε hε U hs h0), (hψ i α' k l h h').
    reflexivity.
  Qed.

  (** The identity at [x_n]-index [t] for every index, as the induction carries it. *)
  Local Notation spatial_at t
    := (forall i α' k l h h' β',
          mps_deriv (S n') (inl l) (c (i; (α'; (k; h)))) (fin_snoc β' t)
          = c (i; (minc l α'; (k; h'))) (fin_snoc β' t)).

  (** The case of (57) with [ℓ' ≠ ℓ]: write [α' = ζ + e_ℓ'] and commute [∂_ℓ] past
      [∂_ℓ']. *)
  Lemma ck_hi_coef_spatial_swap (t : nat) (IH : spatial_at t) (i : Fin m)
    (α' : Fin n' -> nat) (k : nat) (l l' : Fin n') (np : l <> l') (pos : (0 < α' l')%nat)
    (hk1 : (nat_add (mdeg α') (S k) <= q i)%nat)
    (h'' : (nat_add (mdeg (mdec l' (minc l α'))) (S k) <= q i)%nat) (β' : Fin n' -> nat)
    : mps_deriv (S n') (inl l) (c (i; (α'; (S k; hk1)))) (fin_snoc β' t)
      = mps_deriv (S n') (inl l') (c (i; (mdec l' (minc l α'); (S k; h'')))) (fin_snoc β' t).
  Proof.
    pose proof (minc_mdec l' α' pos) as eα.
    assert (hζ : (nat_add (mdeg (mdec l' α')) (S k) <= q i)%nat).
    { refine (leq_trans (leq_succ_r (leq_refl _)) _).
      change (nat_add (S (mdeg (mdec l' α'))) (S k) <= q i)%nat.
      rewrite (mdeg_mdec α' l' pos). exact hk1. }
    assert (hζ' : (nat_add (mdeg (minc l' (mdec l' α'))) (S k) <= q i)%nat)
      by (rewrite eα; exact hk1).
    assert (hζl : (nat_add (mdeg (minc l (mdec l' α'))) (S k) <= q i)%nat)
      by (rewrite <- (mdec_minc_ne l l' α' np); exact h'').
    rewrite (ck_hi_coef_ix i α' (minc l' (mdec l' α')) (S k) eα^ hk1 hζ'),
      (ck_hi_coef_ix i (mdec l' (minc l α')) (minc l (mdec l' α')) (S k)
         (mdec_minc_ne l l' α' np) h'' hζl).
    pose proof (path_forall _ _ (fun γ => (IH i (mdec l' α') (S k) l' hζ hζ' γ)^)) as E1.
    pose proof (path_forall _ _ (fun γ => IH i (mdec l' α') (S k) l hζ hζl γ)) as E2.
    cbn beta in E1, E2.
    change (mps_deriv n' l (fun γ => c (i; (minc l' (mdec l' α'); (S k; hζ'))) (fin_snoc γ t)) β'
            = mps_deriv n' l' (fun γ => c (i; (minc l (mdec l' α'); (S k; hζl))) (fin_snoc γ t))
                β').
    rewrite E1, <- E2.
    change (mps_deriv (S n') (inl l) (mps_deriv (S n') (inl l') (c (i; (mdec l' α'; (S k; hζ)))))
              (fin_snoc β' t)
            = mps_deriv (S n') (inl l') (mps_deriv (S n') (inl l) (c (i; (mdec l' α'; (S k; hζ)))))
              (fin_snoc β' t)).
    rewrite mps_deriv_comm. reflexivity.
  Qed.

  (** The case [|α' + e_ℓ| + k = q i]: (57) at [ℓ' = mlast_nz (α' + e_ℓ)]. *)
  Lemma ck_hi_coef_spatial_top (t : nat) (IH : spatial_at t) (i : Fin m)
    (α' : Fin n' -> nat) (k : nat) (l : Fin n')
    (h' : (nat_add (mdeg (minc l α')) k <= q i)%nat) (e : nat_add (mdeg (minc l α')) k = q i)
    (hk1 : (nat_add (mdeg α') (S k) <= q i)%nat) (β' : Fin n' -> nat)
    : mps_deriv (S n') (inl l) (c (i; (α'; (S k; hk1)))) (fin_snoc β' t)
      = mps_deriv (S n') (inr tt) (c (i; (minc l α'; (k; h')))) (fin_snoc β' t).
  Proof.
    set (s := mlast_nz (minc l α')). assert (hs' : mlast_nz (minc l α') = s) by reflexivity.
    clearbody s. destruct s as [l' | []].
    2: { pose proof (mlast_nz_zero _ hs') as hz. rewrite mdeg_minc in hz.
         destruct (neq_nat_zero_succ _ hz^). }
    pose proof (mlast_nz_pos _ _ hs') as pos.
    assert (h'' : (nat_add (mdeg (mdec l' (minc l α'))) (S k) <= q i)%nat).
    { rewrite nat_add_succ_r. change (nat_add (S (mdeg (mdec l' (minc l α')))) k <= q i)%nat.
      rewrite (mdeg_mdec _ _ pos), e. exact (leq_refl _). }
    rewrite (ck_hi_coef_mid q τ σ f ψ ρ K hρ hc ε hε U P hs hp h57 i (minc l α') k l' h' h''
               e hs').
    destruct (dec (l = l')) as [p | np].
    - destruct p.
      rewrite (ck_hi_coef_ix i (mdec l (minc l α')) α' (S k) (mdec_minc l α') h'' hk1).
      reflexivity.
    - rewrite (minc_ne l l' α' np) in pos.
      exact (ck_hi_coef_spatial_swap t IH i α' k l l' np pos hk1 h'' β').
  Qed.

  (** From [t] to [t + 1]: (56) moves both sides to [k + 1]. *)
  Lemma ck_hi_coef_spatial_at (t : nat) : spatial_at t.
  Proof.
    induction t as [| t IH]; intros i α' k l h h' β'.
    { exact (ck_hi_coef_spatial_zero i α' k l h h' β'). }
    assert (hk1 : (nat_add (mdeg α') (S k) <= q i)%nat).
    { rewrite nat_add_succ_r. rewrite mdeg_minc in h'. exact h'. }
    apply (Rmult_eq_reg_l _ _ _ (INR_S_pos t)).
    change (mps_deriv (S n') (inr tt) (mps_deriv (S n') (inl l) (c (i; (α'; (k; h)))))
              (fin_snoc β' t)
            = mps_deriv (S n') (inr tt) (c (i; (minc l α'; (k; h')))) (fin_snoc β' t)).
    rewrite mps_deriv_comm, (ck_hi_coef_low q τ σ f ψ ρ K hρ hc ε hε U P hs hp h56 i α' k h hk1).
    destruct (dec (nat_add (mdeg (minc l α')) k = q i)) as [e | ne].
    { exact (ck_hi_coef_spatial_top t IH i α' k l h' e hk1 β'). }
    assert (hlt : (nat_add (mdeg (minc l α')) (S k) <= q i)%nat).
    { rewrite nat_add_succ_r.
      destruct (fst neq_iff_lt_or_gt ne) as [hl | hg];
        [exact hl | destruct (lt_irrefl _ (leq_trans hg h'))]. }
    rewrite (ck_hi_coef_low q τ σ f ψ ρ K hρ hc ε hε U P hs hp h56 i (minc l α') k h' hlt).
    exact (IH i α' (S k) l hk1 hlt β').
  Qed.

  (** The spatial identities on coefficients: [∂_ℓ c_(i,(α',k)) = c_(i,(α' + e_ℓ,k))]
      when [|α'| + k < q i]. *)
  Theorem ck_hi_coef_spatial (i : Fin m) (α' : Fin n' -> nat) (k : nat) (l : Fin n')
    (h : (nat_add (mdeg α') k <= q i)%nat) (h' : (nat_add (mdeg (minc l α')) k <= q i)%nat)
    : mps_deriv (S n') (inl l) (c (i; (α'; (k; h)))) = c (i; (minc l α'; (k; h'))).
  Proof.
    apply path_forall; intros β. rewrite <- (fin_snoc_eta β).
    exact (ck_hi_coef_spatial_at _ i α' k l h h' _).
  Qed.

  (** The spatial identities on functions: [∂_ℓ U_(i,(α',k)) = U_(i,(α' + e_ℓ,k))] on a
      smaller diamond. *)
  Theorem ck_hi_spatial (i : Fin m) (α' : Fin n' -> nat) (k : nat) (l : Fin n')
    (h : (nat_add (mdeg α') k <= q i)%nat) (h' : (nat_add (mdeg (minc l α')) k <= q i)%nat)
    (y : Fin (S n') -> R) (hy : D y < R0)
    : P (i; (α'; (k; h))) (inl l) y = U (i; (minc l α'; (k; h'))) y.
  Proof.
    pose proof (ck_hi_coef_partial q τ σ f ψ ρ K hρ hc ε hε U P hs hp (i; (α'; (k; h))) (inl l) y hy) as hP.
    rewrite (ck_hi_coef_spatial i α' k l h h') in hP.
    exact (infinite_sum_unique _ _ _ hP
             (ck_hi_coef_sum q τ σ f ψ ε U hs (i; (minc l α'; (k; h'))) y (Rlt_le_trans _ _ _ hy (Rmin_l _ _)))).
  Qed.

End Spatial.

(** * 2. Corollary 20 at one point *)

Section Solution.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m m' N : nat} (q : Fin m -> nat)
    (Q : nat) (hQ : forall i, (q i <= Q)%nat)
    (τ : Fin m' <~> ck_hi_ix n' q) (σ : Fin N <~> ck_slot n' m')
    (M r : R) (hM : 0 < M) (hr : 0 < r) (f : Fin m -> (Fin N -> nat) -> R)
    (hfM : forall i β, Rabs (f i β) * pow r (mdeg β) ≤ M)
    (ψ : Fin m -> nat -> (Fin n' -> nat) -> R)
    (hψ : forall i k β, Rabs (ψ i k β) * pow r (mdeg β) ≤ M).

  Local Notation D y := (sum_fin (S n') (fun i => Rabs (y i))).
  Local Notation Ψ := (ck_hi_data ψ).

  (** Corollary 20 of Gantumur's notes at one point, existence: for right sides [f_i] and
      data [ψ_(i,k)] given by bounded families, there are functions [U_(i,(α',k))],
      [|α'| + k ≤ q i], on a diamond [D y < ε], each the sum of a power series, with
      partials [P], such that every first partial of [U_(i,(α',k))] below the top order
      is the next unknown, [∂_n U_(i,(α',k)) = U_(i,(α',k+1))] and
      [∂_ℓ U_(i,(α',k)) = U_(i,(α' + e_ℓ,k))] when [|α'| + k < q i], so
      [U_(i,(α',k)) = ∂'^(α') ∂_n^k U_(i,(0,0))]; the top derivative [∂_n U_(i,(0,q i))]
      is the sum of [f_i] at [y], the unknowns and their spatial derivatives, each less
      its value at [0] (53); and [U_x] restricted to [y_n = 0] is the sum of
      [∂'^(α') ψ_(i,k)] (54). Differences from the corollary: the order of [u_i] is
      [q i + 1]; [f_i] is a power series about the initial values, as [f] is in
      [cauchy_kowalevski_higher_system]; it reads no [∂_n^(q_j + 1) u_j], as (55) in the
      proof reads it; and the solution is found near one initial point, without
      uniqueness. *)
  Theorem cauchy_kowalevski_higher
    : {ε : R & ((0 < ε) *
       {U : ck_hi_ix n' q -> (Fin (S n') -> R) -> R &
        {P : ck_hi_ix n' q -> Fin (S n') -> (Fin (S n') -> R) -> R &
         ((forall x y, D y < ε -> mps_sum (ck_hi_coef q τ σ f Ψ x) y (U x y))
          * (forall x j y, D y < ε -> rpartial (U x) y j (P x j y))
          * (forall x y, D y < ε -> y (inr tt) = 0 ->
               mps_sum (Ψ x) (fun l => y (inl l)) (U x y))
          * (forall i α' h y, D y < ε ->
               mps_sum (f i)
                 (fun t => ck_arg y
                    (fun a => (U (τ a) y - Ψ (τ a) (fun _ => 0%nat))%hierarchy)
                    (fun l a => (P (τ a) (inl l) y
                                 - mps_deriv n' l (Ψ (τ a)) (fun _ => 0%nat))%hierarchy)
                    (σ t))
                 (P (i; (α'; (q i; h))) (inr tt) y))
          * (forall i α' k h h' y, D y < ε ->
               P (i; (α'; (k; h))) (inr tt) y = U (i; (α'; (S k; h'))) y)
          * (forall i α' k l h h' y, D y < ε ->
               P (i; (α'; (k; h))) (inl l) y = U (i; (minc l α'; (k; h'))) y))%type}})%type}.
  Proof.
    destruct (ck_hi_data_hyps q Q hQ M r hM hr f hfM ψ hψ) as [[[hMQ hrQ] hfQ] hψQ].
    destruct (cauchy_kowalevski_higher_system q τ σ _ _ hMQ hrQ f hfQ Ψ hψQ)
      as [ε [hε [U [P [[[[[hs hp] h0] h55] h56] h57]]]]].
    destruct (ck_hi_coef_bound q τ σ _ _ hMQ hrQ f hfQ Ψ hψQ) as [ρ [K [hρ hc]]].
    destruct (ck_hi_R0 ρ hρ ε hε) as [[[[h0' hε'] _] _] _].
    exists (Rmin ε (ρ / 2)). split; [exact h0' |].
    exists U, P.
    refine (_, _, _, _, _, (fun i α' k l h h' y hy =>
              ck_hi_spatial q τ σ f Ψ (fun i α' k l h h' => ck_hi_data_step ψ i α' k l h h')
                ρ K hρ hc ε hε U P hs hp h0 h56 h57 i α' k l h h' y hy)).
    - exact (fun x y hy => ck_hi_coef_sum q τ σ f Ψ ε U hs x y (Rlt_le_trans _ _ _ hy hε')).
    - exact (fun x j y hy => hp x j y (Rlt_le_trans _ _ _ hy hε')).
    - exact (fun x y hy => h0 x y (Rlt_le_trans _ _ _ hy hε')).
    - exact (fun i α' h y hy => h55 i α' h y (Rlt_le_trans _ _ _ hy hε')).
    - exact (fun i α' k h h' y hy => h56 i α' k h h' y (Rlt_le_trans _ _ _ hy hε')).
  Qed.

End Solution.
