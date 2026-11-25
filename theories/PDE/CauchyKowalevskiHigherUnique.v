(** Uniqueness at one point for higher-order Cauchy–Kowalevski (docs/hints/28-pde.md, The
    Cauchy–Kowalevski theorem by majorants, sub-node (h2b)). A solution in the form of
    [CauchyKowalevskiHigherSolve.cauchy_kowalevski_higher], given by families [v_x] with
    [|(v_x)_α| t^|α| ≤ C] summing to [U_x] on a diamond [D y < t], has the coefficients
    [ck_hi_coef] of the solution built there ([ck_hi_unique]); so two such solutions agree
    where both are the sums of their series. The proof turns the solution into one of the
    first-order system (55)–(57) of [CauchyKowalevskiHigher.cauchy_kowalevski_higher_system]
    and applies [CauchyKowalevskiInitialUnique.ck_init_unique]. (55) is (53) and (56) is
    given; (57), [∂_n U_(i,(α',k)) = ∂_ℓ U_(i,(α' − e_ℓ,k+1))] at the top order, is read on
    coefficients ([ck_hu_mid]): [v_(i,(α',k))] is [∂_ℓ v_(i,(α' − e_ℓ,k))] by the spatial
    identity, [v_(i,(α' − e_ℓ,k+1))] is [∂_n v_(i,(α' − e_ℓ,k))] by (56), each by
    [MultiIdentity.mps_unique], and [∂_n] commutes with [∂_ℓ]
    ([MultiDerivComm.mps_deriv_comm]).

    Original, for T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya theorem
    (McGill, 2011), Corollary 20, p. 11, uniqueness, at one point of [Ω]. Differences: those
    of [cauchy_kowalevski_higher] (order [q i + 1], [f_i] a power series, real variables);
    the solution is given by its families of coefficients, bounded as above, with the
    equations, the identities [U_(i,(α',k))] [= ∂'^(α') ∂_n^k U_(i,(0,0))] and the data
    stated on their sums; the conclusion is equality of coefficients.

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
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import PartialIncrement.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiIndexStep.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiPower.
From Quince.Analysis Require Import MultiPowerSum.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiDerivComm.
From Quince.Analysis Require Import MultiIdentity.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiZero.
From Quince.PDE Require Import CauchyKowalevskiSums.
From Quince.PDE Require Import CauchyKowalevskiUnique.
From Quince.PDE Require Import CauchyKowalevskiInitial.
From Quince.PDE Require Import CauchyKowalevskiInitialUnique.
From Quince.PDE Require Import CauchyKowalevskiHigher.
From Quince.PDE Require Import CauchyKowalevskiHigherData.
From Quince.PDE Require Import CauchyKowalevskiHigherCoef.
Local Open Scope hierarchy_scope.

Section HigherUnique.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m m' N : nat} (q : Fin m -> nat)
    (Q : nat) (hQ : forall i, (q i <= Q)%nat)
    (τ : Fin m' <~> ck_hi_ix n' q) (σ : Fin N <~> ck_slot n' m')
    (M r : R) (hM : 0 < M) (hr : 0 < r) (f : Fin m -> (Fin N -> nat) -> R)
    (hfM : forall i β, Rabs (f i β) * pow r (mdeg β) ≤ M)
    (ψ : Fin m -> nat -> (Fin n' -> nat) -> R)
    (hψ : forall i k β, Rabs (ψ i k β) * pow r (mdeg β) ≤ M)
    (v : ck_hi_ix n' q -> (Fin (S n') -> nat) -> R) (C t : R) (ht : 0 < t)
    (hvC : forall x α, Rabs (v x α) * pow t (mdeg α) ≤ C)
    (U : ck_hi_ix n' q -> (Fin (S n') -> R) -> R)
    (P : ck_hi_ix n' q -> Fin (S n') -> (Fin (S n') -> R) -> R).

  Local Notation D y := (sum_fin (S n') (fun i => Rabs (y i))).
  Local Notation Ψ := (ck_hi_data ψ).
  Local Notation g := (ck_hi_f q τ τ^-1 σ^-1 f Ψ).
  (** The arguments of the right sides at [y]. *)
  Local Notation Y y
    := ((fun s => ck_arg y (fun a => U (τ a) y - Ψ (τ a) (fun _ => 0%nat))
                    (fun l a => P (τ a) (inl l) y - mps_deriv n' l (Ψ (τ a)) (fun _ => 0%nat))
                    (σ s)))%hierarchy.

  Context
    (hU : forall x y, D y < t -> mps_sum (v x) y (U x y))
    (hP : forall x j y, D y < t -> rpartial (U x) y j (P x j y))
    (h0 : forall x y, D y < t -> y (inr tt) = 0 -> mps_sum (Ψ x) (fun l => y (inl l)) (U x y))
    (h53 : forall i α' h y, D y < t -> mps_sum (f i) (Y y) (P (i; (α'; (q i; h))) (inr tt) y))
    (h56 : forall i α' k h h' y, D y < t ->
       P (i; (α'; (k; h))) (inr tt) y = U (i; (α'; (S k; h'))) y)
    (hsp : forall i α' k l h h' y, D y < t ->
       P (i; (α'; (k; h))) (inl l) y = U (i; (minc l α'; (k; h'))) y).

  Lemma ck_hu_half : (0 < t / 2) * (t / 2 < t).
  Proof. destruct (ck_init_half 1 t Rlt_0_1 ht) as [[h1 h2] _]. exact (h1, h2). Qed.

  (** [P_x j] is the sum of the termwise derivative of [v_x] along [x_j]. *)
  Lemma ck_hu_deriv (x : ck_hi_ix n' q) (j : Fin (S n')) (y : Fin (S n') -> R)
    (hy : D y < t / 2)
    : mps_sum (mps_deriv (S n') j (v x)) y (P x j y).
  Proof.
    pose proof (ck_unique_deriv_sum t ht (fun a => v (τ a)) C t ht (fun a => hvC (τ a))
                  (fun a => U (τ a)) (fun a => P (τ a)) (fun a => hU (τ a))
                  (fun a => hP (τ a)) (τ^-1 x) j y hy) as h.
    cbn beta in h. rewrite (eisretr τ x) in h. exact h.
  Qed.

  Lemma ck_hu_coef_eq (a b : (Fin (S n') -> nat) -> R) (F : (Fin (S n') -> R) -> R)
    (ha : forall y, D y < t / 2 -> mps_sum a y (F y))
    (hb : forall y, D y < t / 2 -> mps_sum b y (F y))
    : a = b.
  Proof.
    destruct ck_hu_half as [h2 _].
    exact (path_forall _ _ (mps_unique a b (t / 2) h2 F ha hb)).
  Qed.

  (** [v_x] depends on the multi-index of [x], not on the proof of its bound. *)
  Lemma ck_hu_ix (i : Fin m) (α1 α2 : Fin n' -> nat) (k : nat) (e : α1 = α2)
    (h1 : (nat_add (mdeg α1) k <= q i)%nat) (h2 : (nat_add (mdeg α2) k <= q i)%nat)
    : v (i; (α1; (k; h1))) = v (i; (α2; (k; h2))).
  Proof. destruct e. destruct (path_ishprop h1 h2). reflexivity. Qed.

  (** (56) on coefficients: [∂_n v_(i,(α',k)) = v_(i,(α',k+1))]. *)
  Lemma ck_hu_low (i : Fin m) (α' : Fin n' -> nat) (k : nat)
    (h : (nat_add (mdeg α') k <= q i)%nat) (h' : (nat_add (mdeg α') (S k) <= q i)%nat)
    : mps_deriv (S n') (inr tt) (v (i; (α'; (k; h)))) = v (i; (α'; (S k; h'))).
  Proof.
    destruct ck_hu_half as [_ h2].
    refine (ck_hu_coef_eq _ _ (U (i; (α'; (S k; h')))) (fun y hy => _) (fun y hy => _)).
    - rewrite <- (h56 i α' k h h' y (Rlt_trans _ _ _ hy h2)).
      exact (ck_hu_deriv _ (inr tt) y hy).
    - exact (hU _ y (Rlt_trans _ _ _ hy h2)).
  Qed.

  (** The spatial identity on coefficients: [∂_ℓ v_(i,(α',k)) = v_(i,(α' + e_ℓ,k))]. *)
  Lemma ck_hu_spatial (i : Fin m) (α' : Fin n' -> nat) (k : nat) (l : Fin n')
    (h : (nat_add (mdeg α') k <= q i)%nat) (h' : (nat_add (mdeg (minc l α')) k <= q i)%nat)
    : mps_deriv (S n') (inl l) (v (i; (α'; (k; h)))) = v (i; (minc l α'; (k; h'))).
  Proof.
    destruct ck_hu_half as [_ h2].
    refine (ck_hu_coef_eq _ _ (U (i; (minc l α'; (k; h')))) (fun y hy => _) (fun y hy => _)).
    - rewrite <- (hsp i α' k l h h' y (Rlt_trans _ _ _ hy h2)).
      exact (ck_hu_deriv _ (inl l) y hy).
    - exact (hU _ y (Rlt_trans _ _ _ hy h2)).
  Qed.

  (** (57) on coefficients: [∂_n v_(i,(α',k)) = ∂_ℓ v_(i,(α' − e_ℓ,k+1))] when
      [|α'| + k = q i] and [ℓ = mlast_nz α']. *)
  Lemma ck_hu_mid (i : Fin m) (α' : Fin n' -> nat) (k : nat) (l : Fin n')
    (h : (nat_add (mdeg α') k <= q i)%nat)
    (h' : (nat_add (mdeg (mdec l α')) (S k) <= q i)%nat) (hl : mlast_nz α' = inl l)
    : mps_deriv (S n') (inr tt) (v (i; (α'; (k; h))))
      = mps_deriv (S n') (inl l) (v (i; (mdec l α'; (S k; h')))).
  Proof.
    pose proof (minc_mdec l α' (mlast_nz_pos α' l hl)) as eα.
    assert (hζ : (nat_add (mdeg (mdec l α')) k <= q i)%nat).
    { refine (leq_trans _ h'). rewrite nat_add_succ_r. exact (leq_succ_r (leq_refl _)). }
    assert (hζ' : (nat_add (mdeg (minc l (mdec l α'))) k <= q i)%nat)
      by (rewrite eα; exact h).
    rewrite (ck_hu_ix i α' (minc l (mdec l α')) k eα^ h hζ'),
      <- (ck_hu_spatial i (mdec l α') k l hζ hζ'), mps_deriv_comm,
      (ck_hu_low i (mdec l α') k hζ h').
    reflexivity.
  Qed.

  (** (57) on functions, on the smaller diamond. *)
  Lemma ck_hu_57 (i : Fin m) (α' : Fin n' -> nat) (k : nat) (l : Fin n')
    (h : (nat_add (mdeg α') k <= q i)%nat)
    (h' : (nat_add (mdeg (mdec l α')) (S k) <= q i)%nat) (hl : mlast_nz α' = inl l)
    (y : Fin (S n') -> R) (hy : D y < t / 2)
    : P (i; (α'; (k; h))) (inr tt) y = P (i; (mdec l α'; (S k; h'))) (inl l) y.
  Proof.
    pose proof (ck_hu_deriv (i; (α'; (k; h))) (inr tt) y hy) as h1.
    rewrite (ck_hu_mid i α' k l h h' hl) in h1.
    exact (infinite_sum_unique _ _ _ h1 (ck_hu_deriv _ (inl l) y hy)).
  Qed.

  (** The equation of the first-order system at [x], on the smaller diamond. *)
  Lemma ck_hu_slot (x : ck_hi_ix n' q) (y : Fin (S n') -> R) (hy : D y < t / 2)
    : mps_sum (g (τ^-1 x)) (Y y) (P x (inr tt) y).
  Proof.
    destruct ck_hu_half as [_ h2].
    pose proof (Rlt_trans _ _ _ hy h2) as hyt.
    destruct x as [i [α' [k h]]].
    destruct (dec (k = q i)) as [e | nk].
    { revert h. rewrite e. intros h.
      rewrite ck_hi_f_at_top. exact (h53 i α' h y hyt). }
    destruct (dec (nat_add (mdeg α') (S k) <= q i)%nat) as [h' | nh'].
    - rewrite (ck_hi_f_at_low q τ σ f Ψ i α' k h h').
      set (b := τ^-1 (i; (α'; (S k; h')))).
      set (c := Ψ (i; (α'; (S k; h'))) (fun _ => 0%nat)).
      pose proof (mps_sum_plus _ _ (Y y) _ _ (mps_sum_mvar (σ^-1 (ck_u b)) (Y y))
                    (mps_sum_scal c mone (Y y) 1 (mps_sum_mone (Y y)))) as hs.
      refine (transport (mps_sum _ _) _ hs).
      rewrite (eisretr σ). cbn. unfold b. rewrite (eisretr τ).
      rewrite (h56 i α' k h h' y hyt). unfold c. cring_paths.
    - assert (hge : ~ (nat_add (mdeg α') k < q i)%nat).
      { intros lt. apply nh'. rewrite nat_add_succ_r. exact lt. }
      pose proof (leq_antisym h (fst geq_iff_not_lt hge)) as e.
      set (s := mlast_nz α'). assert (hl : mlast_nz α' = s) by reflexivity.
      clearbody s. destruct s as [l | []].
      2: { pose proof (mlast_nz_zero _ hl) as hz. rewrite hz in e. destruct (nk e). }
      pose proof (ck_hi_step α' l k (q i) (mlast_nz_pos α' l hl) e) as h'.
      rewrite (ck_hi_f_at_mid q τ σ f Ψ i α' k l h h' e hl).
      set (b := τ^-1 (i; (mdec l α'; (S k; h')))).
      set (c := mps_deriv n' l (Ψ (i; (mdec l α'; (S k; h')))) (fun _ => 0%nat)).
      pose proof (mps_sum_plus _ _ (Y y) _ _ (mps_sum_mvar (σ^-1 (ck_p l b)) (Y y))
                    (mps_sum_scal c mone (Y y) 1 (mps_sum_mone (Y y)))) as hs.
      refine (transport (mps_sum _ _) _ hs).
      rewrite (eisretr σ). cbn. unfold b. rewrite (eisretr τ).
      rewrite (ck_hu_57 i α' k l h h' hl y hy). unfold c. cring_paths.
  Qed.

  (** Uniqueness at one point: the coefficients of a solution in the form of
      [cauchy_kowalevski_higher] are [ck_hi_coef], those of the solution built there. *)
  Theorem ck_hi_unique (x : ck_hi_ix n' q) : v x = ck_hi_coef q τ σ f Ψ x.
  Proof.
    destruct (ck_hi_data_hyps q Q hQ M r hM hr f hfM ψ hψ) as [[[hMQ hrQ] hfQ] hψQ].
    destruct ck_hu_half as [h2 h2t].
    set (MQ := MultiDerivIter.mps_bd r M Q) in *.
    set (rQ := MultiDerivIter.mps_rad r Q) in *.
    destruct (ck_init_half MQ rQ hMQ hrQ) as [_ hK].
    pose proof (Rlt_le_incl _ _ hK). pose proof (Rlt_le_incl _ _ hrQ).
    pose proof (Rlt_le_incl _ _ hMQ).
    assert (hMg : 0 < MQ + rQ + (MQ + MQ / (rQ - rQ / 2))) by linarith.
    assert (hψg : forall a β, Rabs (Ψ (τ a) β) * pow rQ (mdeg β)
                              ≤ MQ + rQ + (MQ + MQ / (rQ - rQ / 2))).
    { intros a β. pose proof (hψQ (τ a) β). linarith. }
    assert (hv2 : forall a α, Rabs (v (τ a) α) * pow (t / 2) (mdeg α) ≤ C).
    { intros a α. refine (Rle_trans _ _ _ _ (hvC (τ a) α)).
      apply Rmult_le_compat_l; [exact (Rabs_pos _) |].
      exact (pow_incr _ _ _ (Rlt_le_incl _ _ h2) (Rlt_le_incl _ _ h2t)). }
    assert (heq : forall a y, D y < t / 2 -> mps_sum (g a) (Y y) (P (τ a) (inr tt) y)).
    { intros a y hy. pose proof (ck_hu_slot (τ a) y hy) as hs.
      rewrite (eissect τ a) in hs. exact hs. }
    apply path_forall; intros α.
    pose proof (ck_init_unique σ _ rQ hMg hrQ g (ck_hi_f_bound q τ σ MQ rQ hMQ hrQ f hfQ Ψ hψQ)
                  (fun a => Ψ (τ a)) hψg (fun a => v (τ a)) C (t / 2) h2 hv2
                  (fun a => U (τ a)) (fun a => P (τ a))
                  (fun a y hy => hU (τ a) y (Rlt_trans _ _ _ hy h2t))
                  (fun a j y hy => hP (τ a) j y (Rlt_trans _ _ _ hy h2t)) heq
                  (fun a y hy hn => h0 (τ a) y (Rlt_trans _ _ _ hy h2t) hn) (τ^-1 x) α) as hu.
    cbn beta in hu. rewrite (eisretr τ x) in hu. exact hu.
  Qed.

End HigherUnique.
