(** The solution of the first-order system of a higher-order Cauchy–Kowalevski problem
    (docs/hints/28-pde.md, The Cauchy–Kowalevski theorem by majorants, sub-node (h1c2c2))
    read on its coefficients. The unknown [U_x] of
    [CauchyKowalevskiHigher.cauchy_kowalevski_higher_system] is the sum of the formal
    solution plus the datum [ψ_x] in the spatial variables; [ck_hi_coef x] is that family
    in all [n] variables, the datum placed at [α_n = 0] by [MultiZeroExt.mps_zext]. It is
    bounded on some polydisc ([ck_hi_coef_bound]). Given functions [U], [P] with the
    properties that theorem gives, on a smaller diamond [U_x] is the sum of [ck_hi_coef x]
    ([ck_hi_coef_sum]) and [P_x j] the sum of its termwise derivative along [x_j]
    ([ck_hi_coef_partial]); so, by uniqueness of coefficients
    ([MultiIdentity.mps_unique]), the equations (56) and (57) and the initial values are
    identities of coefficient families ([ck_hi_coef_low], [ck_hi_coef_mid],
    [ck_hi_coef_init]).

    Original, for T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya theorem
    (McGill, 2011), proof of Corollary 20, (56)–(57), p. 11. The notes do not argue on
    coefficients; this is the first half of the step that the solution of (55)–(57)
    has [u_(α,i) = ∂^α u_i], which they do not show.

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
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import PartialIncrement.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiIndexStep.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiPartial.
From Quince.Analysis Require Import MultiIdentity.
From Quince.Analysis Require Import MultiSliceScale.
From Quince.Analysis Require Import MultiZeroExt.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiZero.
From Quince.PDE Require Import CauchyKowalevskiData.
From Quince.PDE Require Import CauchyKowalevskiInitial.
From Quince.PDE Require Import CauchyKowalevskiHigher.
Local Open Scope hierarchy_scope.

(** * 1. The coefficient families *)

(** The coefficients of [U_x]: the formal solution of the system at [x] plus [ψ_x] placed
    at [α_n = 0]. *)
Definition ck_hi_coef `{lem : ExcludedMiddle} `{ua : Univalence} {n' m m' N : nat} (q : Fin m -> nat) (τ : Fin m' <~> ck_hi_ix n' q)
  (σ : Fin N <~> ck_slot n' m') (f : Fin m -> (Fin N -> nat) -> R)
  (ψ : ck_hi_ix n' q -> (Fin n' -> nat) -> R) (x : ck_hi_ix n' q)
  : (Fin (S n') -> nat) -> R
  := fun β => ck_coef σ (ck_data_f (fun l => σ^-1 (ck_z (inl l)))
                         (ck_init_d σ (fun a => ψ (τ a))) (ck_hi_f q τ τ^-1 σ^-1 f ψ))
                (τ^-1 x) β
              + mps_zext (ψ x) β.

(** Off [α_n = 0] the datum adds nothing. *)
Example ck_hi_coef_off `{lem : ExcludedMiddle} `{ua : Univalence} {n' m m' N : nat} (q : Fin m -> nat) (τ : Fin m' <~> ck_hi_ix n' q)
  (σ : Fin N <~> ck_slot n' m') (f : Fin m -> (Fin N -> nat) -> R)
  (ψ : ck_hi_ix n' q -> (Fin n' -> nat) -> R) (x : ck_hi_ix n' q) (β : Fin n' -> nat)
  : ck_hi_coef q τ σ f ψ x (fin_snoc β 1%nat)
    = ck_coef σ (ck_data_f (fun l => σ^-1 (ck_z (inl l)))
                   (ck_init_d σ (fun a => ψ (τ a))) (ck_hi_f q τ τ^-1 σ^-1 f ψ))
        (τ^-1 x) (fin_snoc β 1%nat) + 0
  := idpath.

Section Bound.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m m' N : nat} (q : Fin m -> nat)
    (τ : Fin m' <~> ck_hi_ix n' q) (σ : Fin N <~> ck_slot n' m')
    (M r : R) (hM : 0 < M) (hr : 0 < r) (f : Fin m -> (Fin N -> nat) -> R)
    (hfM : forall i β, Rabs (f i β) * pow r (mdeg β) ≤ M)
    (ψ : ck_hi_ix n' q -> (Fin n' -> nat) -> R)
    (hψ : forall x β, Rabs (ψ x β) * pow r (mdeg β) ≤ M).

  Local Notation Fd := (ck_data_f (fun l => σ^-1 (ck_z (inl l)))
                          (ck_init_d σ (fun a => ψ (τ a))) (ck_hi_f q τ τ^-1 σ^-1 f ψ)).

  (** Under the hypotheses of [cauchy_kowalevski_higher_system], the families
      [ck_hi_coef x] have one bound on some polydisc. *)
  Theorem ck_hi_coef_bound
    : {ρ : R & {K : R & ((0 < ρ)
       * (forall x β, Rabs (ck_hi_coef q τ σ f ψ x β) * pow ρ (mdeg β) ≤ K))%type}}.
  Proof.
    destruct (ck_init_half M r hM hr) as [_ hK].
    pose proof (Rlt_le_incl _ _ hK). pose proof (Rlt_le_incl _ _ hr).
    pose proof (Rlt_le_incl _ _ hM).
    assert (hMg : 0 < M + r + (M + M / (r - r / 2))) by linarith.
    assert (hψg : forall a β, Rabs (ψ (τ a) β) * pow r (mdeg β)
                              ≤ M + r + (M + M / (r - r / 2))).
    { intros a β. pose proof (hψ (τ a) β). linarith. }
    destruct (ck_init_coef_bound σ _ r hMg hr (ck_hi_f q τ τ^-1 σ^-1 f ψ)
                (ck_hi_f_bound q τ σ M r hM hr f hfM ψ hψ) (fun a => ψ (τ a)) hψg)
      as [t [K [ht hKt]]].
    pose proof (Rmin_pos _ _ ht hr) as hρ.
    exists (Rmin t r), (K + M). split; [exact hρ |].
    intros x β. unfold ck_hi_coef.
    pose proof (pow_incr _ _ (mdeg β) (Rlt_le_incl _ _ hρ) (Rmin_l t r)) as p1.
    pose proof (pow_incr _ _ (mdeg β) (Rlt_le_incl _ _ hρ) (Rmin_r t r)) as p2.
    pose proof (pow_le (Rmin t r) (mdeg β) (Rlt_le_incl _ _ hρ)) as hP.
    pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (ck_coef σ Fd (τ^-1 x) β)) p1) as h1.
    pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (mps_zext (ψ x) β)) p2) as h2.
    pose proof (hKt (τ^-1 x) β) as h3.
    pose proof (mps_zext_bound (ψ x) r M (Rlt_le_incl _ _ hM) (hψ x) β) as h4.
    pose proof (Rmult_le_compat_r _ _ _ hP (Rabs_triang (ck_coef σ Fd (τ^-1 x) β)
                                             (mps_zext (ψ x) β))) as h5.
    linarith.
  Qed.

End Bound.

(** * 2. The equations on coefficients *)

Section Coef.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m m' N : nat} (q : Fin m -> nat)
    (τ : Fin m' <~> ck_hi_ix n' q) (σ : Fin N <~> ck_slot n' m')
    (f : Fin m -> (Fin N -> nat) -> R) (ψ : ck_hi_ix n' q -> (Fin n' -> nat) -> R)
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

  Lemma ck_hi_coef_sum (x : ck_hi_ix n' q) (y : Fin (S n') -> R) (hy : D y < ε)
    : mps_sum (c x) y (U x y).
  Proof.
    destruct (hs x y hy) as [W [V [[hW hV] eU]]]. rewrite eU.
    exact (mps_sum_plus _ _ y _ _ hW (mps_sum_zext (ψ x) y V hV)).
  Qed.

  Lemma ck_hi_R0 : (0 < R0) * (R0 ≤ ε) * (R0 ≤ ρ / 2) * (0 < ρ / 2) * (ρ / 2 < ρ).
  Proof.
    destruct (ck_init_half 1 ρ Rlt_0_1 hρ) as [[h2 h2r] _].
    exact (Rmin_pos _ _ hε h2, Rmin_l ε (ρ / 2), Rmin_r ε (ρ / 2), h2, h2r).
  Qed.

  (** [P_x j] is the sum of the termwise derivative of [ck_hi_coef x] along [x_j]. *)
  Lemma ck_hi_coef_partial (x : ck_hi_ix n' q) (j : Fin (S n')) (y : Fin (S n') -> R)
    (hy : D y < R0)
    : mps_sum (mps_deriv (S n') j (c x)) y (P x j y).
  Proof.
    destruct ck_hi_R0 as [[[[h0' hε'] hρ'] h2] h2r].
    pose proof (mps_deriv_coef_bound (c x) ρ K (ρ / 2) h2 h2r (hc x) j) as hb'.
    destruct (mps_sum_fun (mps_deriv (S n') j (c x)) (ρ / 2)
                (fun z hz => mps_cv _ (ρ / 2) _ h2 hb' z hz)) as [G hG].
    assert (hbR : forall α, Rabs (c x α) * pow R0 (mdeg α) ≤ K).
    { intros α. refine (Rle_trans _ _ _ _ (hc x α)).
      refine (Rmult_le_compat_l _ _ _ (Rabs_pos _)
                (pow_incr _ _ _ (Rlt_le_incl _ _ h0') _)). linarith. }
    pose proof (mps_partial (c x) R0 K h0' hbR j (U x) G
                  (fun z hz => ck_hi_coef_sum x z (Rlt_le_trans _ _ _ hz hε'))
                  (fun z hz => hG z (Rlt_le_trans _ _ _ hz hρ')) y hy) as hpart.
    rewrite <- (uniqueness_limite _ _ _ _ hpart (hp x j y (Rlt_le_trans _ _ _ hy hε'))).
    exact (hG y (Rlt_le_trans _ _ _ hy hρ')).
  Qed.

  Lemma ck_hi_coef_eq (a b : (Fin (S n') -> nat) -> R) (F : (Fin (S n') -> R) -> R)
    (ha : forall y, D y < R0 -> mps_sum a y (F y)) (hb : forall y, D y < R0 -> mps_sum b y (F y))
    : a = b.
  Proof.
    destruct ck_hi_R0 as [[[[h0' _] _] _] _].
    exact (path_forall _ _ (mps_unique a b R0 h0' F ha hb)).
  Qed.

  (** (56) on coefficients: [∂_n c_(i,(α',k)) = c_(i,(α',k+1))] when [|α'| + k < q i]. *)
  Theorem ck_hi_coef_low (i : Fin m) (α' : Fin n' -> nat) (k : nat)
    (h : (nat_add (mdeg α') k <= q i)%nat) (h' : (nat_add (mdeg α') (S k) <= q i)%nat)
    : mps_deriv (S n') (inr tt) (c (i; (α'; (k; h)))) = c (i; (α'; (S k; h'))).
  Proof.
    destruct ck_hi_R0 as [[[[_ hε'] _] _] _].
    refine (ck_hi_coef_eq _ _ (U (i; (α'; (S k; h')))) (fun y hy => _) (fun y hy => _)).
    - rewrite <- (h56 i α' k h h' y (Rlt_le_trans _ _ _ hy hε')).
      exact (ck_hi_coef_partial _ (inr tt) y hy).
    - exact (ck_hi_coef_sum _ y (Rlt_le_trans _ _ _ hy hε')).
  Qed.

  (** (57) on coefficients: [∂_n c_(i,(α',k)) = ∂_ℓ c_(i,(α' − e_ℓ,k+1))] when
      [|α'| + k = q i] and [ℓ = mlast_nz α']. *)
  Theorem ck_hi_coef_mid (i : Fin m) (α' : Fin n' -> nat) (k : nat) (l : Fin n')
    (h : (nat_add (mdeg α') k <= q i)%nat)
    (h' : (nat_add (mdeg (mdec l α')) (S k) <= q i)%nat)
    (e : nat_add (mdeg α') k = q i) (hl : mlast_nz α' = inl l)
    : mps_deriv (S n') (inr tt) (c (i; (α'; (k; h))))
      = mps_deriv (S n') (inl l) (c (i; (mdec l α'; (S k; h')))).
  Proof.
    destruct ck_hi_R0 as [[[[_ hε'] _] _] _].
    refine (ck_hi_coef_eq _ _ (P (i; (mdec l α'; (S k; h')))  (inl l))
              (fun y hy => _) (fun y hy => _)).
    - rewrite <- (h57 i α' k l h h' e hl y (Rlt_le_trans _ _ _ hy hε')).
      exact (ck_hi_coef_partial _ (inr tt) y hy).
    - exact (ck_hi_coef_partial _ (inl l) y hy).
  Qed.

  (** The initial values on coefficients: [c_x] at [α_n = 0] is [ψ_x]. *)
  Theorem ck_hi_coef_init (x : ck_hi_ix n' q) (β : Fin n' -> nat)
    : c x (fin_snoc β 0%nat) = ψ x β.
  Proof.
    destruct ck_hi_R0 as [[[[h0' hε'] _] _] _].
    assert (hD : forall y' : Fin n' -> R, sum_fin n' (fun i => Rabs (y' i)) < R0 ->
                   D (fin_snoc y' 0) < ε).
    { intros y' hy'. change (sum_fin n' (fun i => Rabs (y' i)) + Rabs 0 < ε).
      rewrite Rabs_R0. assert (e0 : forall z : R, z + 0 = z) by (intros z; cring_paths).
      rewrite e0. exact (Rlt_le_trans _ _ _ hy' hε'). }
    refine (mps_unique (fun β' => c x (fin_snoc β' 0%nat)) (ψ x) R0 h0'
              (fun y' => U x (fin_snoc y' 0)) (fun y' hy' => _) (fun y' hy' => _) β).
    - exact (mps_sum_slice (c x) (fin_snoc y' 0) idpath _ (ck_hi_coef_sum x _ (hD y' hy'))).
    - exact (h0 x (fin_snoc y' 0) (hD y' hy') idpath).
  Qed.

End Coef.
