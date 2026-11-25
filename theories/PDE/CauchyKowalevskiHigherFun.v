(** Higher-order Cauchy–Kowalevski at one point with the right sides given as functions
    (docs/hints/28-pde.md, The Cauchy–Kowalevski theorem by majorants, sub-node (h2c1)).
    [CauchyKowalevskiHigherSolve.cauchy_kowalevski_higher] and
    [CauchyKowalevskiHigherUnique.ck_hi_unique] state the equation through the sum of a
    family [f_i] at the unknowns less their values at [0]. Here [F_i] is a function on
    [R^N] whose expansion at the initial values [w_0] is [f_i], and the equation reads
    [∂_n U_(i,(α',q i)) (y) = F_i (y, U (y), ∂' U (y))]: a solution exists near [0]
    ([cauchy_kowalevski_higher_fun]) and a solution given by bounded families has the
    coefficients [ck_hi_coef] ([ck_hi_unique_fun]). Both need the arguments of [F_i]
    within the radius of its expansion, which holds near [0]: the arguments less [w_0] are
    sums of families without constant term ([ck_iu_small]), and such sums are as small
    as wanted near [0] ([ck_sum_small]).

    Original, for T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya theorem
    (McGill, 2011), Corollary 20, p. 11, at one point of [Ω], existence and uniqueness.
    Differences: real variables in place of complex ones; the order of [u_i] is
    [q i + 1]; [F_i] is given with one expansion, at the initial values, and the data by
    bounded families; the uniqueness is among solutions given by bounded families of
    coefficients; and the solution is found near one initial point.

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
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import SeriesValue.
From Quince.Analysis Require Import PartialIncrement.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiDerivComm.
From Quince.Analysis Require Import MultiMajorant.
From Quince.Analysis Require Import MultiMultBound.
From Quince.Analysis Require Import MultiSliceScale.
From Quince.Analysis Require Import MultiZeroExt.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiZero.
From Quince.PDE Require Import CauchyKowalevskiSums.
From Quince.PDE Require Import CauchyKowalevskiUnique.
From Quince.PDE Require Import CauchyKowalevskiGeneral.
From Quince.PDE Require Import CauchyKowalevskiInitial.
From Quince.PDE Require Import CauchyKowalevskiInitialUnique.
From Quince.PDE Require Import CauchyKowalevskiHigher.
From Quince.PDE Require Import CauchyKowalevskiHigherData.
From Quince.PDE Require Import CauchyKowalevskiHigherCoef.
From Quince.PDE Require Import CauchyKowalevskiHigherSolve.
From Quince.PDE Require Import CauchyKowalevskiHigherUnique.
Local Open Scope hierarchy_scope.

(** * 1. Small sums near [0] *)

(** Families with [|a_α| t^|α| ≤ K] and no constant term sum to at most [η] on one
    diamond [Σ |x_i| < c], whatever the family. *)
Lemma ck_sum_small `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (t K : R)
  (ht : 0 < t) (hK : 0 ≤ K) (η : R) (hη : 0 < η)
  : {c : R & ((0 < c) * (forall a : (Fin n -> nat) -> R,
       (forall α, Rabs (a α) * pow t (mdeg α) ≤ K) ->
       (forall δ, mdeg δ = 0%nat -> a δ = 0) ->
       forall x s, sum_fin n (fun i => Rabs (x i)) < c -> mps_sum a x s -> Rabs s ≤ η))%type}.
Proof.
  destruct (ck_init_half 1 t Rlt_0_1 ht) as [[h2 h2t] _].
  pose proof (INR_nonneg n) as hn.
  assert (hn1 : 0 < 2 * (INR n + 1)) by linarith.
  set (k := t / 2 / (2 * (INR n + 1))).
  assert (hk : 0 < k) by exact (Rmult_lt_0_compat _ _ h2 (Rinv_pos _ hn1)).
  pose proof (ck_unique_point_lt (n' := 0%nat) (N := n) (t / 2) h2 0 t ht (fun _ => k)
                (fun _ => Rlt_le_incl _ _ hk) (fun _ => Rle_refl _)) as hD.
  assert (h2D : 2 * sum_fin n (fun i => Rabs ((fun _ => k) i)) ≤ t).
  { pose proof (Rhalf_sum t). cbn beta in hD |- *. linarith. }
  assert (hKη : 0 < η + 2 * K) by linarith.
  set (lam := η / (η + 2 * K)).
  assert (hl0 : 0 < lam) by exact (Rmult_lt_0_compat _ _ hη (Rinv_pos _ hKη)).
  assert (hl1 : lam ≤ 1) by (refine (OrderedSquares.div_le_of_le_mult _ _ _ hKη _); linarith).
  assert (hlK : lam * (2 * K) ≤ η).
  { assert (e8 : lam * (2 * K) = η * (2 * K) / (η + 2 * K)) by (unfold lam; cring_paths).
    rewrite e8. refine (OrderedSquares.div_le_of_le_mult _ _ _ hKη _).
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hη) (Rlt_le_incl _ _ hη)).
    assert (e9 : η * (η + 2 * K) = η * η + η * (2 * K)) by cring_paths. rewrite e9. linarith. }
  exists (lam * k). split; [exact (Rmult_lt_0_compat _ _ hl0 hk) |].
  intros a hb h0 x s hx hs.
  destruct (mps_abs_cv_half a t K ht hb (fun _ => k) h2D) as [S [hS hSK]].
  destruct (mps_sum_scale_le (fun α => Rabs (a α)) (fun α => Rabs_pos _)
              (fun δ hδ => transport (fun z => Rabs z = 0) (h0 δ hδ)^ Rabs_R0)
              (fun _ => Rabs k) (fun _ => Rabs_pos _) S hS lam (Rlt_le_incl _ _ hl0) hl1)
    as [l' [[hl' _] hl'S]].
  assert (hxk : forall i, Rabs (x i) ≤ lam * Rabs k).
  { intros i. rewrite (Rabs_right _ (Rlt_le_incl _ _ hk)).
    pose proof (Rabs_le_sum_fin_abs x i). linarith. }
  pose proof (mps_majorises_sum_le (fun α => Rabs (a α)) a (fun _ => lam * Rabs k) l' x
                (fun α => Rle_refl _) hl' hxk s hs) as h1.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hl0) hSK). linarith.
Qed.

(** * 2. The arguments of a first-order system near [0] *)

Section Small.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat}
    (σ : Fin N <~> ck_slot n' m) (M r : R) (hM : 0 < M) (hr : 0 < r)
    (ψ : Fin m -> (Fin n' -> nat) -> R)
    (hψ : forall k β, Rabs (ψ k β) * pow r (mdeg β) ≤ M)
    (v : Fin m -> (Fin (S n') -> nat) -> R) (C t : R) (ht : 0 < t)
    (hvC : forall j α, Rabs (v j α) * pow t (mdeg α) ≤ C)
    (U : Fin m -> (Fin (S n') -> R) -> R) (P : Fin m -> Fin (S n') -> (Fin (S n') -> R) -> R)
    (hU : forall j x, sum_fin (S n') (fun i => Rabs (x i)) < t -> mps_sum (v j) x (U j x))
    (hP : forall j i x, sum_fin (S n') (fun i => Rabs (x i)) < t -> rpartial (U j) x i (P j i x))
    (h0 : forall j x, sum_fin (S n') (fun i => Rabs (x i)) < t -> x (inr tt) = 0 ->
       mps_sum (ψ j) (fun i : Fin n' => x (inl i)) (U j x)).

  Local Notation D x := (sum_fin (S n') (fun i => Rabs (x i))).
  Local Notation y x := (fun i : Fin n' => x (inl i)).
  Local Notation t' := (Rmin t (r / 2)).
  Local Notation w := (fun j α => v j α - mps_zext (ψ j) α).
  Local Notation W := (fun j x => U j x - series_value (fun d => mhom (ψ j) d (y x))).

  (** The arguments [(x, U − ψ (0), ∂' U − ∂' ψ (0))] of [cauchy_kowalevski_initial]'s
      right sides are at most [η] in each slot near [0]. *)
  Lemma ck_iu_small (η : R) (hη : 0 < η)
    : {c : R & ((0 < c) * (c ≤ t) * (forall x, D x < c -> forall s,
         Rabs (ck_arg x (fun k => U k x - ψ k (fun _ => 0%nat))
                 (fun l k => P k (inl l) x - mps_deriv n' l (ψ k) (fun _ => 0%nat)) (σ s))
         ≤ η))%type}.
  Proof.
    destruct (ck_iu_t' M r hM hr t ht) as [[h0' ht'] ht'r].
    destruct (ck_init_half M r hM hr) as [[h2 h2r] hK].
    destruct (ck_init_half 1 η Rlt_0_1 hη) as [[hη2 _] _].
    pose proof (ck_half_lt t' h0') as hht.
    destruct (ck_unique_inner_small σ r hr w (C + M) t' h0'
                (ck_iu_bound M r hM hr ψ hψ v C t ht hvC) W
                (fun j z hz => ck_iu_sum M r hM hr ψ hψ v t ht U hU j z hz)
                (fun j z hz hn => ck_iu_data M r hM hr ψ hψ t ht U h0 j z hz hn) (η / 2) hη2)
      as [c1 [[hc1 hc1t] [ρy [[hρs hρ0] hρη]]]].
    assert (hMd : 0 ≤ M + M / (r - r / 2))
      by (pose proof (Rlt_le_incl _ _ hK); pose proof (Rlt_le_incl _ _ hM); linarith).
    destruct (ck_sum_small (n := n') (r / 2) _ h2 hMd (η / 2) hη2) as [c2 [hc2 hsm]].
    exists (Rmin c1 c2).
    refine ((Rmin_pos _ _ hc1 hc2, _), fun x hx s => _).
    { pose proof (Rmin_l c1 c2). linarith. }
    pose proof (Rmin_l c1 c2). pose proof (Rmin_r c1 c2).
    assert (hx1 : D x < t' / 2) by linarith.
    assert (eD : D x = sum_fin n' (fun i => Rabs (y x i)) + Rabs (x (inr tt))) by reflexivity.
    pose proof (Rabs_pos (x (inr tt))).
    assert (hy2 : sum_fin n' (fun i => Rabs (y x i)) < c2) by linarith.
    assert (hyr : sum_fin n' (fun i => Rabs (y x i)) < r / 2) by linarith.
    set (Yw := ck_arg x (fun k => W k x)
                 (fun l k => P k (inl l) x
                             - series_value (fun d => mhom (mps_deriv n' l (ψ k)) d (y x))) (σ s)).
    assert (hw : Rabs Yw ≤ η / 2).
    { refine (Rle_trans _ _ _ _ (hρη s)).
      refine (mps_majorises_sum_le (fun δ => Rabs (ck_inner σ w s δ)) (ck_inner σ w s)
                (fun _ => c1) (ρy s) x (fun δ => Rle_refl _) (hρs s) (fun i => _) _
                (ck_iu_arg_sum σ M r hM hr ψ hψ v C t ht hvC U P hU hP s x hx1)).
      pose proof (Rabs_le_sum_fin_abs x i). linarith. }
    assert (hd : Rabs (ck_init_D σ ψ (y x) s) ≤ η / 2).
    { refine (hsm (ck_init_d σ ψ s) (ck_init_d_bound σ M r hM hr ψ hψ s) (fun δ hδ => _) (y x)
                _ hy2 (ck_init_D_sum σ M r hM hr ψ hψ (y x) hyr s)).
      refine (ck_init_d_low σ ψ s δ _). rewrite hδ. exact (leq_refl 1). }
    assert (eY : ck_arg x (fun k => U k x - ψ k (fun _ => 0%nat))
                   (fun l k => P k (inl l) x - mps_deriv n' l (ψ k) (fun _ => 0%nat)) (σ s)
                 = Yw + ck_init_D σ ψ (y x) s).
    { unfold Yw, ck_init_D. destruct (σ s) as [l | k | l k]; cbn; cring_paths. }
    rewrite eY. pose proof (Rabs_triang Yw (ck_init_D σ ψ (y x) s)). linarith.
  Qed.

End Small.

(** * 3. The equation through [F_i] *)

Section Fun.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m m' N : nat} (q : Fin m -> nat)
    (Q : nat) (hQ : forall i, (q i <= Q)%nat)
    (τ : Fin m' <~> ck_hi_ix n' q) (σ : Fin N <~> ck_slot n' m')
    (M r : R) (hM : 0 < M) (hr : 0 < r) (f : Fin m -> (Fin N -> nat) -> R)
    (hfM : forall i β, Rabs (f i β) * pow r (mdeg β) ≤ M)
    (ψ : Fin m -> nat -> (Fin n' -> nat) -> R)
    (hψ : forall i k β, Rabs (ψ i k β) * pow r (mdeg β) ≤ M)
    (F : Fin m -> (Fin N -> R) -> R).

  Local Notation D y := (sum_fin (S n') (fun i => Rabs (y i))).
  Local Notation Ψ := (ck_hi_data ψ).
  (** The initial values [w_0]: [0] in the variables, [ψ (0)] and [∂' ψ (0)] in the
      unknowns. *)
  Local Notation w0
    := (fun s => ck_arg (fun _ => 0) (fun a => Ψ (τ a) (fun _ => 0%nat))
                   (fun l a => mps_deriv n' l (Ψ (τ a)) (fun _ => 0%nat)) (σ s)).
  (** The arguments of [F_i] at [y], and the same less [w_0]. *)
  Local Notation A U P y
    := ((fun s => ck_arg y (fun a => U (τ a) y%function)
                    (fun l a => P (τ a) (inl l) y%function) (σ s)))%hierarchy.
  Local Notation Y U P y
    := ((fun s => ck_arg y (fun a => U (τ a) y%function - Ψ (τ a) (fun _ => 0%nat))
                    (fun l a => P (τ a) (inl l) y%function
                                - mps_deriv n' l (Ψ (τ a)) (fun _ => 0%nat))
                    (σ s)))%hierarchy.

  (** [F_i] has the expansion [f_i] of radius [r] at [w_0]. *)
  Context (hF : forall i h, sum_fin N (fun s => Rabs (h s)) < r ->
             mps_sum (f i) h (F i (fun s => w0 s + h s))).

  Lemma ck_hi_arg_split (U : ck_hi_ix n' q -> (Fin (S n') -> R) -> R)
    (P : ck_hi_ix n' q -> Fin (S n') -> (Fin (S n') -> R) -> R) (y : Fin (S n') -> R)
    : A U P y = (fun s => w0 s + Y U P y s).
  Proof.
    apply path_forall; intros s. cbn beta. destruct (σ s) as [l | k | l k]; cbn; cring_paths.
  Qed.

  (** The constants of the first-order system: its data are bounded by [M_g] at [r_Q]. *)
  Local Notation MQ := (MultiDerivIter.mps_bd r M Q).
  Local Notation rQ := (MultiDerivIter.mps_rad r Q).
  Local Notation Mg := (MQ + rQ + (MQ + MQ / (rQ - rQ / 2))).

  Lemma ck_hi_fun_consts
    : (0 < Mg) * (0 < rQ)
      * (forall a β, Rabs (Ψ (τ a) β) * pow rQ (mdeg β) ≤ Mg).
  Proof.
    destruct (ck_hi_data_hyps q Q hQ M r hM hr f hfM ψ hψ) as [[[hMQ hrQ] _] hψQ].
    destruct (ck_init_half MQ rQ hMQ hrQ) as [_ hK].
    pose proof (Rlt_le_incl _ _ hK). pose proof (Rlt_le_incl _ _ hrQ).
    pose proof (Rlt_le_incl _ _ hMQ).
    refine (_, hrQ, fun a β => _); [linarith |].
    pose proof (hψQ (τ a) β). linarith.
  Qed.

  (** Near [0], the arguments of [F_i] less [w_0] lie in the diamond of radius [r]. *)
  Lemma ck_hi_fun_small (v : ck_hi_ix n' q -> (Fin (S n') -> nat) -> R) (C t : R)
    (ht : 0 < t) (hvC : forall x α, Rabs (v x α) * pow t (mdeg α) ≤ C)
    (U : ck_hi_ix n' q -> (Fin (S n') -> R) -> R)
    (P : ck_hi_ix n' q -> Fin (S n') -> (Fin (S n') -> R) -> R)
    (hU : forall x y, D y < t -> mps_sum (v x) y (U x y))
    (hP : forall x j y, D y < t -> rpartial (U x) y j (P x j y))
    (h0 : forall x y, D y < t -> y (inr tt) = 0 -> mps_sum (Ψ x) (fun l => y (inl l)) (U x y))
    : {c : R & ((0 < c) * (c ≤ t)
         * (forall y, D y < c -> sum_fin N (fun s => Rabs (Y U P y s)) < r))%type}.
  Proof.
    destruct ck_hi_fun_consts as [[hMg hrQ] hψg].
    pose proof (INR_nonneg N) as hN.
    assert (hN1 : 0 < 2 * (INR N + 1)) by linarith.
    assert (hη : 0 < r / (2 * (INR N + 1))) by exact (Rmult_lt_0_compat _ _ hr (Rinv_pos _ hN1)).
    destruct (ck_iu_small σ Mg rQ hMg hrQ (fun a => Ψ (τ a)) hψg (fun a => v (τ a)) C t ht
                (fun a => hvC (τ a)) (fun a => U (τ a)) (fun a => P (τ a))
                (fun a => hU (τ a)) (fun a => hP (τ a)) (fun a => h0 (τ a)) _ hη)
      as [c [[hc hct] hsm]].
    exists c. refine ((hc, hct), fun y hy => _).
    pose proof (ck_unique_point_lt (n' := 0%nat) (N := N) r hr 0 r hr (fun s => Rabs (Y U P y s))
                  (fun s => Rabs_pos _) (fun s => hsm y hy s)) as h.
    exact (transport (fun g => sum_fin N g < r) (path_forall _ _ (fun s => Rabs_Rabsolu _)) h).
  Qed.

  (** Corollary 20 at one point, existence, with the right sides as functions: the
      solution of [cauchy_kowalevski_higher] on a smaller diamond, where the top
      derivative [∂_n U_(i,(α',q i))] is [F_i] at [y], the unknowns and their spatial
      derivatives. *)
  Theorem cauchy_kowalevski_higher_fun
    : {ε : R & ((0 < ε) *
       {U : ck_hi_ix n' q -> (Fin (S n') -> R) -> R &
        {P : ck_hi_ix n' q -> Fin (S n') -> (Fin (S n') -> R) -> R &
         ((forall x y, D y < ε -> mps_sum (ck_hi_coef q τ σ f Ψ x) y (U x y))
          * (forall x j y, D y < ε -> rpartial (U x) y j (P x j y))
          * (forall x y, D y < ε -> y (inr tt) = 0 ->
               mps_sum (Ψ x) (fun l => y (inl l)) (U x y))
          * (forall i α' h y, D y < ε -> P (i; (α'; (q i; h))) (inr tt) y = F i (A U P y))
          * (forall i α' k h h' y, D y < ε ->
               P (i; (α'; (k; h))) (inr tt) y = U (i; (α'; (S k; h'))) y)
          * (forall i α' k (l : Fin n') h h' y, D y < ε ->
               P (i; (α'; (k; h))) (inl l) y = U (i; (minc l α'; (k; h'))) y))%type}})%type}.
  Proof.
    destruct (cauchy_kowalevski_higher q Q hQ τ σ M r hM hr f hfM ψ hψ)
      as [ε [hε [U [P [[[[[hs hp] h0] h53] h56] hsp]]]]].
    destruct (ck_hi_data_hyps q Q hQ M r hM hr f hfM ψ hψ) as [[[hMQ hrQ] hfQ] hψQ].
    destruct (ck_hi_coef_bound q τ σ _ _ hMQ hrQ f hfQ Ψ hψQ) as [ρ [K [hρ hc]]].
    pose proof (Rmin_pos _ _ hε hρ) as ht.
    assert (hvC : forall x α, Rabs (ck_hi_coef q τ σ f Ψ x α) * pow (Rmin ε ρ) (mdeg α) ≤ K).
    { intros x α. refine (Rle_trans _ _ _ _ (hc x α)).
      exact (Rmult_le_compat_l _ _ _ (Rabs_pos _)
               (pow_incr _ _ _ (Rlt_le_incl _ _ ht) (Rmin_r ε ρ))). }
    pose proof (Rmin_l ε ρ) as hte.
    assert (hlt : forall y, D y < Rmin ε ρ -> D y < ε) by (intros y hy; linarith).
    destruct (ck_hi_fun_small _ K _ ht hvC U P (fun x y hy => hs x y (hlt y hy))
                (fun x j y hy => hp x j y (hlt y hy)) (fun x y hy => h0 x y (hlt y hy)))
      as [c [[hc0 hct] hsm]].
    assert (hlc : forall y, D y < c -> D y < ε) by (intros y hy; linarith).
    exists c. split; [exact hc0 |]. exists U, P.
    refine (_, _, _, _, _, _).
    - exact (fun x y hy => hs x y (hlc y hy)).
    - exact (fun x j y hy => hp x j y (hlc y hy)).
    - exact (fun x y hy => h0 x y (hlc y hy)).
    - intros i α' h y hy. rewrite ck_hi_arg_split.
      exact (infinite_sum_unique _ _ _ (h53 i α' h y (hlc y hy)) (hF i _ (hsm y hy))).
    - exact (fun i α' k h h' y hy => h56 i α' k h h' y (hlc y hy)).
    - exact (fun i α' k l h h' y hy => hsp i α' k l h h' y (hlc y hy)).
  Qed.

  (** Uniqueness at one point with the right sides as functions: a solution given by
      families with [|(v_x)_α| t^|α| ≤ C] has the coefficients [ck_hi_coef]. *)
  Theorem ck_hi_unique_fun (v : ck_hi_ix n' q -> (Fin (S n') -> nat) -> R) (C t : R)
    (ht : 0 < t) (hvC : forall x α, Rabs (v x α) * pow t (mdeg α) ≤ C)
    (U : ck_hi_ix n' q -> (Fin (S n') -> R) -> R)
    (P : ck_hi_ix n' q -> Fin (S n') -> (Fin (S n') -> R) -> R)
    (hU : forall x y, D y < t -> mps_sum (v x) y (U x y))
    (hP : forall x j y, D y < t -> rpartial (U x) y j (P x j y))
    (h0 : forall x y, D y < t -> y (inr tt) = 0 -> mps_sum (Ψ x) (fun l => y (inl l)) (U x y))
    (h53 : forall i α' h y, D y < t -> P (i; (α'; (q i; h))) (inr tt) y = F i (A U P y))
    (h56 : forall i α' k h h' y, D y < t ->
       P (i; (α'; (k; h))) (inr tt) y = U (i; (α'; (S k; h'))) y)
    (hsp : forall i α' k (l : Fin n') h h' y, D y < t ->
       P (i; (α'; (k; h))) (inl l) y = U (i; (minc l α'; (k; h'))) y)
    (x : ck_hi_ix n' q)
    : v x = ck_hi_coef q τ σ f Ψ x.
  Proof.
    destruct (ck_hi_fun_small v C t ht hvC U P hU hP h0) as [c [[hc0 hct] hsm]].
    assert (hlc : forall y, D y < c -> D y < t) by (intros y hy; linarith).
    assert (hvc : forall x α, Rabs (v x α) * pow c (mdeg α) ≤ C).
    { intros x' α. refine (Rle_trans _ _ _ _ (hvC x' α)).
      exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) (pow_incr _ _ _ (Rlt_le_incl _ _ hc0) hct)). }
    refine (ck_hi_unique q Q hQ τ σ M r hM hr f hfM ψ hψ v C c hc0 hvc U P
              (fun x y hy => hU x y (hlc y hy)) (fun x j y hy => hP x j y (hlc y hy))
              (fun x y hy => h0 x y (hlc y hy)) (fun i α' h y hy => _)
              (fun i α' k h h' y hy => h56 i α' k h h' y (hlc y hy))
              (fun i α' k l h h' y hy => hsp i α' k l h h' y (hlc y hy)) x).
    rewrite (h53 i α' h y (hlc y hy)), ck_hi_arg_split. exact (hF i _ (hsm y hy)).
  Qed.

End Fun.
