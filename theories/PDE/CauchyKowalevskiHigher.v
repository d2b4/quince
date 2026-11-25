(** The first-order system of a higher-order Cauchy–Kowalevski problem (docs/hints/28-pde.md,
    The Cauchy–Kowalevski theorem by majorants, sub-node (h1c2a)). The order of [u_i] in
    [∂_n] is [S (q i)]; the unknowns [u_(α,i)] stand for [∂^α u_i], [|α| ≤ q i], with
    [α = (α', k)], [α'] the spatial part and [k = α_n], indexed by [ck_hi_ix] and numbered
    by an equivalence [τ] with [Fin m']. The right side of [∂_n u_(α,i)] ([ck_hi_f]) is
    - [f_i] when [k = q i], Gantumur's (55);
    - the unknown [u_((α', k + 1), i)] when [|α| < q i], (56);
    - [∂_ℓ u_((α' − e_ℓ, k + 1), i)] when [|α| = q i] and [k < q i], with [ℓ] the last
      index where [α' ≠ 0] ([MultiIndexStep.mlast_nz]), (57);
    each slot shifted by its value at [0], since [cauchy_kowalevski_initial] evaluates the
    right sides at [(x, U − ψ (0), ∂' U − ∂' ψ (0))]. [cauchy_kowalevski_higher_system]
    solves the system by [CauchyKowalevskiInitial.cauchy_kowalevski_initial], for data [ψ_x]
    on the unknowns given as families with [|(ψ_x)_β| r^|β| ≤ M].

    Original, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), proof of Corollary 20, (55)–(57), p. 11: the reduction to first
    order, at one point, over [R]. It does not prove Corollary 20: the data are not yet
    those of (54), and the solution is not yet shown to have [u_(α,i) = ∂^α u_(0,i)].
    The right side [f_i] takes the unknowns and their first spatial derivatives, that is the
    derivatives [∂^γ u_j] with [|γ| ≤ q_j + 1] and [γ_n ≤ q_j]; the notes ask only that
    [f_i] not depend on [∂_n^(q_i + 1) u_i], which (55) does not reduce when [f_i] depends
    on [∂_n^(q_j + 1) u_j] for some [j ≠ i].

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
From Quince.Analysis Require Import MultiPartial.
From Quince.Analysis Require Import MultiVar.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiSums.
From Quince.PDE Require Import CauchyKowalevskiZero.
From Quince.PDE Require Import CauchyKowalevskiUnique.
From Quince.PDE Require Import CauchyKowalevskiData.
From Quince.PDE Require Import CauchyKowalevskiInitial.
From Quince.PDE Require Import CauchyKowalevskiOdeHigher.
Local Open Scope hierarchy_scope.

(** * 1. The unknowns and the right sides *)

(** The unknowns [u_(α,i)], [α = (α', k)] with [|α'| + k ≤ q i]. *)
Definition ck_hi_ix (n' : nat) {m : nat} (q : Fin m -> nat) : Type
  := {i : Fin m & {α' : Fin n' -> nat & {k : nat & (nat_add (mdeg α') k <= q i)%nat}}}.

Lemma ck_hi_lt_succ {a k b : nat} (h : (nat_add a k < b)%nat) : (nat_add a (S k) <= b)%nat.
Proof. rewrite nat_add_succ_r. exact h. Qed.

Lemma ck_hi_step {n' : nat} (α' : Fin n' -> nat) (l : Fin n') (k b : nat)
  (hl : (0 < α' l)%nat) (e : nat_add (mdeg α') k = b)
  : (nat_add (mdeg (mdec l α')) (S k) <= b)%nat.
Proof.
  rewrite nat_add_succ_r.
  change (nat_add (S (mdeg (mdec l α'))) k <= b)%nat.
  rewrite (mdeg_mdec α' l hl), e. exact (leq_refl b).
Qed.

(** The right side of [∂_n u_x]: [f_i] when [k = q i]; the variable at the slot
    [u_((α', k + 1), i)] plus [ψ] of that unknown at [0] when [|α| < q i]; and otherwise the
    variable at the slot [p_(ℓ, (α' − e_ℓ, k + 1), i)] plus [∂_ℓ ψ] of that unknown at [0],
    with [ℓ = mlast_nz α']. *)
Definition ck_hi_f {n' m m' N : nat} (q : Fin m -> nat)
  (τ : Fin m' -> ck_hi_ix n' q) (τ' : ck_hi_ix n' q -> Fin m') (σ' : ck_slot n' m' -> Fin N)
  (f : Fin m -> (Fin N -> nat) -> R) (ψ : ck_hi_ix n' q -> (Fin n' -> nat) -> R)
  (a : Fin m') : (Fin N -> nat) -> R
  := match τ a with
     | (i; (α'; (k; h))) =>
       match dec (k = q i) with
       | inl _ => f i
       | inr _ =>
         match dec (nat_add (mdeg α') k < q i)%nat with
         | inl hlt =>
           fun β => mvar (σ' (ck_u (τ' (i; (α'; (S k; ck_hi_lt_succ hlt)))))) β
                    + ψ (i; (α'; (S k; ck_hi_lt_succ hlt))) (fun _ => 0%nat) * mone β
         | inr hge =>
           match mlast_nz α' with
           | inl l =>
             match dec (0 < α' l)%nat with
             | inl hl =>
               let y := (i; (mdec l α'; (S k; ck_hi_step α' l k (q i) hl
                                                 (leq_antisym h (fst geq_iff_not_lt hge))))) in
               fun β => mvar (σ' (ck_p l (τ' y))) β
                        + mps_deriv n' l (ψ y) (fun _ => 0%nat) * mone β
             | inr _ => fun _ => 0
             end
           | inr _ => fun _ => 0
           end
         end
       end
     end.

(** [∂_t u = f (u)], one unknown of order [1] in no spatial variable. *)
Example ck_hi_f_top (f : Fin 1 -> (Fin 2 -> nat) -> R)
  (ψ : ck_hi_ix 0 (fun _ : Fin 1 => 0%nat) -> (Fin 0 -> nat) -> R)
  : ck_hi_f (fun _ : Fin 1 => 0%nat)
      (fun _ : Fin 1 => (inr tt; ((fun l : Fin 0 => Empty_rec l); (0%nat; leq_refl 0))))
      (fun _ => (inr tt : Fin 1)) (fun _ => (inr tt : Fin 2)) f ψ (inr tt) = f (inr tt)
  := idpath.

Section Higher.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m m' N : nat} (q : Fin m -> nat)
    (τ : Fin m' <~> ck_hi_ix n' q) (σ : Fin N <~> ck_slot n' m').

  Local Notation g f ψ := (ck_hi_f q τ τ^-1 σ^-1 f ψ).

  Lemma ck_hi_f_at_top (f : Fin m -> (Fin N -> nat) -> R)
    (ψ : ck_hi_ix n' q -> (Fin n' -> nat) -> R) (i : Fin m) (α' : Fin n' -> nat)
    (h : (nat_add (mdeg α') (q i) <= q i)%nat)
    : g f ψ (τ^-1 (i; (α'; (q i; h)))) = f i.
  Proof.
    unfold ck_hi_f. rewrite (eisretr τ). cbn beta iota.
    destruct (dec (q i = q i)) as [_ | ne]; [reflexivity | destruct (ne idpath)].
  Qed.

  Lemma ck_hi_f_at_low (f : Fin m -> (Fin N -> nat) -> R)
    (ψ : ck_hi_ix n' q -> (Fin n' -> nat) -> R) (i : Fin m) (α' : Fin n' -> nat) (k : nat)
    (h : (nat_add (mdeg α') k <= q i)%nat) (h' : (nat_add (mdeg α') (S k) <= q i)%nat)
    : g f ψ (τ^-1 (i; (α'; (k; h))))
      = fun β => mvar (σ^-1 (ck_u (τ^-1 (i; (α'; (S k; h')))))) β
                 + ψ (i; (α'; (S k; h'))) (fun _ => 0%nat) * mone β.
  Proof.
    assert (hlt : (nat_add (mdeg α') k < q i)%nat).
    { pose proof h' as h2. rewrite nat_add_succ_r in h2. exact h2. }
    assert (hk : ~ (k = q i)).
    { intros e. pose proof (lt_leq_lt_trans (leq_add_l k (mdeg α')) hlt) as c.
      rewrite e in c. exact (lt_irrefl _ c). }
    unfold ck_hi_f. rewrite (eisretr τ). cbn beta iota.
    destruct (dec (k = q i)) as [e | _]; [destruct (hk e) |].
    destruct (dec (nat_add (mdeg α') k < q i)%nat) as [hlt' | nlt]; [| destruct (nlt hlt)].
    assert (ep : ck_hi_lt_succ hlt' = h') by apply path_ishprop. rewrite ep. reflexivity.
  Qed.

  Lemma ck_hi_f_at_mid (f : Fin m -> (Fin N -> nat) -> R)
    (ψ : ck_hi_ix n' q -> (Fin n' -> nat) -> R) (i : Fin m) (α' : Fin n' -> nat) (k : nat)
    (l : Fin n') (h : (nat_add (mdeg α') k <= q i)%nat)
    (h' : (nat_add (mdeg (mdec l α')) (S k) <= q i)%nat)
    (e : nat_add (mdeg α') k = q i) (hl : mlast_nz α' = inl l)
    : g f ψ (τ^-1 (i; (α'; (k; h))))
      = fun β => mvar (σ^-1 (ck_p l (τ^-1 (i; (mdec l α'; (S k; h')))))) β
                 + mps_deriv n' l (ψ (i; (mdec l α'; (S k; h')))) (fun _ => 0%nat) * mone β.
  Proof.
    pose proof (mlast_nz_pos α' l hl) as hpos.
    assert (hk : ~ (k = q i)).
    { intros ek. pose proof (leq_trans (leq_add_l (S k) (mdeg (mdec l α'))) h') as c.
      rewrite ek in c. exact (lt_irrefl _ c). }
    unfold ck_hi_f. rewrite (eisretr τ). cbn beta iota.
    destruct (dec (k = q i)) as [ek | _]; [destruct (hk ek) |].
    destruct (dec (nat_add (mdeg α') k < q i)%nat) as [hlt | hge].
    { pose proof hlt as c. rewrite e in c. destruct (lt_irrefl _ c). }
    rewrite hl.
    destruct (dec (0 < α' l)%nat) as [hl' | nl]; [| destruct (nl hpos)].
    assert (ep : ck_hi_step α' l k (q i) hl' (leq_antisym h (fst geq_iff_not_lt hge)) = h')
      by apply path_ishprop.
    rewrite ep. reflexivity.
  Qed.

  (** * 2. The bound and the system *)

  Context (M r : R) (hM : 0 < M) (hr : 0 < r) (f : Fin m -> (Fin N -> nat) -> R)
    (hfM : forall i β, Rabs (f i β) * pow r (mdeg β) ≤ M)
    (ψ : ck_hi_ix n' q -> (Fin n' -> nat) -> R)
    (hψ : forall x β, Rabs (ψ x β) * pow r (mdeg β) ≤ M).

  Local Notation Md := (M + M / (r - r / 2)).
  Local Notation Mg := (M + r + Md).
  Local Notation D x := (sum_fin (S n') (fun i => Rabs (x i))).

  (** The constants of the right sides: [|ψ_x (0)| ≤ M] and [|∂_ℓ ψ_x (0)| ≤ M / (r − r/2)]. *)
  Lemma ck_hi_psi0_bound (x : ck_hi_ix n' q) : Rabs (ψ x (fun _ => 0%nat)) ≤ Md.
  Proof.
    destruct (ck_init_half M r hM hr) as [_ hK].
    pose proof (hψ x (fun _ => 0%nat)) as h0. rewrite mdeg_zero in h0. cbn in h0.
    assert (e1 : forall z : R, z * 1 = z) by (intros z; cring_paths). rewrite e1 in h0.
    pose proof (Rlt_le_incl _ _ hK). linarith.
  Qed.

  Lemma ck_hi_dpsi0_bound (x : ck_hi_ix n' q) (l : Fin n')
    : Rabs (mps_deriv n' l (ψ x) (fun _ => 0%nat)) ≤ Md.
  Proof.
    destruct (ck_init_half M r hM hr) as [[h2 h2r] hK].
    pose proof (mps_deriv_coef_bound (ψ x) r M (r / 2) h2 h2r (hψ x) l (fun _ => 0%nat))
      as h1.
    rewrite mdeg_zero in h1. cbn in h1.
    assert (e1 : forall z : R, z * 1 = z) by (intros z; cring_paths). rewrite e1 in h1.
    pose proof (Rlt_le_incl _ _ hM). linarith.
  Qed.

  (** [|(g_a)_β| r^|β| ≤ M + r + M + M / (r − r/2)]. *)
  Lemma ck_hi_f_bound (a : Fin m') (β : Fin N -> nat)
    : Rabs (g f ψ a β) * pow r (mdeg β) ≤ Mg.
  Proof.
    destruct (ck_init_half M r hM hr) as [_ hK].
    pose proof (Rlt_le_incl _ _ hM). pose proof (Rlt_le_incl _ _ hK).
    pose proof (Rlt_le_incl _ _ hr).
    assert (hP : 0 ≤ pow r (mdeg β)) by exact (pow_le r (mdeg β) (Rlt_le_incl _ _ hr)).
    assert (hv : forall (s : Fin N) (c : R), Rabs c ≤ Md ->
              Rabs (mvar s β + c * mone β) * pow r (mdeg β) ≤ Mg).
    { intros s c hc. pose proof (mvar_bound s r (Rlt_le_incl _ _ hr) β) as h1.
      pose proof (mone_scal_bound c r β) as h2.
      pose proof (Rmult_le_compat_r _ _ _ hP (Rabs_triang (mvar s β) (c * mone β))) as h3.
      linarith. }
    assert (h0 : Rabs (0 : R) * pow r (mdeg β) ≤ Mg).
    { rewrite Rabs_R0. assert (e0 : (0 : R) * pow r (mdeg β) = 0) by cring_paths.
      rewrite e0. linarith. }
    unfold ck_hi_f. destruct (τ a) as [i [α' [k h]]].
    destruct (dec (k = q i)) as [_ | _].
    { pose proof (hfM i β). linarith. }
    destruct (dec _) as [hlt | hge].
    { exact (hv _ _ (ck_hi_psi0_bound _)). }
    destruct (mlast_nz α') as [l | _]; [| exact h0].
    destruct (dec _) as [hl | _]; [| exact h0].
    exact (hv _ _ (ck_hi_dpsi0_bound _ l)).
  Qed.

  (** The first-order system (55)–(57) at one point: on [D y < ε] there are functions
      [U_x], with partials [P_x j], such that [U_x] is the sum of the formal solution of
      the system plus the sum of [ψ_x], [U_x] restricted to [y_n = 0] is the sum of [ψ_x],
      and [∂_n U_x] is, for [x = (i, (α', k))]: the sum of [f_i] at the unknowns and their
      spatial derivatives, each less its value at [0], when [k = q i] (55);
      [U_(i, (α', k + 1))] when [|α'| + k < q i] (56); and [∂_ℓ U_(i, (α' − e_ℓ, k + 1))],
      [ℓ = mlast_nz α'], when [|α'| + k = q i] and [α' ≠ 0] (57). *)
  Theorem cauchy_kowalevski_higher_system
    : {ε : R & ((0 < ε) *
       {U : ck_hi_ix n' q -> (Fin (S n') -> R) -> R &
        {P : ck_hi_ix n' q -> Fin (S n') -> (Fin (S n') -> R) -> R &
         ((forall x y, D y < ε -> {W : R & {V : R &
             (mps_sum (ck_coef σ (ck_data_f (fun l => σ^-1 (ck_z (inl l)))
                                    (ck_init_d σ (fun a => ψ (τ a))) (g f ψ)) (τ^-1 x)) y W
              * mps_sum (ψ x) (fun l => y (inl l)) V * (U x y = W + V)%hierarchy)%type}})
          * (forall x j y, D y < ε -> rpartial (U x) y j (P x j y))
          * (forall x y, D y < ε -> y (inr tt) = 0 ->
               mps_sum (ψ x) (fun l => y (inl l)) (U x y))
          * (forall i α' h y, D y < ε ->
               mps_sum (f i)
                 (fun t => ck_arg y
                    (fun a => (U (τ a) y - ψ (τ a) (fun _ => 0%nat))%hierarchy)
                    (fun l a => (P (τ a) (inl l) y
                                 - mps_deriv n' l (ψ (τ a)) (fun _ => 0%nat))%hierarchy)
                    (σ t))
                 (P (i; (α'; (q i; h))) (inr tt) y))
          * (forall i α' k h h' y, D y < ε ->
               P (i; (α'; (k; h))) (inr tt) y = U (i; (α'; (S k; h'))) y)
          * (forall i α' k l h h', nat_add (mdeg α') k = q i -> mlast_nz α' = inl l ->
               forall y, D y < ε ->
               P (i; (α'; (k; h))) (inr tt) y
               = P (i; (mdec l α'; (S k; h'))) (inl l) y))%type}})%type}.
  Proof.
    destruct (ck_init_half M r hM hr) as [_ hK].
    pose proof (Rlt_le_incl _ _ hK). pose proof (Rlt_le_incl _ _ hr).
    pose proof (Rlt_le_incl _ _ hM).
    assert (hMg : 0 < Mg) by linarith.
    assert (hψg : forall a β, Rabs (ψ (τ a) β) * pow r (mdeg β) ≤ Mg).
    { intros a β. pose proof (hψ (τ a) β). linarith. }
    destruct (cauchy_kowalevski_initial σ _ r hMg hr (g f ψ) ck_hi_f_bound
                (fun a => ψ (τ a)) hψg) as [ε [hε [U [P [[[hs hp] he] h0]]]]].
    exists ε. split; [exact hε |].
    exists (fun x y => U (τ^-1 x) y), (fun x j y => P (τ^-1 x) j y).
    assert (ew : forall y, (fun a => U (τ^-1 (τ a)) y - ψ (τ a) (fun _ => 0%nat))
                           = (fun a => U a y - ψ (τ a) (fun _ => 0%nat))).
    { intros y. apply path_forall; intros a. rewrite (eissect τ a). reflexivity. }
    assert (ew' : forall y,
               (fun l a => P (τ^-1 (τ a)) (inl l) y - mps_deriv n' l (ψ (τ a)) (fun _ => 0%nat))
               = (fun l a => P a (inl l) y - mps_deriv n' l (ψ (τ a)) (fun _ => 0%nat))).
    { intros y. apply path_forall; intros l. apply path_forall; intros a.
      rewrite (eissect τ a). reflexivity. }
    (** The arguments of the right sides at [y]. *)
    pose (Y := fun y t => ck_arg y (fun a : Fin m' => U a y - ψ (τ a) (fun _ => 0%nat))
                 (fun l a => P a (inl l) y - mps_deriv n' l (ψ (τ a)) (fun _ => 0%nat)) (σ t)).
    refine (_, _, _, _, _, _).
    - intros x y hy. destruct (hs (τ^-1 x) y hy) as [W [V [[hW hV] eU]]].
      exists W, V. rewrite (eisretr τ) in hV. exact (hW, hV, eU).
    - intros x j y hy. exact (hp _ j y hy).
    - intros x y hy hy0. pose proof (h0 (τ^-1 x) y hy hy0) as h.
      rewrite (eisretr τ) in h. exact h.
    - intros i α' h y hy. pose proof (he (τ^-1 (i; (α'; (q i; h)))) y hy) as hh.
      rewrite ck_hi_f_at_top in hh. cbn beta. rewrite ew, ew'. exact hh.
    - intros i α' k h h' y hy. pose proof (he (τ^-1 (i; (α'; (k; h)))) y hy) as hh.
      rewrite (ck_hi_f_at_low f ψ i α' k h h') in hh.
      pose (b := τ^-1 (i; (α'; (S k; h')))).
      pose (c := ψ (i; (α'; (S k; h'))) (fun _ => 0%nat)).
      change (mps_sum (fun β => mvar (σ^-1 (ck_u b)) β + c * mone β) (Y y)
                (P (τ^-1 (i; (α'; (k; h)))) (inr tt) y)) in hh.
      pose proof (mps_sum_plus _ _ (Y y) _ _ (mps_sum_mvar (σ^-1 (ck_u b)) (Y y))
                    (mps_sum_scal c mone (Y y) 1 (mps_sum_mone (Y y)))) as h2.
      rewrite (infinite_sum_unique _ _ _ hh h2). unfold Y. rewrite (eisretr σ). cbn.
      unfold b. rewrite (eisretr τ). unfold c. cring_paths.
    - intros i α' k l h h' e hl y hy. pose proof (he (τ^-1 (i; (α'; (k; h)))) y hy) as hh.
      rewrite (ck_hi_f_at_mid f ψ i α' k l h h' e hl) in hh.
      pose (b := τ^-1 (i; (mdec l α'; (S k; h')))).
      pose (c := mps_deriv n' l (ψ (i; (mdec l α'; (S k; h')))) (fun _ => 0%nat)).
      change (mps_sum (fun β => mvar (σ^-1 (ck_p l b)) β + c * mone β) (Y y)
                (P (τ^-1 (i; (α'; (k; h)))) (inr tt) y)) in hh.
      pose proof (mps_sum_plus _ _ (Y y) _ _ (mps_sum_mvar (σ^-1 (ck_p l b)) (Y y))
                    (mps_sum_scal c mone (Y y) 1 (mps_sum_mone (Y y)))) as h2.
      rewrite (infinite_sum_unique _ _ _ hh h2). unfold Y. rewrite (eisretr σ). cbn.
      unfold b. rewrite (eisretr τ). unfold c. cring_paths.
  Qed.

End Higher.
