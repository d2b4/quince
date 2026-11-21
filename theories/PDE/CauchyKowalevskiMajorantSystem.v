(** The majorant tuple [U_j = v (ρ (z_1 + ... + z_(n−1)) + z_n)] solves the formal system
    [(α_n + 1) (U_j)_(α + e_n) = (F ∘ I (U))_α] for the majorant [F] of
    [CauchyKowalevskiMajorantFamily] when the slot map [σ : Fin N ≃ ck_slot n' m] is a
    bijection ([ck_major_system]), so [U] majorises the formal solution of the Cauchy
    problem (40) for every [f_j] with [(f_j)_0 = 0] and [|(f_j)_β| r^|β| ≤ M]
    ([ck_major_dominates]). At [(z, U (z), ∂' U (z))] the form [ℓ] is [X (L) + a' w (L)]
    ([ck_major_ell]), so [F] sums there to [w (L (z))], the sum of [∂_n U_j]
    ([ck_major_F_val_sum]).

    Written here, following T. Gantumur, MATH 580 Lecture Notes 2: The
    Cauchy–Kovalevskaya theorem (McGill, 2011), proof of Theorem 18, p. 10: (52) and the
    sentence after it ("solves (44)", and [U_j] at [z_n = 0] majorises [0]), with (45)
    and the sentence after it for [ck_major_dominates]. Differences: [F] is the one
    geometric series of [CauchyKowalevskiMajorantFamily], not the product (46); the
    equation is proved for the families, through their sums on a diamond
    ([CauchyKowalevskiSums.ck_system_of_sums]); every slot occurs once, as in (46),
    which the bijection [σ] states; and [ρ], [ω], [s] are hypotheses, as in
    [MajorantScalarCoefSum], rather than chosen.

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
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
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Combinatorics Require Import FiniteSumRing.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import PowerSeriesTerms.
From Quince.Analysis Require Import AbsoluteSeries.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiPowerSum.
From Quince.Analysis Require Import MultiVar.
From Quince.Analysis Require Import MultiSubst.
From Quince.Analysis Require Import MultiIdentity.
From Quince.Analysis Require Import MultiMajorant.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MlinSum.
From Quince.Analysis Require Import MajorantScalarBound.
From Quince.Analysis Require Import MajorantScalarCoefSum.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiMajorant.
From Quince.PDE Require Import CauchyKowalevskiMajorantFamily.
From Quince.PDE Require Import CauchyKowalevskiSums.
Local Open Scope hierarchy_scope.

(** * 1. The majorant solves its system *)

(** The weight of a slot in [ℓ]; [ck_weight σ ρ i] is [ck_slot_weight ρ (σ i)]. *)
Definition ck_slot_weight `{lem : ExcludedMiddle} `{ua : Univalence} {n' m : nat} (ρ : R) (t : ck_slot n' m) : R
  := match t with ck_z (inr _) => 1 / ρ | _ => 1 end.

(** The value of [I (U)] at a slot, given [z], [v (L (z))] and [w (L (z))]. *)
Definition ck_slot_val `{ua : Univalence} {n' m : nat} (ρ : R) (z : Fin (S n') -> R)
  (a b : R) (t : ck_slot n' m) : R
  := match t with ck_z l => z l | ck_u _ => a | ck_p _ _ => ρ * b end.

Section MajorantSystem.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat}
    (σ : Fin N <~> ck_slot n' m) (M r ρ : R)
    (hM : 0 < M) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : INR n' * INR m * ρ * M < r)
    (ω s : R) (hω : 0 ≤ ω) (hs : 0 < s)
    (hc3 : 2 * (INR n' * INR m * ρ * ω) ≤ r - INR n' * INR m * ρ * M)
    (hξ : 2 * ((M + ω) * (1 / ρ + INR m * ω) * s) ≤ ω * (r - INR n' * INR m * ρ * M)).

  Local Notation U := (ck_major_U (n' := n') (m := m) M r ρ).
  Local Notation F := (ck_major_F σ M r ρ).
  Local Notation L z := (sum_fin (S n') (fun i => ck_uweight ρ i * z i)).

  Let hs' : 0 ≤ s := Rlt_le_incl _ _ hs.

  Let ha' : 0 ≤ INR n' * INR m * ρ.
  Proof.
    apply Rmult_le_pos; [apply Rmult_le_pos; apply INR_nonneg | exact (Rlt_le_incl _ _ hρ)].
  Qed.

  Let hr0 : 0 < r.
  Proof. pose proof (Rmult_le_pos _ _ ha' (Rlt_le_incl _ _ hM)). linarith. Qed.

  Let hv0 (k : nat) : 0 ≤ ck_major_coef M r ρ m n' k
    := ck_major_coef_nonneg M r ρ m n' hM hρ hr ω s hω hs' hc3 hξ k.

  Lemma ck_major_U_nonneg (α : Fin (S n') -> nat) : 0 ≤ U α.
  Proof.
    refine (mlin_nonneg _ _ hv0 (fun i => _) α).
    destruct i; [exact (Rlt_le_incl _ _ hρ) | cbn; linarith].
  Qed.

  Lemma ck_major_F_nonneg (β : Fin N -> nat) : 0 ≤ F β.
  Proof.
    refine (mlin_nonneg _ _ (fun k => _) (fun i => _) β).
    - destruct k as [| k]; [apply Rle_refl |].
      exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hM)
               (Rlt_le_incl _ _ (Rinv_pos _ (pow_lt r (S k) hr0)))).
    - pose proof (ck_weight_ge_1 σ ρ hρ hρ1 i). linarith.
  Qed.

  (** [I (U)] has no constant terms, since [v_0 = v_1 = 0]. *)
  Lemma ck_major_inner_low (i : Fin N) (δ : Fin (S n') -> nat) (hδ : Nat.Core.lt (mdeg δ) 1)
    : ck_inner σ (fun _ : Fin m => U) i δ = 0.
  Proof.
    refine (mhom_zero_coef (S n') _ (mdeg δ) _ δ idpath).
    revert hδ. generalize (mdeg δ). intros [| d] hd1 x;
      [| destruct (Nat.Core.not_lt_zero_r _ (Nat.Core.leq_pred' hd1))].
    unfold ck_inner. destruct (σ i) as [l | k | l k].
    - unfold mvar. rewrite mhom_mdelta, mdeg_munit. reflexivity.
    - change (mhom U 0 x = 0). unfold ck_major_U. rewrite mhom_mlin.
      assert (v0 : ck_major_coef M r ρ m n' 0 = 0) by reflexivity.
      rewrite v0. cring_paths.
    - change (mhom (mps_deriv (S n') (inl l) U) 0 x = 0). unfold ck_major_U.
      rewrite mhom_deriv_mlin.
      assert (v1 : ck_major_coef M r ρ m n' 1 = 0) by (unfold ck_major_coef; cbn; cring_paths).
      rewrite v1. cring_paths.
  Qed.

  (** [|L (z)| ≤ Σ |z_i|], since [0 < ρ ≤ 1]. *)
  Lemma ck_L_le (z : Fin (S n') -> R) : Rabs (L z) ≤ sum_fin (S n') (fun i => Rabs (z i)).
  Proof.
    refine (Rle_trans _ _ _ (Rabs_sum_fin_le _ _) (sum_fin_le _ _ _ (fun i => _))).
    rewrite Rabs_mult. pose proof (Rabs_pos (z i)).
    destruct i as [l | []]; cbn.
    - rewrite (Rabs_right _ (Rlt_le_incl _ _ hρ)).
      pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos (z (inl l))) hρ1). linarith.
    - rewrite (Rabs_right 1 ltac:(linarith)). linarith.
  Qed.

  (** At [(z, U (z), ∂' U (z))], [ℓ = L (z) / ρ + m a + n' m ρ b]. *)
  Lemma ck_major_ell (z : Fin (S n') -> R) (a b : R)
    : sum_fin N (fun i => ck_weight σ ρ i * ck_slot_val ρ z a b (σ i))
      = L z / ρ + INR m * a + INR n' * INR m * ρ * b.
  Proof.
    change (sum_fin N (fun i => (fun t => ck_slot_weight ρ t * ck_slot_val ρ z a b t) (σ i))
            = L z / ρ + INR m * a + INR n' * INR m * ρ * b).
    rewrite ck_slot_sum.
    change (sum_fin n' (fun l => 1 * z (inl l)) + 1 / ρ * z (inr tt)
            + sum_fin m (fun _ => 1 * a) + sum_fin n' (fun _ => sum_fin m (fun _ => 1 * (ρ * b)))
            = (sum_fin n' (fun l => ρ * z (inl l)) + 1 * z (inr tt)) / ρ
              + INR m * a + INR n' * INR m * ρ * b).
    rewrite (sum_fin_ext n' (fun _ => sum_fin m (fun _ => 1 * (ρ * b)))
               (fun _ => OrderedRing.of_nat m * (1 * (ρ * b))) (fun _ => sum_fin_const _ _)).
    rewrite !sum_fin_const, <- !INR_of_nat.
    rewrite (sum_fin_ext n' (fun l => 1 * z (inl l)) (fun l => z (inl l)))
      by (intros l; cring_paths).
    rewrite <- sum_fin_mult_l by exact _.
    cfield_paths. intros p. pose proof hρ as q. rewrite p in q. linarith.
  Qed.

  Section Sums.
    Context (w v : R -> R)
      (hwsum : forall t, Rabs t < s ->
         infinite_sum (fun k => ps_deriv (ck_major_coef M r ρ m n') k * pow t k) (w t))
      (hvsum : forall t, Rabs t < s ->
         infinite_sum (fun k => ck_major_coef M r ρ m n' k * pow t k) (v t)).

    (** Where [|L (z)| < s], [I (U)] sums to [(z, v (L (z)), ρ w (L (z)))] slot by slot. *)
    Lemma ck_major_val_sum (z : Fin (S n') -> R) (hz : Rabs (L z) < s) (i : Fin N)
      : mps_sum (ck_inner σ (fun _ => U) i) z (ck_slot_val ρ z (v (L z)) (w (L z)) (σ i)).
    Proof.
      unfold ck_inner. destruct (σ i) as [l | k | l k].
      - exact (mps_sum_mvar l z).
      - exact (ck_major_U_sum M r ρ s v hvsum z hz).
      - exact (ck_major_dU_sum M r ρ s w hwsum (inl l) z hz).
    Qed.

    (** There [F] sums to [w (L (z))]: step 7's [w = M ℓ / (r − ℓ)]. *)
    Lemma ck_major_F_val_sum (z : Fin (S n') -> R) (hz : Rabs (L z) < s)
      : mps_sum F (fun i => ck_slot_val ρ z (v (L z)) (w (L z)) (σ i)) (w (L z)).
    Proof.
      pose proof (ck_major_ell z (v (L z)) (w (L z))) as E.
      set (t := L z) in *.
      pose proof (ck_major_coef_lt M r ρ m n' hM hρ hr ω s hω hs' hc3 hξ w v hwsum hvsum t hz)
        as hlt.
      pose proof (ck_major_coef_solves M r ρ m n' hM hρ hr ω s hω hs' hc3 hξ w v hwsum hvsum
                    t hz) as hsol.
      set (ℓ := t / ρ + INR m * v t + INR n' * INR m * ρ * w t) in *.
      assert (hℓ : Rabs ℓ < r).
      { pose proof (Rabs_triang (t / ρ + INR m * v t) (INR n' * INR m * ρ * w t)) as T.
        rewrite Rabs_mult, (Rabs_right _ ha') in T. unfold ℓ. linarith. }
      assert (hrl : r - ℓ <> 0).
      { intros p. pose proof (Rle_abs ℓ). linarith. }
      pose proof (ck_major_F_sum σ M r ρ hr0 _ (transport (fun q => Rabs q < r) E^ hℓ)) as S.
      rewrite E in S. refine (transport (mps_sum _ _) _ S).
      assert (e : M * ℓ = w t * (r - ℓ)).
      { rewrite <- hsol. unfold ℓ. cring_paths. }
      rewrite e. cfield_paths. exact hrl.
    Qed.

    (** Step 8 with [v], [w] given: [∂_n U = F ∘ I (U)] as families. *)
    Theorem ck_major_system_of (j : Fin m) (α : Fin (S n') -> nat)
      : mps_deriv (S n') (inr tt) ((fun _ : Fin m => U) j) α
        = mps_subst N (S n') ((fun _ : Fin m => F) j) (ck_inner σ (fun _ => U)) α.
    Proof.
      set (K := INR (S n')).
      assert (hK : 1 ≤ K).
      { unfold K. pose proof (INR_nonneg n'). change (INR (S n')) with (1 + INR n'). linarith. }
      assert (hd : 0 < 2 * K + 2) by linarith.
      (* The diamond [Σ |x_i| < s_0] and the point [y = (2 s_0, …, 2 s_0)], [θ = 1 / 2]. *)
      set (s0 := s / (2 * K + 2)).
      assert (es : s = 2 * K * s0 + 2 * s0).
      { unfold s0. cfield_paths. intros p. rewrite p in hd. linarith. }
      assert (hs0 : 0 < s0) by exact (Rmult_lt_0_compat _ _ hs (Rinv_pos _ hd)).
      assert (hKs0 : 0 ≤ K * s0) by (apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ hs0)]).
      assert (hLx : forall x : Fin (S n') -> R, sum_fin (S n') (fun l => Rabs (x l)) < s0 ->
                      Rabs (L x) < s).
      { intros x hx. pose proof (ck_L_le x). linarith. }
      set (y := fun _ : Fin (S n') => 2 * s0).
      assert (hLy : Rabs (L y) < s).
      { pose proof (ck_L_le y) as h. unfold y in h.
        rewrite sum_fin_const, <- INR_of_nat, (Rabs_right (2 * s0) ltac:(linarith)) in h.
        fold K in h. change (Rabs (L y) ≤ K * (2 * s0)) in h. linarith. }
      refine (ck_system_of_sums σ (fun _ => F) (fun _ => F) _ (fun _ => U)
                (ck_inner σ (fun _ => U)) _ _ y _ (1 / 2) _ _
                (fun i => ck_slot_val ρ y (v (L y)) (w (L y)) (σ i))
                (fun i => ck_major_val_sum y hLy i)
                (fun _ => w (L y)) (fun _ => ck_major_F_val_sum y hLy) s0 hs0 _
                (fun x i => ck_slot_val ρ x (v (L x)) (w (L x)) (σ i)) (fun _ x => w (L x))
                (fun x hx i => ck_major_val_sum x (hLx x hx) i)
                (fun x hx _ => ck_major_F_val_sum x (hLx x hx)) _ j α).
      - intros _ β. rewrite (Rabs_right _ (ck_major_F_nonneg β)). apply Rle_refl.
      - intros i. apply ck_inner_majorises. intros k β.
        rewrite (Rabs_right _ (ck_major_U_nonneg β)). apply Rle_refl.
      - exact ck_major_inner_low.
      - intros l. unfold y. linarith.
      - linarith.
      - linarith.
      - intros l. unfold y. linarith.
      - intros x hx _.
        refine (transport (mps_sum _ x) _
                  (ck_major_dU_sum M r ρ s w hwsum (inr tt) x (hLx x hx))).
        change (1 * w (L x) = w (L x)). cring_paths.
    Qed.

  End Sums.

  (** Step 8: [U] solves the formal system for [F]; the sums [v], [w] are built here. *)
  Theorem ck_major_system (j : Fin m) (α : Fin (S n') -> nat)
    : mps_deriv (S n') (inr tt) ((fun _ : Fin m => U) j) α
      = mps_subst N (S n') ((fun _ : Fin m => F) j) (ck_inner σ (fun _ => U)) α.
  Proof.
    destruct (ps_bounded_sum_fun _ s
                (ck_major_coef_bounded M r ρ m n' hM hρ hr ω s hω hs' hc3 hξ)) as [v hv].
    destruct (ps_bounded_sum_fun _ s
                (ck_major_coef_deriv_bounded M r ρ m n' hM hρ hr ω s hω hs' hc3 hξ)) as [w hw].
    exact (ck_major_system_of w v hw hv j α).
  Qed.

  (** So [U] majorises the formal solution of (40) for every [f_j] with [(f_j)_0 = 0]
      and [|(f_j)_β| r^|β| ≤ M]: (45) and the sentence after it. *)
  Corollary ck_major_dominates (f : Fin m -> (Fin N -> nat) -> R)
    (hf0 : forall j β, mdeg β = 0%nat -> f j β = 0)
    (hfM : forall j β, Rabs (f j β) * pow r (mdeg β) ≤ M)
    (j : Fin m) : mps_majorises U (ck_coef σ f j).
  Proof.
    exact (ck_majorises σ f (fun _ => F)
             (fun k => ck_major_majorises σ (f k) M r ρ hr0 hρ hρ1 (hf0 k) (hfM k))
             (fun _ => U) (fun _ α _ => ck_major_U_nonneg α) ck_major_system j).
  Qed.

End MajorantSystem.

(** * 2. Tests *)

(** The slot [z_n] has weight [1 / ρ], a slot [u_k] weight [1]. *)
Example ck_slot_weight_test `{lem : ExcludedMiddle} `{ua : Univalence} (ρ : R)
  : (ck_slot_weight ρ (ck_z (n' := 1) (m := 1) (inr tt)),
     ck_slot_weight ρ (ck_u (n' := 1) (m := 1) (inr tt)))
    = (1 / ρ, 1)
  := idpath.

(** At a slot [z_i] the value is [z_i], at a slot [p_(ik)] it is [ρ b]. *)
Example ck_slot_val_test `{ua : Univalence} (ρ a b : R) (z : Fin 2 -> R)
  : (ck_slot_val ρ z a b (ck_z (n' := 1) (m := 1) (inr tt)),
     ck_slot_val ρ z a b (ck_p (n' := 1) (m := 1) (inr tt) (inr tt)))
    = (z (inr tt), ρ * b)
  := idpath.
