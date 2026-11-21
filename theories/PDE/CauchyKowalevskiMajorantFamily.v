(** The majorant of the Cauchy problem (40) with zero data, as families
    of coefficients. For a slot map [σ] and [0 < ρ ≤ 1], [F] is one
    geometric series in one linear form of all the arguments with its
    constant term removed, [F = M / (1 − ℓ / r) − M] with
    [ℓ = z_1 + ... + z_(n−1) + z_n / ρ + Σ u_k + Σ p_(ik)] ([ck_major_F],
    weights [ck_weight]); it majorises every [f] with [f_0 = 0] and
    [|f_β| r^|β| ≤ M] ([ck_major_majorises]) and sums to [M ℓ / (r − ℓ)]
    for [|ℓ| < r] ([ck_major_F_sum]). With [v] the coefficients of the
    scalar majorant equation ([MajorantScalarBound.ck_major_coef]),
    [U = v (ρ (z_1 + ... + z_(n−1)) + z_n)] is the family [ck_major_U];
    where the series of [v] and of [w = v'] sum to [v (σ)] and [w (σ)],
    [U] sums to [v (L (z))] and [∂_i U] to [ρ w (L (z))] for [i < n]
    and to [w (L (z))] for [i = n], [L (z) = ρ (z_1 + ... + z_(n−1)) +
    z_n] ([ck_major_U_sum], [ck_major_dU_sum]).

    Written here, following Gantumur, MATH 580 Lecture Notes 2 (2011),
    (46)–(48) and (52), p. 10. Gantumur's majorant (46) is a product of
    two such series, one in [z] and [u] and one in [p]; here it is one
    series in one linear form, whose scalar equation is then a
    polynomial identity. The slots of [f] are named by any map [σ]
    into [ck_slot], so [ℓ] counts a repeated slot as often as it
    occurs. That [U] solves the system for [F] (Gantumur's sentence
    after (52)) is not proved here.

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
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import PowerSeriesTerms.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiMajorant.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiPartial.
From Quince.Analysis Require Import MlinSum.
From Quince.Analysis Require Import MajorantScalarBound.
From Quince.PDE Require Import CauchyKowalevskiFormal.
Local Open Scope hierarchy_scope.

Section Family.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat}
    (σ : Fin N -> ck_slot n' m).

  (** * 1. The majorant [F] *)

  (** The weights of [ℓ]: [1 / ρ] at a slot [z_n], [1] at every other. *)
  Definition ck_weight (ρ : R) (i : Fin N) : R
    := match σ i with
       | ck_z (inr _) => 1 / ρ
       | _ => 1
       end.

  (** [M / r^k] for [k ≥ 1], and [0] for [k = 0]. *)
  Definition ck_major_geom (M r : R) (k : nat) : R
    := match k with O => 0 | S k' => M / pow r (S k') end.

  (** [F = M / (1 − ℓ / r) − M]. *)
  Definition ck_major_F (M r ρ : R) : (Fin N -> nat) -> R
    := mlin (ck_major_geom M r) (ck_weight ρ).

  Lemma ck_weight_ge_1 (ρ : R) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (i : Fin N)
    : 1 ≤ ck_weight ρ i.
  Proof.
    unfold ck_weight. destruct (σ i) as [[l | []] | k | l k]; try apply Rle_refl.
    assert (e : 1 / ρ = 1 + (1 - ρ) / ρ). { cfield_paths. intros p. rewrite p in hρ. linarith. }
    rewrite e.
    pose proof (Rmult_le_pos (1 - ρ) (/ ρ) ltac:(linarith) (Rlt_le_incl _ _ (Rinv_pos _ hρ))).
    change ((1 - ρ) / ρ) with ((1 - ρ) * / ρ). linarith.
  Qed.

  (** [F ≫ f] when [f_0 = 0] and [|f_β| r^|β| ≤ M]. *)
  Theorem ck_major_majorises (f : (Fin N -> nat) -> R) (M r ρ : R) (hr : 0 < r)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hf0 : forall β, mdeg β = 0%nat -> f β = 0)
    (hM : forall β, Rabs (f β) * pow r (mdeg β) ≤ M)
    : mps_majorises (ck_major_F M r ρ) f.
  Proof.
    intros β.
    pose proof (mlin_majorises f r M hr hM (ck_weight ρ) (ck_weight_ge_1 ρ hρ hρ1) β) as h.
    unfold ck_major_F, mlin in *. pose proof (hf0 β) as h0. revert h h0.
    destruct (mdeg β) as [| k]; intros h h0.
    - rewrite (h0 idpath), Rabs_R0. cbn.
      assert (e : 0 * INR (Multinomial.mnom N β) * mpow (ck_weight ρ) β = 0) by cring_paths.
      rewrite e. apply Rle_refl.
    - exact h.
  Qed.

  (** For [|ℓ| < r], [F] sums to [M ℓ / (r − ℓ)]. *)
  Theorem ck_major_F_sum (M r ρ : R) (hr : 0 < r) (x : Fin N -> R)
    (hx : Rabs (sum_fin N (fun i => ck_weight ρ i * x i)) < r)
    : mps_sum (ck_major_F M r ρ) x
        (M * sum_fin N (fun i => ck_weight ρ i * x i)
         / (r - sum_fin N (fun i => ck_weight ρ i * x i))).
  Proof.
    set (L := sum_fin N (fun i => ck_weight ρ i * x i)) in *.
    assert (rn : r <> 0). { intros e. rewrite e in hr. linarith. }
    assert (Ln : r - L <> 0). { intros e. pose proof (Rle_abs L). linarith. }
    pose proof (mlin_geom_sum r M hr (ck_weight ρ) x hx) as G.
    assert (G' : infinite_sum (fun d => M / pow r d * pow L d) (M * r / (r - L))).
    { refine (infinite_sum_ext _ _ _ _ G). intros d. exact (mhom_mlin _ _ x d). }
    pose proof (infinite_sum_cons0 _ _ (infinite_sum_scal (L / r) _ _ G')) as H.
    assert (e : L / r * (M * r / (r - L)) = M * L / (r - L)).
    { cfield_paths. exact (rn, Ln). }
    rewrite e in H. apply mlin_sum. refine (infinite_sum_ext _ _ _ _ H). intros [| k].
    - cbn. cring_paths.
    - unfold ck_major_geom. pose proof (pow_lt r k hr) as P.
      assert (pn : pow r k <> 0). { intros p. rewrite p in P. linarith. }
      change (pow r (S k)) with (r * pow r k).
      change (pow (sum_fin N (fun j => ck_weight ρ j * x j)) (S k)) with (L * pow L k).
      cfield_paths. exact (rn, pn).
  Qed.

  (** * 2. The tuple [U] *)

  (** The weights of [L]: [ρ] at [z_1, …, z_(n−1)], [1] at [z_n]. *)
  Definition ck_uweight (ρ : R) (i : Fin (S n')) : R
    := match i with inl _ => ρ | inr _ => 1 end.

  (** [U_j = v (L (z))], the same for every [j]. *)
  Definition ck_major_U (M r ρ : R) : (Fin (S n') -> nat) -> R
    := mlin (ck_major_coef M r ρ m n') (ck_uweight ρ).

  (** Where the series of [v] sums to [v (t)] for [|t| < s], [U] sums to
      [v (L (z))]. *)
  Theorem ck_major_U_sum (M r ρ s : R) (v : R -> R)
    (hvsum : forall t, Rabs t < s ->
       infinite_sum (fun k => ck_major_coef M r ρ m n' k * pow t k) (v t))
    (z : Fin (S n') -> R) (hz : Rabs (sum_fin (S n') (fun i => ck_uweight ρ i * z i)) < s)
    : mps_sum (ck_major_U M r ρ) z (v (sum_fin (S n') (fun i => ck_uweight ρ i * z i))).
  Proof. exact (mlin_sum _ _ z _ (hvsum _ hz)). Qed.

  (** Where the derived series sums to [w (t)] for [|t| < s], [∂_i U] sums
      to [ρ w (L (z))] for [i < n] and to [w (L (z))] for [i = n]. *)
  Theorem ck_major_dU_sum (M r ρ s : R) (w : R -> R)
    (hwsum : forall t, Rabs t < s ->
       infinite_sum (fun k => ps_deriv (ck_major_coef M r ρ m n') k * pow t k) (w t))
    (i : Fin (S n')) (z : Fin (S n') -> R)
    (hz : Rabs (sum_fin (S n') (fun i => ck_uweight ρ i * z i)) < s)
    : mps_sum (mps_deriv (S n') i (ck_major_U M r ρ)) z
        (ck_uweight ρ i * w (sum_fin (S n') (fun i => ck_uweight ρ i * z i))).
  Proof. exact (mlin_deriv_sum i _ _ z _ (hwsum _ hz)). Qed.

End Family.

(** * 3. Tests *)

(** In [CauchyKowalevskiFormal]'s test slots [z_1, z_2, u, ∂_1 u], the slot [z_2]
    has weight [1 / ρ] and [∂_1 u] weight [1]. *)
Example ck_weight_test `{lem : ExcludedMiddle} `{ua : Univalence} (ρ : R)
  : (ck_weight ck_test_slots ρ (inl (inl (inr tt))), ck_weight ck_test_slots ρ (inr tt))
    = (1 / ρ, 1)
  := idpath.

Example ck_major_geom_test `{lem : ExcludedMiddle} `{ua : Univalence} (M r : R)
  : (ck_major_geom M r 0, ck_major_geom M r 2) = (0, M / pow r 2) := idpath.

(** [F] has no constant term. *)
Example ck_major_F_zero `{lem : ExcludedMiddle} `{ua : Univalence} (M r ρ : R)
  : ck_major_F ck_test_slots M r ρ (fun _ => 0%nat) = 0.
Proof.
  unfold ck_major_F, mlin.
  change (0 * INR (Multinomial.mnom 4 (fun _ => 0%nat))
          * mpow (ck_weight ck_test_slots ρ) (fun _ => 0%nat) = 0).
  cring_paths.
Qed.

Example ck_uweight_test `{lem : ExcludedMiddle} `{ua : Univalence} (ρ : R)
  : (ck_uweight (n' := 1) ρ (inl (inr tt)), ck_uweight (n' := 1) ρ (inr tt)) = (ρ, 1)
  := idpath.

(** [U] has no constant term, since [v_0 = 0]. *)
Example ck_major_U_zero `{lem : ExcludedMiddle} `{ua : Univalence} (M r ρ : R)
  : ck_major_U (n' := 1) (m := 1) M r ρ (fun _ => 0%nat) = 0.
Proof.
  unfold ck_major_U, mlin.
  assert (e : ck_major_coef M r ρ 1 1 (mdeg (fun _ : Fin 2 => 0%nat)) = 0) by reflexivity.
  rewrite e. cring_paths.
Qed.
