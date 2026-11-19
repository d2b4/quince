(** Smooth partitions of unity on a manifold, Michor's Theorem 1.5,
    indexed by [nat]. For smooth [fₖ ≥ 0] whose positive sets cover
    [M], the quotients [gₖ / g] of Michor's [gₖ] (Differential/BumpSum)
    by their locally finite sum [g] ([partition_fun]) are smooth,
    [≥ 0], [0] where [fₖ] is not positive, and near each point all but
    finitely many vanish and the rest sum to [1] ([IsLocallySumOne]).
    For an open cover [W] of a Hausdorff [M] with a countable base and
    a smooth atlas, the bumps of Differential/BumpCover give
    [smooth_partition_of_unity]: a sequence [ρₖ], each a bump in some
    [W j] or [0], locally finite with sum [1]. Michor then sums the
    [ρₖ] over [{k : α(k) = α}] to index the partition by the cover, as
    Differential/PartitionCover does. Examples: [1, 0, 0, ...] sums
    locally to [1], and is its own partition.

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), author's PDF, Theorem
    1.5 and its proof (pp. 4–5).

    Contents:
    1. Locally finite with sum one
    2. From functions whose positive sets cover [M]
    3. The partition of unity subordinate to an open cover

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders Subsets RangeSum
  Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space FilterLimit Base.
From Quince.Differential Require Import Atlas BumpCover SmoothInv LocalSum BumpSum.

Local Open Scope hierarchy_scope.

Section Partition.

  (** * 1. Locally finite with sum one *)

  (** Near each point, the terms from [N] on vanish and the first [N]
      sum to [1]. *)
  Definition IsLocallySumOne {M : Type} {H0 : Open M} (rho : nat -> M -> R) : Type
    := forall x, merely {O : M -> HProp & {N : nat & (is_open O * O x
         * (forall m y, O y -> (N <= m)%nat -> rho m y = 0)
         * (forall y, O y -> sum_range (fun m => rho m y) N = 1))%type}}.

  Example islocallysumone_first `{ua : Univalence} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
    : IsLocallySumOne (fun k _ => match k with O => 1 | S _ => 0 end).
  Proof.
    intro x. refine (tr (⊤; (1%nat; (open_top, tt, _, fun _ _ => _)))).
    - intros [| m] y _ hm; [destruct (not_lt_zero_r _ hm) | reflexivity].
    - change (0 + 1 = 1). cring_paths.
  Qed.

  (** * 2. From functions whose positive sets cover [M] *)

  Definition partition_fun `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} (f : nat -> M -> R)
      (hlf : IsLocallyFinite (michor_g f)) (k : nat) (z : M) : R
    := michor_g f k z / lf_sum (michor_g f) hlf z.

  Lemma partition_fun_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc} (f : nat -> M -> R)
      (hf : forall k, IsSmoothFunction psi Vc (f k)) (hf0 : forall k z, 0 ≤ f k z)
      (cov : forall x, merely {k : nat & 0 < f k x}) (hlf : IsLocallyFinite (michor_g f)) (k : nat)
    : IsSmoothFunction psi Vc (partition_fun f hlf k).
  Proof.
    exact (issmoothfunction_div Uc phi psi Vc _ _ (michor_g_smooth Uc phi psi Vc f hf k)
             (issmoothfunction_lf_sum Uc phi psi Vc _ hlf (michor_g_smooth Uc phi psi Vc f hf))
             (michor_sum_pos f hf0 cov hlf)).
  Qed.

  Lemma partition_fun_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} (f : nat -> M -> R) (hf0 : forall k z, 0 ≤ f k z)
      (cov : forall x, merely {k : nat & 0 < f k x})
      (hlf : IsLocallyFinite (michor_g f)) (k : nat) (z : M)
    : 0 ≤ (partition_fun f) hlf k z.
  Proof.
    exact (Rmult_le_pos _ _ (michor_g_nonneg f k z)
             (Rlt_le_incl _ _ (Rinv_pos _ (michor_sum_pos f hf0 cov hlf z)))).
  Qed.

  Lemma partition_fun_off `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} (f : nat -> M -> R)
      (hlf : IsLocallyFinite (michor_g f)) (k : nat) (z : M) (h : f k z ≤ 0)
    : partition_fun f hlf k z = 0.
  Proof. unfold partition_fun. rewrite (michor_g_off f k z h). cring_paths. Qed.

  Theorem partition_fun_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} (f : nat -> M -> R) (hf0 : forall k z, 0 ≤ f k z)
      (cov : forall x, merely {k : nat & 0 < f k x}) (hlf : IsLocallyFinite (michor_g f))
    : IsLocallySumOne (partition_fun f hlf).
  Proof.
    intro x. pose proof (hlf x) as h. strip_truncations. destruct h as [O [N [[oO ox] hz]]].
    refine (tr (O; (N; (oO, ox, _, _)))).
    - intros m y oy hm. unfold partition_fun. rewrite (hz m y oy hm). cring_paths.
    - intros y oy. unfold partition_fun.
      rewrite <- (sum_range_mult_r _ (fun m => michor_g f m y) N).
      rewrite <- (lf_sum_eq (michor_g f) hlf O N hz y oy).
      apply Rinv_l. intro e. pose proof (michor_sum_pos f hf0 cov hlf y) as p. rewrite e in p.
      exact (Rlt_not_le _ _ p (Rle_refl 0)).
  Qed.

End Partition.

(** From [1, 0, 0, ...], the partition is [1, 0, 0, ...]. *)
Example partition_fun_first `{lem : ExcludedMiddle} `{ua : Univalence} `{PropResizing} {M : Type}
  `{IsTopology M} (hlf : IsLocallyFinite (michor_g (fun k (_ : M) => match k with O => 1 | S _ => 0 end)))
  (z : M) : partition_fun (fun k _ => match k with O => 1 | S _ => 0 end) hlf 0 z = 1.
Proof.
  assert (hz : forall m (y : M), (⊤ : M -> HProp) y -> (1 <= m)%nat
                 -> michor_g (fun k (_ : M) => match k with O => 1 | S _ => 0 end) m y = 0).
  { intros [| m] y _ hm; [destruct (not_lt_zero_r _ hm) |].
    exact (michor_g_off _ _ y (Rle_refl 0)). }
  unfold partition_fun. rewrite (lf_sum_eq _ hlf ⊤ 1 hz z tt).
  pose proof (michor_g_pos (fun k (_ : M) => match k with O => 1 | S _ => 0 end) 0 z Rlt_0_1
                (fun i hi => Empty_rec (not_lt_zero_r _ hi))) as p.
  unfold sum_range; cbn [fold_range]. rewrite Rplus_0_l. apply Rinv_l. intro e. rewrite e in p.
  exact (Rlt_not_le _ _ p (Rle_refl 0)).
Qed.

(** * 3. The partition of unity subordinate to an open cover *)

Section Subordinate.

  Theorem smooth_partition_of_unity `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      `{HasTrChoice 0 nat} `{!IsSecondCountable M}
    {J : Type} `{IsHSet J} (W : J -> M -> HProp) (oW : forall j, is_open (W j))
    (cW : forall x, merely {j : J & W j x})
    : merely {rho : nat -> M -> R
        & ((forall k, IsSmoothFunction psi Vc (rho k)) * (forall k z, 0 ≤ rho k z)
           * (forall k, (forall z, rho k z = 0) + {j : J & IsBumpIn psi Vc (W j) (rho k)})
           * IsLocallySumOne rho)%type}.
  Proof.
    pose proof (bump_cover Uc phi psi Vc W oW cW) as c. strip_truncations. destruct c as [s hs].
    set (f k := match s k with Some b => b.2.1 | None => fun _ => 0 end).
    assert (hb : forall k, (forall z, f k z = 0) + {j : J & IsBumpIn psi Vc (W j) (f k)}).
    { intro k. unfold f. destruct (s k) as [[j [g hg]] |]; [right; exact (j; hg) | left; reflexivity]. }
    assert (hf : forall k, IsSmoothFunction psi Vc (f k)).
    { intro k. destruct (hb k) as [z | [j hg]]; [| exact (fst (fst hg))].
      exact (transport (IsSmoothFunction psi Vc) (path_forall _ _ z)^
               (issmoothfunction_const Uc phi psi Vc 0)). }
    assert (hf0 : forall k z, 0 ≤ f k z).
    { intros k z. destruct (hb k) as [h | [j hg]]; [rewrite h; exact (Rle_refl 0) |].
      exact (snd (fst hg) z). }
    assert (cov : forall x, merely {k : nat & 0 < f k x}).
    { intro x. pose proof (hs x) as h. strip_truncations. destruct h as [k [b [e p]]].
      refine (tr (k; _)). unfold f. rewrite e. exact p. }
    pose (hlf := michor_g_locally_finite Uc phi psi Vc f hf cov).
    refine (tr (partition_fun f hlf; (partition_fun_smooth Uc phi psi Vc f hf hf0 cov hlf,
                                      partition_fun_nonneg f hf0 cov hlf, _,
                                      partition_fun_sum f hf0 cov hlf))).
    intro k. destruct (hb k) as [h | [j hg]].
    - left. intro z. exact (partition_fun_off f hlf k z (transport (fun w => w ≤ 0) (h z)^ (Rle_refl 0))).
    - right. refine (j; (partition_fun_smooth Uc phi psi Vc f hf hf0 cov hlf k,
                         partition_fun_nonneg f hf0 cov hlf k, _)).
      pose proof (snd hg) as K. strip_truncations. destruct K as [K [[cK sK] hK]].
      refine (tr (K; (cK, sK, fun z nz => partition_fun_off f hlf k z _))).
      exact (transport (fun w => w ≤ 0) (hK z nz)^ (Rle_refl 0)).
  Qed.

End Subordinate.
