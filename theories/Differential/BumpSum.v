(** Michor's functions [gₙ] from a sequence of bumps, and their sum.
    For functions [fₖ ≥ 0] on [M] whose positive sets cover [M],
    [gₖ = h(fₖ) Π_{i<k} h(1/(k+1) - fᵢ)] ([michor_g]), with [h] the
    smooth step, is smooth and [≥ 0]. It is positive where [fₖ] is and
    every earlier [fᵢ] is [0] ([michor_g_pos]), and [0] where [fₖ] is
    not positive or some earlier [fᵢ ≥ 1/(k+1)]. Near a point [x] with
    [fₖ(x) > 0], on [{fₖ > 1/(N+1)}] for [1/(N+1) < fₖ(x)], every [gₘ]
    with [m ≥ N + k + 1] vanishes, so the [gₖ] are locally finite
    ([michor_g_locally_finite]), and their sum is positive
    ([michor_sum_pos]): at the least [k] with [fₖ(x) > 0]
    ([least_pos]), [gₖ(x) > 0]. Michor writes [1/n] for [1 ≤ i < n];
    from [0] the bound is [1/(k+1)]. Example: [gₖ] of the zero
    sequence is [0].

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), author's PDF, proof of
    1.5 (p. 5): the sets [Wₙ], their local finiteness through
    [V = {fₙ > fₙ(x)/2}], here through [{fₖ > 1/(N+1)}] instead, and
    [gₙ].

    Contents:
    1. Least positive terms and positive products
    2. Michor's [gₖ]
    3. Local finiteness and a positive sum

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders Subsets RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space RealContinuous.
From Quince.Analysis Require Import SmoothStep InfiniteProduct.
From Quince.Differential Require Import Atlas SmoothBump BumpCover SmoothInv LocalSum.

Local Open Scope hierarchy_scope.

(** * 1. Least positive terms and positive products *)

(** A sequence [≥ 0] positive somewhere has a least positive term. *)
Lemma least_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (ha : forall i, 0 ≤ a i) (k : nat) (hk : 0 < a k)
  : {m : nat & ((0 < a m) * (forall i, (i < m)%nat -> a i = 0))%type}.
Proof.
  assert (h : forall N, (forall i, (i < N)%nat -> a i = 0)
                        + {m : nat & ((0 < a m) * (forall i, (i < m)%nat -> a i = 0))%type}).
  { intro N. induction N as [| N [h | h]].
    - left. intros i hi. destruct (not_lt_zero_r _ hi).
    - destruct (Rle_lt_dec (a N) 0) as [l | l].
      + left. intros i hi. destruct (leq_succ_dichotomy hi) as [p | p].
        * destruct (path_nat_succ _ _ p). exact (Rle_antisym _ _ l (ha _)).
        * exact (h i p).
      + right. exact (N; (l, h)).
    - right. exact h. }
  destruct (h (S k)) as [z | m]; [| exact m].
  destruct (Rlt_not_le _ _ hk (transport (fun w => w ≤ 0) (z k (leq_refl _))^ (Rle_refl 0))).
Qed.

Section BumpSum.

  (** * 2. Michor's [gₖ] *)

  Definition michor_g `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} (f : nat -> M -> R) (k : nat) (z : M) : R
    := smooth_step (f k z) * prod_range (fun i => smooth_step (/ INR (S k) - f i z)) k.

  Lemma issmoothfunction_csub `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (c : R) (f : M -> R) (hf : IsSmoothFunction psi Vc f)
    : IsSmoothFunction psi Vc (fun z => c - f z).
  Proof.
    refine (transport (IsSmoothFunction psi Vc) (path_forall _ _ (fun z => _))
              (issmoothfunction_plus Uc phi psi Vc _ _ (issmoothfunction_const Uc phi psi Vc c)
                 (issmoothfunction_mult Uc phi psi Vc _ _
                    (issmoothfunction_const Uc phi psi Vc (-1)) hf))).
    cbn. cring_paths.
  Qed.

  Lemma michor_g_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : nat -> M -> R) (hf : forall k, IsSmoothFunction psi Vc (f k))
    (k : nat) : IsSmoothFunction psi Vc (michor_g f k).
  Proof.
    exact (issmoothfunction_mult Uc phi psi Vc _ _ (issmoothfunction_step Uc phi psi Vc _ (hf k))
             (issmoothfunction_prod_range Uc phi psi Vc _
                (fun i => issmoothfunction_step Uc phi psi Vc _ (issmoothfunction_csub Uc phi psi Vc _ _ (hf i))) k)).
  Qed.

  Lemma michor_g_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} (f : nat -> M -> R) (k : nat) (z : M) : 0 ≤ michor_g f k z.
  Proof.
    exact (Rmult_le_pos _ _ (smooth_step_nonneg _)
             (prod_range_nonneg _ (fun i => smooth_step_nonneg _) k)).
  Qed.

  Lemma michor_g_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} (f : nat -> M -> R) (k : nat) (z : M) (hk : 0 < f k z)
    (h0 : forall i, (i < k)%nat -> f i z = 0) : 0 < michor_g f k z.
  Proof.
    refine (Rmult_lt_0_compat _ _ (smooth_step_pos _ hk) (prod_range_pos_lt _ k _)).
    intros i hi. apply smooth_step_pos. rewrite (h0 i hi).
    refine (transport (fun w => 0 < w) _ (Rinv_pos _ (INR_S_pos k))). cring_paths.
  Qed.

  Lemma michor_g_off `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} (f : nat -> M -> R) (k : nat) (z : M) (h : f k z ≤ 0)
    : michor_g f k z = 0.
  Proof. unfold michor_g. rewrite (smooth_step_nonpos _ h). cring_paths. Qed.

  Lemma michor_g_late `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} (f : nat -> M -> R) (k : nat) (z : M) (i : nat) (hi : (i < k)%nat)
    (hle : / INR (S k) ≤ f i z) : michor_g f k z = 0.
  Proof.
    assert (hn : / INR (S k) - f i z ≤ 0) by linarith.
    unfold michor_g. rewrite (prod_range_zero _ i k hi (smooth_step_nonpos _ hn)). cring_paths.
  Qed.

  Example michor_g_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} (k : nat) (z : M) : michor_g (fun _ _ => 0) k z = 0.
  Proof. exact (michor_g_off _ k z (Rle_refl 0)). Qed.

  (** * 3. Local finiteness and a positive sum *)

  Theorem michor_g_locally_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M} {n : nat} {I : Type}
      (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : nat -> M -> R) (hf : forall k, IsSmoothFunction psi Vc (f k))
    (cov : forall x, merely {k : nat & 0 < f k x})
    : IsLocallyFinite (michor_g f).
  Proof.
    intro x. pose proof (cov x) as c. strip_truncations. destruct c as [k hk].
    pose proof (archimedes_inv _ hk) as a. strip_truncations. destruct a as [N0 hN0].
    refine (tr (preimage (f k) (fun s => Build_HProp (/ INR (S N0) < s)); ((N0 + S k)%nat;
                (issmoothfunction_open Uc phi psi Vc (f k) (hf k) _ (open_R_gt _), hN0, _)))).
    intros m y hy hm.
    refine (michor_g_late f m y k (leq_trans (leq_add_l (S k) N0) hm) _).
    refine (Rlt_le_incl _ _ (Rle_lt_trans _ _ _ (Rinv_le_contravar _ _ (INR_S_pos N0)
              (INR_le (S N0) (S m) (leq_succ (leq_trans (leq_add_r N0 (S k)) hm)))) hy)).
  Qed.

  Theorem michor_sum_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} (f : nat -> M -> R) (hf0 : forall k z, 0 ≤ f k z)
    (cov : forall x, merely {k : nat & 0 < f k x}) (hlf : IsLocallyFinite (michor_g f)) (x : M)
    : 0 < lf_sum (michor_g f) hlf x.
  Proof.
    pose proof (cov x) as c. pose proof (hlf x) as h. strip_truncations.
    destruct c as [k hk]. destruct (least_pos (fun i => f i x) (fun i => hf0 i x) k hk) as [m [hm h0]].
    destruct h as [O [N [[_ ox] hz]]].
    rewrite (lf_sum_eq (michor_g f) hlf O N hz x ox).
    pose proof (michor_g_pos f m x hm h0) as p.
    destruct (decidable_leq N m) as [l | l].
    - rewrite (hz m x ox l) in p. destruct (Rlt_not_le _ _ p (Rle_refl 0)).
    - refine (Rlt_le_trans _ _ _ _ (sum_range_le_length _ (fun i => michor_g_nonneg f i x) (S m) N
                                      (fst gt_iff_not_leq l))).
      change (0 < sum_range (fun i => michor_g f i x) m + michor_g f m x).
      pose proof (sum_range_nonneg (fun i => michor_g f i x) m (fun i _ => michor_g_nonneg f i x)).
      linarith.
  Qed.

End BumpSum.
