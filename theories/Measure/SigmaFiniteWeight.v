(** A σ-finite measure has a positive weight of finite integral. For an
    exhaustion [E k] of a σ-finite [mu], the disjoint differences [D k]
    cover [X], and each point lies in exactly one, so the index of its
    piece is a function of the point. The weight [w] takes on [D k] the
    value [c k = 2⁻⁽ᵏ⁺¹⁾ / (1 + mu(D k))]: it is positive and measurable,
    and [∫ w dmu = Σ c k mu(D k) ≤ Σ 2⁻⁽ᵏ⁺¹⁾ ≤ 1], the integral being the
    measure [with_density mu w] of the union of the pieces. A measurable
    set null for [w mu] is null for [mu], since [w > 0]. Examples: the
    partial sums of [2⁻⁽ᵏ⁺¹⁾] at [0], and the first weight bounded.

    Original; it reduces the σ-finite case of the Radon–Nikodym
    theorem (Axler, *Measure, Integration & Real Analysis*, GTM 282,
    2020, 9.36, p. 273, whose proof glues densities on an exhaustion
    instead) to the finite one, the weighted measure having the same
    null sets.

    Contents:
    1. Partial sums of [2⁻⁽ᵏ⁺¹⁾]
    2. The piece of a point
    3. The weight
    4. Its integral
    5. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow.
From Quince.Analysis Require Import HalfPow.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSup ExtendedSeries ExtendedToReal Measure FiniteMeasure SigmaFinite
  DisjointDifferences IndicatorReal Integral IntegralScaling IntegralAE WithDensity
  MeasurableExtended.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

(** * 1. Partial sums of [2⁻⁽ᵏ⁺¹⁾] *)

Definition sf_half `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) : R := half_pow (S k).

Lemma sf_half_pos `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) : 0 < sf_half k.
Proof. exact (half_pow_pos (S k)). Qed.

Lemma sf_half_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : sum_range sf_half n + / pow 2 n = 1.
Proof. rewrite <- half_pow_inv. exact (half_pow_sum n). Qed.

Lemma sf_half_sum_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) : 0 ≤ sum_range sf_half n.
Proof.
  induction n as [| n IH]; [exact (Rle_refl 0) |].
  change (0 ≤ sum_range sf_half n + sf_half n). pose proof (sf_half_pos n). linarith.
Qed.

Lemma sf_half_sum_le `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : sum_range sf_half n ≤ 1.
Proof. exact (half_pow_sum_le n). Qed.

Lemma sum_range_of_real_half `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  : sum_range (fun k => of_real (sf_half k)) n = of_real (sum_range sf_half n).
Proof.
  induction n as [| n IH]; [exact (of_real_fin 0 (Rle_refl 0))^ |].
  change (sum_range (fun k => of_real (sf_half k)) n + of_real (sf_half n)
          = of_real (sum_range sf_half n + sf_half n)).
  rewrite IH. exact (of_real_plus _ _ (sf_half_sum_nonneg n) (Rlt_le_incl _ _ (sf_half_pos n)))^.
Qed.

Lemma const_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (h m : R) (h0 : 0 < h) (m0 : 0 ≤ m) : h * / (1 + m) * m ≤ h.
Proof.
  assert (p : 0 < 1 + m) by linarith.
  assert (r : m * / (1 + m) ≤ 1).
  { refine (Rle_trans _ ((1 + m) * / (1 + m)) _
              (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ p)) _) _).
    - linarith.
    - rewrite (Rinv_l _ (Rlt_neq _ p)). exact (Rle_refl 1). }
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ h0) r) as q.
  rewrite Rmult_1_r in q.
  assert (e1 : h * / (1 + m) * m = h * (m * / (1 + m))) by cring_paths.
  rewrite e1. exact q.
Qed.

Section Weight.

  (** * 2. The piece of a point *)

  Definition sf_piece `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (em : Exhaustion mu)
      : nat -> X -> HProp := seq_diff (exh_set em).

  Lemma measurable_sf_piece `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (em : Exhaustion mu)
      (k : nat) : is_measurable (sf_piece mu em k).
  Proof. exact (measurable_seq_diff _ (exh_measurable em) k). Qed.

  Lemma sf_piece_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (em : Exhaustion mu)
      (k : nat) : mu (sf_piece mu em k) <> infty.
  Proof.
    refine (finite_le _ _ _ (exh_finite em k)).
    exact (emeasure_mono mu _ _ (measurable_sf_piece mu em k) (exh_measurable em k)
             (subset_seq_diff _ k)).
  Qed.

  Global Instance ishprop_sf_index `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (em : Exhaustion mu)
      (x : X) : IsHProp {k : nat & (sf_piece mu em) k x}.
  Proof.
    apply hprop_allpath. intros [k a] [l b].
    destruct (disjoint_seq_diff _ (exh_increasing em) k l x a b).
    apply ap. apply path_ishprop.
  Qed.

  Definition sf_index `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (em : Exhaustion mu)
      (x : X) : {k : nat & (sf_piece mu em) k x}.
  Proof.
    pose proof (exh_cover em x) as c. strip_truncations. destruct c as [n e].
    pose proof (seq_diff_cover _ n x e) as d. strip_truncations. exact d.
  Defined. (* data: [sf_weight] reads the index *)

  Lemma sf_index_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (em : Exhaustion mu)
      (k : nat) (x : X) (d : sf_piece mu em k x) : (sf_index mu em x).1 = k.
  Proof. exact (ap pr1 (path_ishprop (sf_index mu em x) (k; d))). Qed.

  (** * 3. The weight *)

  Definition sf_const `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (em : Exhaustion mu)
      (k : nat) : R := sf_half k * / (1 + to_real (mu (sf_piece mu em k))).

  Lemma sf_const_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (em : Exhaustion mu) (k : nat) : 0 < (sf_const mu em) k.
  Proof.
    pose proof (to_real_nonneg (mu (sf_piece mu em k))).
    refine (Rmult_lt_0_compat _ _ (sf_half_pos k) (Rinv_pos _ _)). linarith.
  Qed.

  Definition sf_weight `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (em : Exhaustion mu)
      (x : X) : R := sf_const mu em (sf_index mu em x).1.

  Lemma sf_weight_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (em : Exhaustion mu)
      (k : nat) (x : X) (d : sf_piece mu em k x) : sf_weight mu em x = (sf_const mu em) k.
  Proof. unfold sf_weight. rewrite (sf_index_at mu em k x d). reflexivity. Qed.

  Lemma sf_weight_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (em : Exhaustion mu) (x : X) : 0 < (sf_weight mu em) x.
  Proof. exact (sf_const_pos mu em _). Qed.

  Global Instance measurable_sf_weight `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (em : Exhaustion mu) : IsMeasurableMap (sf_weight mu em).
  Proof.
    intros V mV.
    assert (mp : forall k, is_measurable (fun x => (sf_piece mu em) k x ⊓ V (sf_const mu em k))).
    { intros k. destruct (LEM (V (sf_const mu em k)) _) as [v | v].
      - exact (measurable_ext _ _ (fun x d => (d, v)) (fun x p => fst p) (measurable_sf_piece mu em k)).
      - exact (measurable_ext ⊥ _ (fun x e => Empty_rec e) (fun x p => v (snd p)) measurable_bot). }
    refine (measurable_ext _ _ _ _ (measurable_sup _ mp)).
    - intros x p. strip_truncations. destruct p as [k [d v]].
      change (V (sf_weight mu em x)). rewrite (sf_weight_at mu em k x d). exact v.
    - intros x v. apply tr. exists (sf_index mu em x).1. exact ((sf_index mu em x).2, v).
  Qed.

  Lemma sf_weight_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (em : Exhaustion mu) (x : X) : 0 ≤ (sf_weight mu em) x.
  Proof. exact (Rlt_le_incl _ _ (sf_weight_pos mu em x)). Qed.

  (** * 4. Its integral *)

  Lemma sf_weight_piece `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (em : Exhaustion mu) (k : nat)
    : with_density mu (sf_weight mu em) (sf_piece mu em k)
      = inl (sf_const mu em k; Rlt_le_incl _ _ (sf_const_pos mu em k)) * mu (sf_piece mu em k).
  Proof.
    unfold with_density.
    pose proof (measurable_rind (sf_piece mu em k) (measurable_sf_piece mu em k)) as m.
    rewrite <- (lintegral_rind mu (sf_piece mu em k) (measurable_sf_piece mu em k)).
    rewrite <- (lintegral_scale mu (sf_const mu em k; Rlt_le_incl _ _ (sf_const_pos mu em k))
                  (fun x => of_real (rind (sf_piece mu em k) x))).
    apply (ap (lintegral mu)). apply path_forall. intros x.
    refine (_ @ of_real_scale (sf_const mu em k; Rlt_le_incl _ _ (sf_const_pos mu em k)) _). apply ap.
    destruct (LEM (sf_piece mu em k x) _) as [d | d].
    - rewrite (sf_weight_at mu em k x d). reflexivity.
    - rewrite (rind_out _ x d). cring_paths.
  Qed.

  Lemma sf_weight_piece_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (em : Exhaustion mu) (k : nat)
    : with_density mu (sf_weight mu em) (sf_piece mu em k) ≤ of_real (sf_half k).
  Proof.
    rewrite (sf_weight_piece mu em), <- (of_real_to_real (mu (sf_piece mu em k)) (sf_piece_finite mu em k)).
    assert (ec : inl (sf_const mu em k; Rlt_le_incl _ _ (sf_const_pos mu em k)) = of_real (sf_const mu em k))
      by exact (of_real_fin _ (Rlt_le_incl _ _ (sf_const_pos mu em k)))^.
    rewrite ec, (of_real_mult_nonneg _ _ (Rlt_le_incl _ _ (sf_const_pos mu em k))).
    apply of_real_le. exact (const_bound _ _ (sf_half_pos k) (to_real_nonneg _)).
  Qed.

  Lemma sf_pieces_cover `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) (em : Exhaustion mu) : sup (sf_piece mu em) = ⊤.
  Proof.
    apply path_subset; intros x w; [exact tt |].
    apply tr. exact (sf_index mu em x).
  Qed.

  Theorem sf_weight_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (em : Exhaustion mu)
      : with_density mu (sf_weight mu em) ⊤ <> infty.
  Proof.
    refine (finite_le _ (of_real 1) _ (fun e => _)).
    - rewrite <- (sf_pieces_cover mu em).
      rewrite <- (sup_seq_of_is_sup _ _ (emeasure_sigma_additive (mu := with_density mu (sf_weight mu em))
                                           (sf_piece mu em) (measurable_sf_piece mu em)
                                           (disjoint_seq_diff _ (exh_increasing em)))).
      apply sup_seq_le. intros n.
      refine (Overture.transitivity (sum_range_mono _ _ (sf_weight_piece_le mu em) n) _).
      rewrite sum_range_of_real_half. exact (of_real_le _ _ (sf_half_sum_le n)).
    - rewrite (of_real_fin 1 (Rlt_le_incl _ _ Rlt_0_1)) in e. exact (inl_ne_inr _ _ e).
  Qed.

  Theorem sf_weight_null `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (em : Exhaustion mu)
      (B : X -> HProp) (mB : is_measurable B)
    (z : with_density mu (sf_weight mu em) B = 0)
    : mu B = 0.
  Proof.
    pose proof (measurable_density_term (sf_weight mu em) B mB) as m.
    destruct (ae_zero_of_lintegral mu _ z) as [N mN zN hN].
    apply le_zero_eq. rewrite <- zN. refine (emeasure_mono mu _ _ mB mN (fun x b => _)).
    destruct (LEM (N x) _) as [n | n]; [exact n |].
    pose proof (hN x n) as e. cbn beta in e. rewrite (rind_in B x b) in e.
    assert (hy : 0 ≤ (sf_weight mu em) x * 1) by (pose proof (sf_weight_pos mu em x); linarith).
    pose proof (of_real_eq_zero _ hy e) as e'. pose proof (sf_weight_pos mu em x).
    apply Empty_rec. linarith.
  Qed.

End Weight.

(** * 5. Examples *)

Example sf_half_sum_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    : sum_range sf_half 0 = 0 := idpath.

Example sf_half_zero_le `{lem : ExcludedMiddle} `{ua : Univalence} : sf_half 0 ≤ 1.
Proof. pose proof (sf_half_sum_le 1) as h. change (0 + sf_half 0 ≤ 1) in h. linarith. Qed.
