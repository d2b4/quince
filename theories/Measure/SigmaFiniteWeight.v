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
    Dependencies: WithDensity, IntegralAE, IntegralScaling, Integral,
    IndicatorReal, MeasurableExtended, DisjointDifferences, SigmaFinite, FiniteMeasure,
    Measure, MeasurableMap, Borel, ExtendedSeries, ExtendedSup,
    ExtendedToReal, ExtendedReal, SigmaAlgebra; Numbers Linarith; Reals
    Axioms, Derived, Ring, Order, Inequalities, Pow; Hierarchy
    Operations, Notations, Orders, HPropLattice, Subsets, RangeSum; HoTT
    Basics, Types, Truncations, ExcludedMiddle; Stdlib Setoid,
    Morphisms, Ring, Field (for [ring_paths] and [field_paths]).

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSup
  ExtendedSeries ExtendedToReal Measure FiniteMeasure SigmaFinite DisjointDifferences
  IndicatorReal Integral IntegralScaling IntegralAE WithDensity MeasurableExtended.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

(** * 1. Partial sums of [2⁻⁽ᵏ⁺¹⁾] *)

Definition sf_half (k : nat) : R := / pow 2 (S k).

Lemma pow_two_pos (k : nat) : 0 < pow 2 k.
Proof. apply pow_lt. linarith. Qed.

Lemma sf_half_pos (k : nat) : 0 < sf_half k.
Proof. exact (Rinv_pos _ (pow_two_pos (S k))). Qed.

Lemma sf_half_sum (n : nat) : sum_range sf_half n + / pow 2 n = 1.
Proof.
  induction n as [| n IH].
  - change (0 + / pow 2 0 = 1). rewrite pow_0.
    pose proof (Rinv_l 1 (Rlt_neq _ Rlt_0_1)) as e. refine (_ @ e). ring_paths.
  - change (sum_range sf_half n + / pow 2 (S n) + / pow 2 (S n) = 1).
    assert (h : / pow 2 (S n) + / pow 2 (S n) = / pow 2 n).
    { rewrite pow_S. pose proof (pow_two_pos n) as p. field_paths.
      split; [exact (neq_not_Req _ _ (Rlt_neq _ p)) |].
      refine (neq_not_Req _ _ (Rlt_neq _ _)). change (0 < 1 + 1). linarith. }
    refine (_ @ IH). rewrite <- h. ring_paths.
Qed.

Lemma sf_half_sum_nonneg (n : nat) : 0 ≤ sum_range sf_half n.
Proof.
  induction n as [| n IH]; [exact (Rle_refl 0) |].
  change (0 ≤ sum_range sf_half n + sf_half n). pose proof (sf_half_pos n). linarith.
Qed.

Lemma sf_half_sum_le (n : nat) : sum_range sf_half n ≤ 1.
Proof.
  pose proof (sf_half_sum n). pose proof (Rinv_pos _ (pow_two_pos n)). linarith.
Qed.

Lemma sum_range_of_real_half (n : nat)
  : sum_range (fun k => of_real (sf_half k)) n = of_real (sum_range sf_half n).
Proof.
  induction n as [| n IH]; [exact (of_real_fin 0 (Rle_refl 0))^ |].
  change (sum_range (fun k => of_real (sf_half k)) n + of_real (sf_half n)
          = of_real (sum_range sf_half n + sf_half n)).
  rewrite IH. exact (of_real_plus _ _ (sf_half_sum_nonneg n) (Rlt_le_incl _ _ (sf_half_pos n)))^.
Qed.

Lemma sum_range_ennreal_le (u v : nat -> ennreal) (h : forall k, u k ≤ v k) (n : nat)
  : sum_range u n ≤ sum_range v n.
Proof.
  induction n as [| n IH]; [exact (Rle_refl 0) |].
  pose proof (ennreal_plus_le_compat_r _ _ (u n) IH) as a.
  pose proof (ennreal_plus_le_compat_r _ _ (sum_range v n) (h n)) as b.
  rewrite (ennreal_plus_comm (u n)), (ennreal_plus_comm (v n)) in b.
  exact (Overture.transitivity a b).
Qed.

Lemma const_bound (h m : R) (h0 : 0 < h) (m0 : 0 ≤ m) : h * / (1 + m) * m ≤ h.
Proof.
  assert (p : 0 < 1 + m) by linarith.
  assert (r : m * / (1 + m) ≤ 1).
  { refine (Rle_trans _ ((1 + m) * / (1 + m)) _
              (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ p)) _) _).
    - linarith.
    - rewrite (Rinv_l _ (Rlt_neq _ p)). exact (Rle_refl 1). }
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ h0) r) as q.
  rewrite Rmult_1_r in q.
  assert (e1 : h * / (1 + m) * m = h * (m * / (1 + m))) by ring_paths.
  rewrite e1. exact q.
Qed.

Section Weight.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (em : Exhaustion mu).

  (** * 2. The piece of a point *)

  Definition sf_piece : nat -> X -> HProp := seq_diff (exh_set em).

  Lemma measurable_sf_piece (k : nat) : is_measurable (sf_piece k).
  Proof. exact (measurable_seq_diff _ (exh_measurable em) k). Qed.

  Lemma sf_piece_finite (k : nat) : mu (sf_piece k) <> infty.
  Proof.
    refine (finite_le _ _ _ (exh_finite em k)).
    exact (emeasure_mono mu _ _ (measurable_sf_piece k) (exh_measurable em k)
             (subset_seq_diff _ k)).
  Qed.

  Global Instance ishprop_sf_index (x : X) : IsHProp {k : nat & sf_piece k x}.
  Proof.
    apply hprop_allpath. intros [k a] [l b].
    destruct (disjoint_seq_diff _ (exh_increasing em) k l x a b).
    apply ap. apply path_ishprop.
  Qed.

  Definition sf_index (x : X) : {k : nat & sf_piece k x}.
  Proof.
    pose proof (exh_cover em x) as c. strip_truncations. destruct c as [n e].
    pose proof (seq_diff_cover _ n x e) as d. strip_truncations. exact d.
  Defined. (* data: [sf_weight] reads the index *)

  Lemma sf_index_at (k : nat) (x : X) (d : sf_piece k x) : (sf_index x).1 = k.
  Proof. exact (ap pr1 (path_ishprop (sf_index x) (k; d))). Qed.

  (** * 3. The weight *)

  Definition sf_const (k : nat) : R := sf_half k * / (1 + to_real (mu (sf_piece k))).

  Lemma sf_const_pos (k : nat) : 0 < sf_const k.
  Proof.
    pose proof (to_real_nonneg (mu (sf_piece k))).
    refine (Rmult_lt_0_compat _ _ (sf_half_pos k) (Rinv_pos _ _)). linarith.
  Qed.

  Definition sf_weight (x : X) : R := sf_const (sf_index x).1.

  Lemma sf_weight_at (k : nat) (x : X) (d : sf_piece k x) : sf_weight x = sf_const k.
  Proof. unfold sf_weight. rewrite (sf_index_at k x d). reflexivity. Qed.

  Lemma sf_weight_pos (x : X) : 0 < sf_weight x.
  Proof. exact (sf_const_pos _). Qed.

  Global Instance measurable_sf_weight : IsMeasurableMap sf_weight.
  Proof.
    intros V mV.
    assert (mp : forall k, is_measurable (fun x => sf_piece k x ⊓ V (sf_const k))).
    { intros k. destruct (LEM (V (sf_const k)) _) as [v | v].
      - exact (measurable_ext _ _ (fun x d => (d, v)) (fun x p => fst p) (measurable_sf_piece k)).
      - exact (measurable_ext ⊥ _ (fun x e => Empty_rec e) (fun x p => v (snd p)) measurable_bot). }
    refine (measurable_ext _ _ _ _ (measurable_sup _ mp)).
    - intros x p. strip_truncations. destruct p as [k [d v]].
      change (V (sf_weight x)). rewrite (sf_weight_at k x d). exact v.
    - intros x v. apply tr. exists (sf_index x).1. exact ((sf_index x).2, v).
  Qed.

  Lemma sf_weight_nonneg (x : X) : 0 ≤ sf_weight x.
  Proof. exact (Rlt_le_incl _ _ (sf_weight_pos x)). Qed.

  (** * 4. Its integral *)

  Lemma sf_weight_piece (k : nat)
    : with_density mu sf_weight (sf_piece k)
      = inl (sf_const k; Rlt_le_incl _ _ (sf_const_pos k)) * mu (sf_piece k).
  Proof.
    unfold with_density.
    pose proof (measurable_rind (sf_piece k) (measurable_sf_piece k)) as m.
    rewrite <- (lintegral_rind mu (sf_piece k) (measurable_sf_piece k)).
    rewrite <- (lintegral_scale mu (sf_const k; Rlt_le_incl _ _ (sf_const_pos k))
                  (fun x => of_real (rind (sf_piece k) x))).
    apply (ap (lintegral mu)). apply path_forall. intros x.
    refine (_ @ of_real_scale (sf_const k; Rlt_le_incl _ _ (sf_const_pos k)) _). apply ap.
    destruct (LEM (sf_piece k x) _) as [d | d].
    - rewrite (sf_weight_at k x d). reflexivity.
    - rewrite (rind_out _ x d). ring_paths.
  Qed.

  Lemma sf_weight_piece_le (k : nat)
    : with_density mu sf_weight (sf_piece k) ≤ of_real (sf_half k).
  Proof.
    rewrite sf_weight_piece, <- (of_real_to_real (mu (sf_piece k)) (sf_piece_finite k)).
    assert (ec : inl (sf_const k; Rlt_le_incl _ _ (sf_const_pos k)) = of_real (sf_const k))
      by exact (of_real_fin _ (Rlt_le_incl _ _ (sf_const_pos k)))^.
    rewrite ec, (of_real_mult_nonneg _ _ (Rlt_le_incl _ _ (sf_const_pos k))).
    apply of_real_le. exact (const_bound _ _ (sf_half_pos k) (to_real_nonneg _)).
  Qed.

  Lemma sf_pieces_cover : sup sf_piece = ⊤.
  Proof.
    apply path_subset; intros x w; [exact tt |].
    apply tr. exact (sf_index x).
  Qed.

  Theorem sf_weight_finite : with_density mu sf_weight ⊤ <> infty.
  Proof.
    refine (finite_le _ (of_real 1) _ (fun e => _)).
    - rewrite <- sf_pieces_cover.
      rewrite <- (sup_seq_of_is_sup _ _ (emeasure_sigma_additive (mu := with_density mu sf_weight)
                                           sf_piece measurable_sf_piece
                                           (disjoint_seq_diff _ (exh_increasing em)))).
      apply sup_seq_le. intros n.
      refine (Overture.transitivity (sum_range_ennreal_le _ _ sf_weight_piece_le n) _).
      rewrite sum_range_of_real_half. exact (of_real_le _ _ (sf_half_sum_le n)).
    - rewrite (of_real_fin 1 (Rlt_le_incl _ _ Rlt_0_1)) in e. exact (inl_ne_inr _ _ e).
  Qed.

  Theorem sf_weight_null (B : X -> HProp) (mB : is_measurable B)
    (z : with_density mu sf_weight B = 0)
    : mu B = 0.
  Proof.
    pose proof (measurable_density_term sf_weight B mB) as m.
    destruct (ae_zero_of_lintegral mu _ z) as [N mN zN hN].
    apply le_zero_eq. rewrite <- zN. refine (emeasure_mono mu _ _ mB mN (fun x b => _)).
    destruct (LEM (N x) _) as [n | n]; [exact n |].
    pose proof (hN x n) as e. cbn beta in e. rewrite (rind_in B x b) in e.
    assert (hy : 0 ≤ sf_weight x * 1) by (pose proof (sf_weight_pos x); linarith).
    pose proof (of_real_eq_zero _ hy e) as e'. pose proof (sf_weight_pos x).
    apply Empty_rec. linarith.
  Qed.

End Weight.

(** * 5. Examples *)

Example sf_half_sum_zero : sum_range sf_half 0 = 0 := idpath.

Example sf_half_zero_le : sf_half 0 ≤ 1.
Proof. pose proof (sf_half_sum_le 1) as h. change (0 + sf_half 0 ≤ 1) in h. linarith. Qed.
