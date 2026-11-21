(** The tower law and bounded factors of the conditional expectation in
    [L²]. For σ-algebras [H ⊆ G] inside the ambient one, every
    [H]-measurable class is [G]-measurable, so conditioning on [G] and
    then on [H] is conditioning on [H], and conditioning on [H] and then
    on [G] changes nothing. A bounded [G]-measurable function [φ]
    multiplies [L²] into itself, moves across the inner product, and
    keeps [G]-measurable classes [G]-measurable, so it comes out of the
    conditional expectation: [E (φ u) = φ E u].

    Re-proved from FormalML ProbTheory/ConditionalExpectation
    ([is_conditional_expectation_tower], [Condexp_factor_out]; the
    module names no author; IBM's FormalML project).
    Changes: both laws from the uniqueness of the orthogonal projection
    rather than from integrals over events; the factor bounded, as
    [L²] requires, rather than any measurable factor with an integrable
    product.

    Contents:
    1. The tower law
    2. Bounded factors

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/ConditionalExpectation
    (`is_conditional_expectation_tower`, `Condexp_factor_out`, lines 4199-4220
    and 5978-5995 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 9121
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal AlmostEverywhere Integrable LpIntegrable LpSpace L2Inner L2Hilbert L2Sub
  CondExpL2.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The tower law *)

Section Tower.

  Context `{HasTrChoice 0 nat} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G)
    (subG : forall U, G U -> is_measurable U) (K : (X -> HProp) -> Type) (sK : @IsSigmaAlgebra X K)
    (subK : forall U, K U -> is_measurable U) (KG : forall U, K U -> G U).

  Lemma l2_sub_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : Lp mu 2) (h : l2_sub mu K u) : l2_sub mu G u.
  Proof.
    apply (snd (l2_sub_iff mu G _)). apply (fst (l2_sub_iff mu K _)) in h. strip_truncations.
    destruct h as [f [mf ef]]. exact (tr (f; ((fun V mV => KG _ (mf V mV)), ef))).
  Qed.

  Theorem cond_exp_tower `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : Lp mu 2)
    : cond_exp mu K sK subK (cond_exp mu G sG subG u) = cond_exp mu K sK subK u.
  Proof.
    apply (cond_exp_unique mu K sK subK _ _ (cond_exp_mem mu K sK subK u)). intros w hw.
    rewrite (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)).
    rewrite <- (cond_exp_inner mu G sG subG u w (l2_sub_mono w hw)),
      <- (cond_exp_inner mu K sK subK u w hw).
    exact (Rplus_opp_r _).
  Qed.

  Theorem cond_exp_tower_inner `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (u : Lp mu 2)
    : cond_exp mu G sG subG (cond_exp mu K sK subK u) = cond_exp mu K sK subK u.
  Proof.
    exact (cond_exp_of_mem mu G sG subG _ (l2_sub_mono _ (cond_exp_mem mu K sK subK u))).
  Qed.

End Tower.

(** * 2. Bounded factors *)

Section Factor.

  Context `{HasTrChoice 0 nat} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G)
    (sub : forall U, G U -> is_measurable U) (phi : X -> R) (c : R).

  Local Notation E := (cond_exp mu G sG sub).

  #[local] Instance measurable_phi `{lem : ExcludedMiddle} `{ua : Univalence}
      (mphi : @IsMeasurableMap X R G _ phi) : IsMeasurableMap phi := fun V mV => sub _ (mphi V mV).

  Global Instance islp_factor `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (mphi : @IsMeasurableMap X R G _ phi)
      (hphi : forall x, Rabs (phi x) ≤ c)
      (f : X -> R) `{!IsLp mu 2 f} : IsLp mu 2 (fun x => phi x * f x).
  Proof.
    assert (mm : IsMeasurableMap (fun x => phi x * f x * (phi x * f x))) by exact _.
    assert (ig : IsIntegrable mu (fun x => c * c * (f x * f x))) by exact _.
    apply islp_two_of_square; [exact _ |].
    refine (integrable_dominated mu _ (fun x => c * c * (f x * f x)) _). intros x.
    pose proof (Rle_trans _ _ _ (Rabs_pos _) (hphi x)) as hc.
    assert (e : phi x * f x * (phi x * f x) = phi x * phi x * (f x * f x)) by cring_paths.
    rewrite e, (Rabs_pos_eq _ (Rmult_le_pos _ _ (Rle_0_sqr _) (Rle_0_sqr _))),
      (Rabs_pos_eq _ (Rmult_le_pos _ _ (Rmult_le_pos _ _ hc hc) (Rle_0_sqr _))).
    apply (Rmult_le_compat_r _ _ _ (Rle_0_sqr _)).
    rewrite <- (Rabs_pos_eq _ (Rle_0_sqr (phi x))), Rabs_mult.
    exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rabs_pos _) (hphi x))
             (Rmult_le_compat_r _ _ _ hc (hphi x))).
  Qed.

  Definition lpf_factor `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (mphi : @IsMeasurableMap X R G _ phi)
      (hphi : forall x, Rabs (phi x) ≤ c)
      (f : LpFun mu 2) : LpFun mu 2
    := Build_LpFun mu 2 (fun x => phi x * f x) (islp_factor mphi hphi f).

  Definition l2_factor `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (mphi : @IsMeasurableMap X R G _ phi)
      (hphi : forall x, Rabs (phi x) ≤ c) : Lp mu 2 -> Lp mu 2
    := Quotient_rec (lp_rel mu 2) (Lp mu 2) (fun f => lp_class mu 2 (lpf_factor mphi hphi f))
         (fun f f' e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => phi x * t) q) e)).

  Example l2_factor_class `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (mphi : @IsMeasurableMap X R G _ phi)
      (hphi : forall x, Rabs (phi x) ≤ c) (f : LpFun mu 2)
    : l2_factor mphi hphi (lp_class mu 2 f) = lp_class mu 2 (lpf_factor mphi hphi f) := idpath.

  Lemma l2_sub_factor `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (mphi : @IsMeasurableMap X R G _ phi)
      (hphi : forall x, Rabs (phi x) ≤ c)
      (u : Lp mu 2) (h : l2_sub mu G u) : l2_sub mu G (l2_factor mphi hphi u).
  Proof.
    apply (fst (l2_sub_iff mu G _)) in h. strip_truncations. destruct h as [f [mf ef]].
    rewrite <- ef. apply (snd (l2_sub_iff mu G _)).
    exact (tr (lpf_factor mphi hphi f; (measurable_real_mult (H := G) phi f, idpath))).
  Qed.

  Lemma l2_factor_inner `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (mphi : @IsMeasurableMap X R G _ phi)
      (hphi : forall x, Rabs (phi x) ≤ c) (u w : Lp mu 2)
    : l2_qinner mu (l2_factor mphi hphi u) w = l2_qinner mu u (l2_factor mphi hphi w).
  Proof.
    revert u w. srapply Quotient_ind2_hprop. intros f g.
    change (integral mu (fun x => phi x * f x * g x) = integral mu (fun x => f x * (phi x * g x))).
    apply ap. apply path_forall. intros x. cring_paths.
  Qed.

  Theorem cond_exp_factor `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (mphi : @IsMeasurableMap X R G _ phi)
      (hphi : forall x, Rabs (phi x) ≤ c)
      (u : Lp mu 2) : E (l2_factor mphi hphi u) = (l2_factor mphi hphi) (E u).
  Proof.
    apply (cond_exp_unique mu G sG sub _ _ (l2_sub_factor mphi hphi _ (cond_exp_mem mu G sG sub u))).
    intros w hw.
    rewrite (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)), !(l2_factor_inner mphi hphi).
    rewrite <- (cond_exp_inner mu G sG sub u _ (l2_sub_factor mphi hphi w hw)). exact (Rplus_opp_r _).
  Qed.

End Factor.
