(** Weak derivatives against smooth test functions. The primitive
    [x ↦ ∫₀ˣ ψ] of a smooth [ψ] vanishing off [[δ, 1 − δ]] with
    [∫₀¹ ψ = 0] is a smooth test function with derivative [ψ]
    ([stest_primitive]). Some smooth test function [η] has
    [⟨η, 1⟩ > 1/2] ([smooth_test_mean_pos]), and for a smooth test
    function [γ], [γ − (⟨γ, 1⟩ / ⟨η, 1⟩) η] is the derivative of one
    ([stest_mean_zero]). So du Bois-Reymond's lemma holds against
    smooth test functions ([du_bois_reymond_smooth]): a class [w] with
    [⟨w, φ'⟩ = 0] for them all is the constant [⟨w, 1⟩]. Hence [v] is a
    weak derivative of [u] against the [C¹] test functions of
    PDE/WeakDerivative if and only if it is one against the smooth test
    functions ([weak_deriv_smooth_iff]). Example: [(c, g)] in [H¹] has
    weak derivative [g] against smooth test functions.

    Written here, following J. van Neerven, *Functional Analysis*,
    arXiv 2112.11166v8, Remark 11.5, p. 379 (page rendered and read):
    the definition of a weak derivative may equivalently be stated with
    test functions in [C_c^k(D)] in place of [C_c^∞(D)]. Here [D] is
    [(0, 1)], the functions are in [L²], and the larger class is
    PDE/WeakDerivative's [C¹] functions on [R] vanishing at [0] and [1],
    which need not have compact support in [(0, 1)]. The proof is not
    van Neerven's, who approximates [φ] and [∂φ] uniformly by
    mollification: here both conditions are reduced to
    du Bois-Reymond's lemma, following J. K. Hunter, *Notes on Partial
    Differential Equations* (UC Davis, revised 2014-06-18), proof of
    Proposition 3.6, p. 49, whose fixed bump [η] this file keeps.

    Contents:
    1. Primitives of smooth test functions
    2. du Bois-Reymond's lemma against smooth test functions
    3. Agreement of the two test classes
    4. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import MeanValue.
From Quince.Analysis Require Import Primitive.
From Quince.Analysis Require Import SmoothFun.
From Quince.Analysis Require Import PositivityFunctions.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import AlmostEverywhere.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.PDE Require Import IndefiniteIntegral.
From Quince.PDE Require Import IndefiniteIntegralRiemann.
From Quince.PDE Require Import SobolevH1.
From Quince.PDE Require Import IntegrationByParts.
From Quince.PDE Require Import WeakDerivative.
From Quince.PDE Require Import SmoothTest.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Primitives of smooth test functions *)

(** A primitive is constant on an interval where its integrand vanishes. *)
Lemma primitive_flat `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (hf : forall x, continuity_pt f x) (c a b : R) (hab : a ≤ b)
    (z : forall y, a < y -> y < b -> f y = 0)
  : primitive f hf c a = primitive f hf c b.
Proof.
  refine (null_derivative_loc (primitive f hf c) a b
            (fun x _ _ => derivable_continuous_pt _ x _ (derivable_pt_lim_primitive f hf c x))
            (fun y p q => _) a b (Rle_refl a) (Rle_refl b) hab).
  exact (transport (derivable_pt_lim _ y) (z y p q) (derivable_pt_lim_primitive f hf c y)).
Qed.

Section WeakDerivativeSmooth.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).

  (** The primitive of a smooth [ψ] vanishing off [[δ, 1 − δ]] with
      mean [0] is a smooth test function. *)
  Lemma stest_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
      (psi : R -> R) (hs : IsSmoothFun psi) (delta : R) (hd : 0 < delta)
    (z : forall x, (x ≤ delta) + (1 - delta ≤ x) -> psi x = 0)
    (m : l2_qinner mu (l2i_class psi (issmooth_continuous psi hs)) l2i_one = 0)
    : IsSmoothTest (primitive psi (issmooth_continuous psi hs) 0) psi.
  Proof.
    pose proof (Rlt_le_incl _ _ Rlt_0_1) as h01.
    set (hc := issmooth_continuous psi hs).
    pose (P := primitive psi hc 0).
    assert (P0 : P 0 = 0) by exact (primitive_a psi hc 0).
    assert (P1 : P 1 = 0).
    { refine ((lint_primitive psi hc 1 h01 (Rle_refl _))^ @ _).
      rewrite (lint_right _ 1 (Rle_refl _)). exact m. }
    refine (Build_IsSmoothTest (derivable_pt_lim_primitive psi hc 0) hs delta hd (fun x zx => _)).
    change (P x = 0). destruct zx as [a | a].
    - destruct (Rle_lt_dec x 0) as [b | b].
      + refine (primitive_flat psi hc 0 x 0 b (fun y p q => z y (inl _)) @ P0). linarith.
      + refine ((primitive_flat psi hc 0 0 x (Rlt_le_incl _ _ b) (fun y p q => z y (inl _)))^ @ P0).
        linarith.
    - destruct (Rle_lt_dec x 1) as [b | b].
      + refine (primitive_flat psi hc 0 x 1 b (fun y p q => z y (inr _)) @ P1). linarith.
      + refine ((primitive_flat psi hc 0 1 x (Rlt_le_incl _ _ b) (fun y p q => z y (inr _)))^ @ P1).
        linarith.
  Qed.

  (** Some smooth test function has mean above [1/2]: one within [1/2]
      of the constant [1]. *)
  Lemma smooth_test_mean_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    : merely {eta : R -> R & {deta : R -> R & {s : IsSmoothTest eta deta
        & 1 / 2 < l2_qinner mu (stest_class s) l2i_one}}}.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    assert (h2 : 0 < 1 / 2) by positivity.
    pose proof (smooth_test_dense l2i_one (1 / 2) h2) as d. strip_truncations.
    destruct d as [eta [deta [s n]]]. refine (tr (eta; (deta; (s; _)))).
    pose proof (inner_abs_le_norm (l2_qinner mu) (l2i_one - stest_class s) l2i_one) as a.
    rewrite inner_norm_l2i_one, Rmult_1_r in a.
    rewrite (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)), l2i_one_inner in a.
    pose proof (Rle_abs (1 - l2_qinner mu (stest_class s) l2i_one)). linarith.
  Qed.

  (** [γ − (⟨γ, 1⟩ / ⟨η, 1⟩) η] is the derivative of a smooth test
      function. *)
  Lemma stest_mean_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {gam dgam eta deta : R -> R} (t : IsSmoothTest gam dgam) (s : IsSmoothTest eta deta)
      (k : l2_qinner mu (stest_class s) l2i_one <> 0)
    : {phi : R -> R & {dphi : R -> R & {T : IsSmoothTest phi dphi
        & stest_der_class T
          = stest_class t - scalar (l2_qinner mu (stest_class t) l2i_one
                                     / l2_qinner mu (stest_class s) l2i_one) (stest_class s)}}}.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    set (c := l2_qinner mu (stest_class t) l2i_one / l2_qinner mu (stest_class s) l2i_one).
    pose (psi := fun x => gam x + - c * eta x).
    assert (hs : IsSmoothFun psi)
      by exact (issmooth_plus _ _ (issmooth_stest t) (issmooth_scal _ _ (issmooth_stest s))).
    set (delta := Rmin (stest_delta t) (stest_delta s)).
    assert (hd : 0 < delta) by exact (Rmin_pos _ _ (stest_delta_pos t) (stest_delta_pos s)).
    pose proof (Rmin_l (stest_delta t) (stest_delta s)).
    pose proof (Rmin_r (stest_delta t) (stest_delta s)).
    assert (z : forall x, (x ≤ delta) + (1 - delta ≤ x) -> psi x = 0).
    { intros x zx. unfold psi.
      assert (zt : (x ≤ stest_delta t) + (1 - stest_delta t ≤ x))
        by (destruct zx; [left | right]; unfold delta in *; linarith).
      assert (zs : (x ≤ stest_delta s) + (1 - stest_delta s ≤ x))
        by (destruct zx; [left | right]; unfold delta in *; linarith).
      rewrite (stest_zero t x zt), (stest_zero s x zs). cring_paths. }
    assert (ec : l2i_class psi (issmooth_continuous psi hs)
                 = stest_class t - scalar c (stest_class s)).
    { apply lp_class_eq. refine (ae_of_all mu _ (fun x => _)). cbn. unfold psi. cring_paths. }
    assert (m : l2_qinner mu (l2i_class psi (issmooth_continuous psi hs)) l2i_one = 0).
    { rewrite ec, (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)),
        (inner_scalar_l (l2_qinner mu)).
      unfold c. cfield_paths. exact k. }
    refine (_; (psi; (stest_primitive psi hs delta hd z m; _))).
    refine (_ @ ec). apply l2i_class_agree. intros; reflexivity.
  Qed.

  (** * 2. du Bois-Reymond's lemma against smooth test functions *)

  (** Hunter's Proposition 3.6 in [L²(0, 1)], with [C_c^∞((0, 1))] test
      functions. *)
  Theorem du_bois_reymond_smooth `{lem : ExcludedMiddle} `{ua : Univalence} (w : Lp mu 2)
    (h0 : forall (phi dphi : R -> R) (t : IsSmoothTest phi dphi),
        l2_qinner mu w (stest_der_class t) = 0)
    : w = scalar (l2_qinner mu w l2i_one) l2i_one.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    pose proof (smooth_test_mean_pos) as e. strip_truncations.
    destruct e as [eta [deta [s hk]]].
    set (k := l2_qinner mu (stest_class s) l2i_one) in *.
    assert (kn : k <> 0) by (apply Rlt_neq; linarith).
    set (c := l2_qinner mu w (stest_class s) / k).
    (* [⟨w, γ⟩ = ⟨γ, 1⟩ c] for every smooth test function [γ]. *)
    assert (oc : forall (gam dgam : R -> R) (t : IsSmoothTest gam dgam),
               l2_qinner mu (w - scalar c l2i_one) (stest_class t) = 0).
    { intros gam dgam t.
      destruct (stest_mean_zero t s kn) as [phi [dphi [T eT]]].
      pose proof (h0 _ _ T) as z. rewrite eT in z.
      rewrite (inner_plus_r (l2_qinner mu)), (inner_neg_r (l2_qinner mu)),
        (inner_scalar_r (l2_qinner mu)) in z.
      rewrite (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)),
        (inner_scalar_l (l2_qinner mu)), (inner_sym (l2_qinner mu) l2i_one).
      unfold c. fold k in z. refine (_ @ z). cfield_paths. exact kn. }
    assert (ew : w = scalar c l2i_one).
    { apply (group_eq_of_op_inv (op := plus)). exact (smooth_test_dense_zero _ oc). }
    assert (e1 : l2_qinner mu w l2i_one = c).
    { rewrite ew, (inner_scalar_l (l2_qinner mu)), l2i_one_inner. cring_paths. }
    rewrite e1. exact ew.
  Qed.

  (** * 3. Agreement of the two test classes *)

  (** [v] is a weak derivative of [u] against smooth test functions. *)
  Definition IsWeakDerivSmooth `{lem : ExcludedMiddle} `{ua : Univalence} (u v : Lp mu 2) : Type
    := forall (phi dphi : R -> R) (t : IsSmoothTest phi dphi),
         l2_qinner mu u (stest_der_class t) = - l2_qinner mu v (stest_class t).

  (** van Neerven's Remark 11.5 on [(0, 1)], in [L²]. *)
  Theorem weak_deriv_smooth_iff `{lem : ExcludedMiddle} `{ua : Univalence} (u v : Lp mu 2)
    : IsWeakDeriv u v <-> IsWeakDerivSmooth u v.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    pose proof (isleftmodule_l2 mu).
    split; [exact (fun d phi dphi t => d phi dphi (istestfun_stest t)) |].
    intros d.
    assert (h0 : forall (phi dphi : R -> R) (t : IsSmoothTest phi dphi),
               l2_qinner mu (u - lint_l2 v) (stest_der_class t) = 0).
    { intros phi dphi t.
      rewrite (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)), (d phi dphi t).
      unfold stest_der_class, stest_class. rewrite lint_l2_test_inner. cring_paths. }
    assert (e : u = h1_class (l2_qinner mu (u - lint_l2 v) l2i_one, v)).
    { unfold h1_class. cbn [fst snd]. rewrite <- (du_bois_reymond_smooth _ h0).
      exact (group_inv_op_cancel_r (op := plus) _ _)^. }
    rewrite e. exact (weak_deriv_h1 _ v).
  Qed.

End WeakDerivativeSmooth.

(** * 4. Examples *)

Example weak_deriv_smooth_h1 `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (c : R) (g : Lp (interval_measure 0 1) 2)
  : IsWeakDerivSmooth (h1_class (c, g)) g
  := fst (weak_deriv_smooth_iff _ g) (weak_deriv_h1 c g).
