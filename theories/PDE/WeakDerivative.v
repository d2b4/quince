(** Weak derivatives in [L²(0, 1)]. A test function is a [φ] with a
    derivative [φ'] at every point, [φ'] continuous, and
    [φ(0) = 0 = φ(1)] ([IsTestFun]); [v] is a weak derivative of [u]
    when [⟨u, φ'⟩ = − ⟨v, φ⟩] for every test function ([IsWeakDeriv]).
    The point [(c, g)] of [PDE/SobolevH1]'s [H¹] has weak derivative [g]
    ([weak_deriv_h1]), by [PDE/IntegrationByParts]. du Bois-Reymond's
    lemma in [L²]: a class orthogonal to every [φ'] is a constant
    ([du_bois_reymond_l2]). Hence a class with a weak derivative [v] in
    [L²] is [h1_class (c, v)] for one [c] ([h1_of_weak_deriv]).

    Written here, following J. K. Hunter, Notes on Partial Differential
    Equations (UC Davis, revised 2014-06-18), Definition 3.1, p. 47 (a
    weak derivative against the test functions [C_c^∞(Ω)]), and
    Proposition 3.6, p. 49 (a weakly differentiable [f : (a, b) → R]
    with [f' = 0] is constant). The test functions here are the [C¹]
    functions on [R] vanishing at [0] and [1], a larger class than
    [C_c^∞((0, 1))], so a weak derivative here is one in Hunter's sense;
    the converse is not proved. Proposition 3.6 is proved for [f] in
    [L²], as an equality of classes, with its hypothesis (3.3),
    [∫ f φ' = 0], asked of that larger class, so for fewer [f]; Hunter's
    proof subtracts a multiple of a fixed bump [η], which the constant
    [1] replaces here.

    Contents:
    1. Test functions
    2. Weak derivatives
    3. du Bois-Reymond's lemma in [L²]
    4. Classes with a weak derivative
    5. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Colimits.Quotient.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import Integral.
From Quince.Analysis Require Import Primitive.
From Quince.Analysis Require Import FTC.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import AlmostEverywhere.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Inner.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.PDE Require Import IndefiniteIntegral.
From Quince.PDE Require Import IndefiniteIntegralRiemann.
From Quince.PDE Require Import SobolevH1.
From Quince.PDE Require Import IntegrationByParts.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Test functions *)

(** [φ] is a test function on [(0, 1)] with derivative [φ']. *)
Record IsTestFun `{lem : ExcludedMiddle} `{ua : Univalence} (phi dphi : R -> R) : Type
  := Build_IsTestFun {
    test_deriv : forall x, derivable_pt_lim phi x (dphi x) ;
    test_cont : forall x, continuity_pt dphi x ;
    test_zero : phi 0 = 0 ;
    test_one : phi 1 = 0 }.

Arguments Build_IsTestFun {lem ua phi dphi} _ _ _ _.
Arguments test_deriv {lem ua phi dphi} _ _.
Arguments test_cont {lem ua phi dphi} _ _.
Arguments test_zero {lem ua phi dphi} _.
Arguments test_one {lem ua phi dphi} _.

Section WeakDerivative.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).

  Lemma continuity_pt_test `{lem : ExcludedMiddle} `{ua : Univalence}
      {phi dphi : R -> R} (t : IsTestFun phi dphi) (x : R)
    : continuity_pt phi x.
  Proof. exact (derivable_continuous_pt phi x _ (test_deriv t x)). Qed.

  (** The classes [[φ]] and [[φ']] in [L²(0, 1)]. *)
  Definition test_class `{lem : ExcludedMiddle} `{ua : Univalence}
      {phi dphi : R -> R} (t : IsTestFun phi dphi) : Lp mu 2
    := l2i_class phi (continuity_pt_test t).

  Definition test_der_class `{lem : ExcludedMiddle} `{ua : Univalence}
      {phi dphi : R -> R} (t : IsTestFun phi dphi) : Lp mu 2
    := l2i_class dphi (test_cont t).

  (** [∫₀ˣ φ' = φ x] on [[0, 1]]. *)
  Lemma lint_test `{lem : ExcludedMiddle} `{ua : Univalence}
      {phi dphi : R -> R} (t : IsTestFun phi dphi) (x : R) (l : 0 ≤ x) (u : x ≤ 1)
    : lint (test_der_class t) x = phi x.
  Proof.
    unfold test_der_class.
    rewrite (lint_riemann dphi (test_cont t) x l u (cont_integrable dphi (test_cont t) 0 x l)).
    rewrite (FTC_Riemann phi dphi 0 x _ (fun y _ _ => test_deriv t y)), (test_zero t).
    cring_paths.
  Qed.

  Lemma lint_l2_test `{lem : ExcludedMiddle} `{ua : Univalence}
      {phi dphi : R -> R} (t : IsTestFun phi dphi)
    : lint_l2 (test_der_class t) = test_class t.
  Proof.
    exact (l2i_class_agree _ _ _ _ (lint_test t)).
  Qed.

  (** [⟨1, φ'⟩ = φ(1) − φ(0) = 0]. *)
  Lemma inner_one_test `{lem : ExcludedMiddle} `{ua : Univalence}
      {phi dphi : R -> R} (t : IsTestFun phi dphi)
    : l2_qinner mu l2i_one (test_der_class t) = 0.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    rewrite (inner_sym (l2_qinner mu)), <- (lint_right _ 1 (Rle_refl _)).
    rewrite (lint_test t 1 (Rlt_le_incl _ _ Rlt_0_1) (Rle_refl _)). exact (test_one t).
  Qed.

  (** * 2. Weak derivatives *)

  (** [v] is a weak derivative of [u]: [⟨u, φ'⟩ = − ⟨v, φ⟩] for every test
      function [φ]. *)
  Definition IsWeakDeriv `{lem : ExcludedMiddle} `{ua : Univalence} (u v : Lp mu 2) : Type
    := forall (phi dphi : R -> R) (t : IsTestFun phi dphi),
         l2_qinner mu u (test_der_class t) = - l2_qinner mu v (test_class t).

  (** [⟨∫₀ˣ g, φ'⟩ = − ⟨g, φ⟩], by [lint_by_parts]. *)
  Lemma lint_l2_test_inner `{lem : ExcludedMiddle} `{ua : Univalence} (g : Lp mu 2)
      {phi dphi : R -> R} (t : IsTestFun phi dphi)
    : l2_qinner mu (lint_l2 g) (test_der_class t) = - l2_qinner mu g (test_class t).
  Proof.
    pose proof (lint_by_parts g (test_der_class t)) as b.
    rewrite lint_l2_test, (lint_test t 1 (Rlt_le_incl _ _ Rlt_0_1) (Rle_refl _)), (test_one t) in b.
    refine (_ @ ap (fun s => s - l2_qinner mu g (test_class t)) b @ _); cring_paths.
  Qed.

  (** [(c, g)] has weak derivative [g]. *)
  Theorem weak_deriv_h1 `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) (g : Lp mu 2)
    : IsWeakDeriv (h1_class (c, g)) g.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    intros phi dphi t. unfold h1_class. cbn [fst snd].
    rewrite (inner_plus_l (l2_qinner mu)), (inner_scalar_l (l2_qinner mu)), inner_one_test,
      lint_l2_test_inner.
    cring_paths.
  Qed.

  (** * 3. du Bois-Reymond's lemma in [L²] *)

  (** Hunter's Proposition 3.6 in [L²(0, 1)]: a class orthogonal to the
      derivative of every test function is the constant [⟨w, 1⟩]. *)
  Theorem du_bois_reymond_l2 `{lem : ExcludedMiddle} `{ua : Univalence} (w : Lp mu 2)
    (h0 : forall (phi dphi : R -> R) (t : IsTestFun phi dphi),
        l2_qinner mu w (test_der_class t) = 0)
    : w = scalar (l2_qinner mu w l2i_one) l2i_one.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    set (m := l2_qinner mu w l2i_one).
    (* For continuous [f] with mean [k], the primitive of [f − k] is a test
       function, so [⟨w, f⟩ = k m]. *)
    assert (oc : forall (f : R -> R) (hf : forall x, continuity_pt f x),
               l2_qinner mu w (l2i_class f hf) = l2_qinner mu (l2i_class f hf) l2i_one * m).
    { intros f hf. set (k := l2_qinner mu (l2i_class f hf) l2i_one).
      assert (hd : forall x, continuity_pt (fun t => f t - k) x)
        by (intros x; exact (continuity_pt_minus _ _ x (hf x) (continuity_pt_const k x))).
      assert (ec : l2i_class (fun t => f t - k) hd = l2i_class f hf - scalar k l2i_one).
      { apply lp_class_eq. refine (ae_of_all mu _ (fun t => _)). cbn. cring_paths. }
      pose proof (Rlt_le_incl _ _ Rlt_0_1) as h01.
      assert (p1 : primitive (fun t => f t - k) hd 0 1 = 0).
      { rewrite <- (lint_primitive _ hd 1 h01 (Rle_refl _)), (lint_right _ 1 (Rle_refl _)), ec.
        rewrite (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)),
          (inner_scalar_l (l2_qinner mu)), l2i_one_inner.
        unfold k. cring_paths. }
      pose proof (h0 _ _ (Build_IsTestFun (derivable_pt_lim_primitive _ hd 0) hd
                           (primitive_a _ hd 0) p1)) as e.
      unfold test_der_class in e; cbn [test_cont] in e.
      rewrite ec, (inner_plus_r (l2_qinner mu)), (inner_neg_r (l2_qinner mu)),
        (inner_scalar_r (l2_qinner mu)) in e.
      unfold m. refine (_ @ ap (fun s => s + k * l2_qinner mu w l2i_one) e @ _); cring_paths. }
    (* So [w − m · 1] is orthogonal to a dense set, hence to itself. *)
    set (z := w - scalar m l2i_one).
    assert (zc : forall u, l2_qinner mu z u = 0).
    { refine (l2i_dense_zero (l2_qinner mu z) _ (inner_norm_nonneg _ z) (fun u v => _)
                (fun f hf _ => _)).
      - rewrite <- (inner_neg_r (l2_qinner mu)), <- (inner_plus_r (l2_qinner mu)).
        exact (inner_abs_le_norm _ _ _).
      - unfold z.
        rewrite (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)),
          (inner_scalar_l (l2_qinner mu)), oc, (inner_sym (l2_qinner mu) l2i_one).
        cring_paths. }
    apply (group_eq_of_op_inv (op := plus)). exact (inner_self_zero (l2_qinner mu) _ (zc z)).
  Qed.

  (** * 4. Classes with a weak derivative *)

  (** A class with weak derivative [v] is [h1_class (c, v)], with
      [c = ⟨u − ∫₀ˣ v, 1⟩]. *)
  Theorem h1_of_weak_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (u v : Lp mu 2)
    (d : IsWeakDeriv u v)
    : u = h1_class (l2_qinner mu (u - lint_l2 v) l2i_one, v).
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    pose proof (isleftmodule_l2 mu).
    assert (h0 : forall (phi dphi : R -> R) (t : IsTestFun phi dphi),
               l2_qinner mu (u - lint_l2 v) (test_der_class t) = 0).
    { intros phi dphi t.
      rewrite (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)), (d phi dphi t),
        lint_l2_test_inner.
      cring_paths. }
    unfold h1_class. cbn [fst snd]. rewrite <- (du_bois_reymond_l2 _ h0).
    exact (group_inv_op_cancel_r (op := plus) _ _)^.
  Qed.

End WeakDerivative.

(** * 5. Examples *)

(** The zero function is a test function, with derivative zero. *)
Example istestfun_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsTestFun (fun _ => 0) (fun _ => 0)
  := Build_IsTestFun (fun x => derivable_pt_lim_const 0 x) (continuity_pt_const 0)
       idpath idpath.

(** [x (1 − x)] is a test function, with derivative [1 − 2 x]. *)
Example istestfun_parabola `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsTestFun (fun x => x * (1 - x)) (fun x => 1 - 2 * x).
Proof.
  refine (Build_IsTestFun (fun x => _) (fun x => _) _ _).
  - assert (e : 1 * (1 - x) + x * (0 - 1) = 1 - 2 * x) by cring_paths.
    rewrite <- e.
    exact (derivable_pt_lim_mult _ _ x _ _ (derivable_pt_lim_id x)
             (derivable_pt_lim_minus _ _ x _ _ (derivable_pt_lim_const 1 x)
                (derivable_pt_lim_id x))).
  - exact (continuity_pt_minus _ _ x (continuity_pt_const 1 x)
             (continuity_pt_scal _ _ x (continuity_pt_id x))).
  - cring_paths.
  - cring_paths.
Qed.

(** [∫₀ˣ (1 − 2 t) dt = x (1 − x)], as classes; and [∫₀¹ (1 − 2 t) dt = 0]. *)
Example lint_l2_parabola `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
  : lint_l2 (test_der_class istestfun_parabola) = test_class istestfun_parabola.
Proof. exact (lint_l2_test _). Qed.

Example inner_one_parabola `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
  : l2_qinner (interval_measure 0 1) l2i_one (test_der_class istestfun_parabola) = 0.
Proof. exact (inner_one_test _). Qed.

(** The constant [c] has weak derivative [0]. *)
Example weak_deriv_const `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (c : R)
  : IsWeakDeriv (h1_class (c, 0)) 0.
Proof. exact (weak_deriv_h1 c 0). Qed.
