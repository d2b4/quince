(** Integration by parts in [L²(0, 1)]: for classes [g], [h],
    [⟨[∫₀ˣ g], h⟩ + ⟨g, [∫₀ˣ h]⟩ = (∫₀¹ g) (∫₀¹ h)] ([lint_by_parts]).
    The proof is by density: the classes of continuous functions zero
    off [(0, 1)] are dense in [L²(0, 1)] ([l2i_dense]), so a functional
    on [L²(0, 1)] that is Lipschitz for the norm and vanishes on them
    vanishes ([l2i_dense_zero]), and for
    continuous functions the identity is the Riemann integration by
    parts ([lint_by_parts_continuous]). Classes of continuous functions
    that agree on [[0, 1]] are equal ([l2i_class_agree]).

    Written here, following J. K. Hunter, Notes on Partial Differential
    Equations (UC Davis, revised 2014-06-18), Theorem 3.62, (3.19),
    p. 79: [∫ₐᵇ f g' = f(b) g(b) − f(a) g(a) − ∫ₐᵇ f' g] for absolutely
    continuous [f], [g]. Here [a = 0], [b = 1], [f = ∫₀ˣ g] and
    [g = ∫₀ˣ h] with [g], [h] in [L²], so [f' = g] and [g' = h] are
    taken as the classes themselves; Hunter's statement for all
    absolutely continuous functions is not proved.

    Contents:
    1. Classes of continuous functions
    2. A density principle
    3. Integration by parts
    4. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Colimits.Quotient.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import Integral.
From Quince.Analysis Require Import Primitive.
From Quince.Analysis Require Import IntegrationRules.
From Quince.Analysis Require Import Sqrt.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.LinearAlgebra Require Import InnerProductNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import MeasurableReal.
From Quince.Measure Require Import Integral.
From Quince.Measure Require Import IntegralLinear.
From Quince.Measure Require Import AlmostEverywhere.
From Quince.Measure Require Import IndicatorReal.
From Quince.Measure Require Import LebesgueIntervals.
From Quince.Measure Require Import LebesgueBorel.
From Quince.Measure Require Import LebesgueRiemann.
From Quince.Measure Require Import LpIntegrable.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Inner.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.Measure Require Import IntervalDense.
From Quince.PDE Require Import IndefiniteIntegral.
From Quince.PDE Require Import IndefiniteIntegralRiemann.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section IntegrationByParts.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).

  (** * 1. Classes of continuous functions *)

  (** Classes of continuous functions that agree on [[0, 1]] are equal. *)
  Lemma l2i_class_agree `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : R -> R) (hf : forall x, continuity_pt f x) (hg : forall x, continuity_pt g x)
    (e : forall x, 0 ≤ x -> x ≤ 1 -> f x = g x)
    : l2i_class f hf = l2i_class g hg.
  Proof.
    apply (group_eq_of_op_inv (op := plus)). apply (inner_self_zero (l2_qinner mu)).
    change (l2_inner mu (fun t => f t + - g t) (fun t => f t + - g t) = 0). rewrite l2_inner_at.
    pose proof (measurable_of_continuity_pt f hf). pose proof (measurable_of_continuity_pt g hg).
    pose proof (measurable_real_mult (fun t => f t + - g t) (fun t => f t + - g t)).
    rewrite (integral_interval 0 1 (fun x => (f x - g x) * (f x - g x))).
    refine (integral_ext _ (fun _ => 0) (fun t => _) @ Integrable.integral_zero _).
    unfold piece. destruct (LEM (ico 0 1 t) _) as [[l u] | n].
    - rewrite (e t l (Rlt_le_incl _ _ u)). cring_paths.
    - rewrite (rind_out (ico 0 1) t n). cring_paths.
  Qed.

  Lemma continuity_pt_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (hf : forall x, continuity_pt f x) (x : R)
    : continuity_pt (primitive f hf 0) x.
  Proof. exact (derivable_continuous_pt _ x _ (derivable_pt_lim_primitive f hf 0 x)). Qed.

  (** On [[0, 1]], [∫₀ˣ [f]] is the primitive of [f] from [0]. *)
  Lemma lint_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (hf : forall x, continuity_pt f x) (x : R) (l : 0 ≤ x) (u : x ≤ 1)
    : lint (l2i_class f hf) x = primitive f hf 0 x.
  Proof.
    rewrite (primitive_le f hf 0 x l (cont_integrable f hf 0 x l)).
    exact (lint_riemann f hf x l u _).
  Qed.

  Lemma lint_l2_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (hf : forall x, continuity_pt f x)
    : lint_l2 (l2i_class f hf)
      = l2i_class (primitive f hf 0) (continuity_pt_primitive f hf).
  Proof. exact (l2i_class_agree _ _ _ _ (lint_primitive f hf)). Qed.

  (** [‖[f] − [g]‖] is the [L²] norm of [f − g]. *)
  Lemma inner_norm_lp_class `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : LpFun mu 2)
    : inner_norm (l2_qinner mu) (lp_class mu 2 f - lp_class mu 2 g)
      = lp_norm mu 2 (fun x => f x - g x).
  Proof.
    unfold inner_norm, ip_norm.
    change (sqrt (l2_inner mu (fun t => f t + - g t) (fun t => f t + - g t))
            = lp_norm mu 2 (fun x => f x - g x)).
    rewrite <- (lp_norm_square mu (fun x => f x - g x)).
    exact (sqrt_square _ (lp_norm_nonneg mu 2 _)).
  Qed.

  (** * 2. A density principle *)

  (** Classes of continuous functions zero off [(0, 1)] are dense in
      [L²(0, 1)]. *)
  Theorem l2i_dense `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : Lp mu 2) (eps : R) (he : 0 < eps)
    : merely {f : R -> R & {hf : forall x, continuity_pt f x &
        ((forall x, (x ≤ 0) + (1 ≤ x) -> f x = 0)
         * (inner_norm (l2_qinner mu) (u - l2i_class f hf) < eps))%type}}.
  Proof.
    revert u. srapply Quotient_ind_hprop. intros f. cbn beta.
    pose proof (continuous_dense_l2_interval 0 1 f eps he) as d.
    strip_truncations. destruct d as [g [[gc gz] gn]].
    refine (tr (g; (gc; (gz, _)))).
    rewrite <- (inner_norm_lp_class f (Build_LpFun mu 2 g (islp_interval_continuous 0 1 g gc)))
      in gn.
    exact gn.
  Qed.

  (** A functional on [L²(0, 1)], Lipschitz for the norm, that vanishes on
      the classes of continuous functions zero off [(0, 1)] vanishes. *)
  Theorem l2i_dense_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (F : Lp mu 2 -> R) (C : R) (hC : 0 ≤ C)
    (hF : forall u v, Rabs (F u - F v) ≤ C * inner_norm (l2_qinner mu) (u - v))
    (h0 : forall (f : R -> R) (hf : forall x, continuity_pt f x),
        (forall x, (x ≤ 0) + (1 ≤ x) -> f x = 0) -> F (l2i_class f hf) = 0)
    (u : Lp mu 2)
    : F u = 0.
  Proof.
    assert (a : Rabs (F u) ≤ 0).
    { apply Rle_of_le_plus. intros eps he.
      assert (C1 : 0 < C + 1) by linarith.
      pose (r := eps / (C + 1)).
      assert (hr : 0 < r) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ C1)).
      pose proof (l2i_dense u r hr) as d.
      strip_truncations. destruct d as [g [gc [gz gn]]].
      pose proof (hF u (l2i_class g gc)) as b.
      rewrite (h0 g gc gz) in b.
      assert (z : F u - 0 = F u) by cring_paths.
      rewrite z in b.
      pose proof (Rmult_le_compat_l _ _ _ hC (Rlt_le_incl _ _ gn)) as m.
      assert (e : C * r + r = eps) by (unfold r; cfield_lra).
      linarith. }
    apply Rabs_eq_0. exact (Rle_antisym _ _ a (Rabs_pos _)).
  Qed.

  (** * 3. Integration by parts *)

  Theorem lint_by_parts_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : R -> R) (hf : forall x, continuity_pt f x) (hg : forall x, continuity_pt g x)
    : l2_qinner mu (lint_l2 (l2i_class f hf)) (l2i_class g hg)
        + l2_qinner mu (l2i_class f hf) (lint_l2 (l2i_class g hg))
      = lint (l2i_class f hf) 1 * lint (l2i_class g hg) 1.
  Proof.
    pose proof (Rlt_le_incl _ _ Rlt_0_1) as h01.
    rewrite (lint_l2_primitive f hf), (lint_l2_primitive g hg),
      (lint_primitive f hf 1 h01 (Rle_refl _)), (lint_primitive g hg 1 h01 (Rle_refl _)).
    destruct (RiemannInt_by_parts_continuous (primitive f hf 0) f (primitive g hg 0) g 0 1 h01
                (fun x _ _ => derivable_pt_lim_primitive f hf 0 x)
                (fun x _ _ => derivable_pt_lim_primitive g hg 0 x)
                (fun x _ _ => hf x) (fun x _ _ => hg x)) as [p1 [p2 e]].
    change (l2_inner mu (primitive f hf 0) g + l2_inner mu f (primitive g hg 0)
            = primitive f hf 0 1 * primitive g hg 0 1).
    rewrite (l2_interval_riemann 0 1 _ _ (continuity_pt_primitive f hf) hg p1),
      (l2_interval_riemann 0 1 _ _ hf (continuity_pt_primitive g hg) p2), e.
    rewrite <- (lint_primitive f hf 0 (Rle_refl _) h01), (lint_left _ 0 (Rle_refl _)).
    cring_paths.
  Qed.

  Local Definition by_parts_defect `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : Lp mu 2) : R
    := l2_qinner mu (lint_l2 g) h + l2_qinner mu g (lint_l2 h) - lint g 1 * lint h 1.

  Local Lemma by_parts_defect_sym `{lem : ExcludedMiddle} `{ua : Univalence} (g h : Lp mu 2)
    : by_parts_defect g h = by_parts_defect h g.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip. unfold by_parts_defect.
    rewrite (inner_sym (l2_qinner mu) (lint_l2 g) h), (inner_sym (l2_qinner mu) g (lint_l2 h)).
    cring_paths.
  Qed.

  Local Lemma lint_l2_minus `{lem : ExcludedMiddle} `{ua : Univalence} (g h : Lp mu 2)
    : lint_l2 (g - h) = lint_l2 g - lint_l2 h.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    apply lp_class_eq. refine (ae_of_all mu _ (fun t => _)). cbn.
    unfold lint. rewrite (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)). reflexivity.
  Qed.

  Local Lemma by_parts_defect_lip `{lem : ExcludedMiddle} `{ua : Univalence} (h u v : Lp mu 2)
    : Rabs (by_parts_defect u h - by_parts_defect v h)
      ≤ (3 * inner_norm (l2_qinner mu) h) * inner_norm (l2_qinner mu) (u - v).
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    assert (e : by_parts_defect u h - by_parts_defect v h = by_parts_defect (u - v) h).
    { unfold by_parts_defect, lint. rewrite lint_l2_minus.
      rewrite (inner_plus_l (l2_qinner mu) (lint_l2 u) (- lint_l2 v) h),
        (inner_neg_l (l2_qinner mu) (lint_l2 v) h),
        (inner_plus_l (l2_qinner mu) u (- v) (lint_l2 h)), (inner_neg_l (l2_qinner mu) v (lint_l2 h)),
        (inner_plus_l (l2_qinner mu) u (- v) (l2i_ind 1)), (inner_neg_l (l2_qinner mu) v (l2i_ind 1)).
      cring_paths. }
    rewrite e. unfold by_parts_defect.
    set (w := u - v).
    pose proof (inner_norm_nonneg (l2_qinner mu) w) as nw.
    pose proof (inner_norm_nonneg (l2_qinner mu) h) as nh.
    pose proof (Rle_trans _ _ _ (inner_abs_le_norm (l2_qinner mu) (lint_l2 w) h)
                  (Rmult_le_compat_r _ _ _ nh (lint_l2_norm w))) as a1.
    pose proof (Rle_trans _ _ _ (inner_abs_le_norm (l2_qinner mu) w (lint_l2 h))
                  (Rmult_le_compat_l _ _ _ nw (lint_l2_norm h))) as a2.
    pose proof (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rabs_pos _) (lint_bound w 1))
                  (Rmult_le_compat_l _ _ _ nw (lint_bound h 1))) as a3.
    rewrite <- Rabs_mult in a3.
    pose proof (Rabs_triang (l2_qinner mu (lint_l2 w) h + l2_qinner mu w (lint_l2 h))
                  (- (lint w 1 * lint h 1))) as t1.
    pose proof (Rabs_triang (l2_qinner mu (lint_l2 w) h) (l2_qinner mu w (lint_l2 h))) as t2.
    rewrite Rabs_Ropp in t1.
    assert (c : 3 * inner_norm (l2_qinner mu) h * inner_norm (l2_qinner mu) w
                = 3 * (inner_norm (l2_qinner mu) w * inner_norm (l2_qinner mu) h)) by cring_paths.
    rewrite c. linarith.
  Qed.

  (** Hunter's (3.19) on [[0, 1]] for [∫₀ˣ g] and [∫₀ˣ h]. *)
  Theorem lint_by_parts `{lem : ExcludedMiddle} `{ua : Univalence} (g h : Lp mu 2)
    : l2_qinner mu (lint_l2 g) h + l2_qinner mu g (lint_l2 h) = lint g 1 * lint h 1.
  Proof.
    assert (n3 : forall k : Lp mu 2, 0 ≤ 3 * inner_norm (l2_qinner mu) k).
    { intros k. pose proof (inner_norm_nonneg (l2_qinner mu) k). linarith. }
    (* First [h] continuous, by density in [g]; then any [h], by density in [h]. *)
    assert (step : forall (f : R -> R) (hf : forall x, continuity_pt f x) (u : Lp mu 2),
               by_parts_defect u (l2i_class f hf) = 0).
    { intros f hf.
      refine (l2i_dense_zero (fun u => by_parts_defect u (l2i_class f hf)) _ (n3 _)
                (by_parts_defect_lip _) _).
      intros k hk _. unfold by_parts_defect. rewrite lint_by_parts_continuous. cring_paths. }
    assert (d : by_parts_defect g h = 0).
    { rewrite by_parts_defect_sym.
      refine (l2i_dense_zero (fun u => by_parts_defect u g) _ (n3 _) (by_parts_defect_lip _) _ h).
      intros k hk _. cbn beta. rewrite by_parts_defect_sym. exact (step k hk g). }
    unfold by_parts_defect in d. linarith.
  Qed.

End IntegrationByParts.

(** * 4. Examples *)

Example lint_by_parts_self `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (g : Lp (interval_measure 0 1) 2)
  : l2_qinner (interval_measure 0 1) (lint_l2 g) g
      + l2_qinner (interval_measure 0 1) g (lint_l2 g)
    = lint g 1 * lint g 1.
Proof. exact (lint_by_parts g g). Qed.
