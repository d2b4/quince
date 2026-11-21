(** The indefinite integral [lint] of [PDE/IndefiniteIntegral] against
    the Riemann integral, and as a map [L²(0, 1) → L²(0, 1)]: for [γ]
    continuous on [R] and [0 ≤ x ≤ 1], [lint [γ] x] is the Riemann
    integral of [γ] over [[0, x]] ([lint_riemann]), so it has derivative
    [γ x] at each [x] of [(0, 1)] ([derivable_lint]); the class of a
    continuous [f] has norm at most any bound of [|f|] on [[0, 1]]
    ([l2i_class_norm_le]); and the class of [lint g] is linear in [g]
    with norm at most [‖g‖] ([lint_l2_norm]).

    Written here, following J. K. Hunter, Notes on Partial Differential
    Equations (UC Davis, revised 2014-06-18), Example 3.59, p. 79: for
    [g ∈ L¹(a, b)], [f(x) = ∫ₐˣ g(t) dt] has [f' = g] almost everywhere.
    This file proves the derivative only for continuous [g] and at every
    point of [(0, 1)]; the almost-everywhere statement for [g ∈ L²] needs
    Lebesgue's differentiation theorem, which is not proved.

    Contents:
    1. Continuous functions
    2. The indefinite integral in [L²]
    3. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Colimits.Quotient.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import Integral.
From Quince.Analysis Require Import IntegralLinear.
From Quince.Analysis Require Import Primitive.
From Quince.Analysis Require Import Sqrt.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.LinearAlgebra Require Import InnerProductNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import MeasurableReal.
From Quince.Measure Require Import Integral.
From Quince.Measure Require Import AlmostEverywhere.
From Quince.Measure Require Import IndicatorReal.
From Quince.Measure Require Import LebesgueIntervals.
From Quince.Measure Require Import LebesgueRiemann.
From Quince.Measure Require Import LebesgueContinuous.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Inner.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.PDE Require Import IndefiniteIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section IndefiniteIntegralRiemann.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).

  (** * 1. Continuous functions *)

  (** The class in [L²(0, 1)] of a function continuous on [R]. *)
  Definition l2i_class `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (hf : forall x, continuity_pt f x) : Lp mu 2
    := lp_class mu 2 (Build_LpFun mu 2 f (islp_interval_continuous 0 1 f hf)).

  (** [‖[f]‖ ≤ K] when [|f| ≤ K] on [[0, 1]]. *)
  Lemma l2i_class_norm_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (hf : forall x, continuity_pt f x) (K : R) (hK : 0 ≤ K)
    (b : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ K)
    : inner_norm (l2_qinner mu) (l2i_class f hf) ≤ K.
  Proof.
    pose proof (Rlt_le_incl _ _ Rlt_0_1) as h01.
    unfold inner_norm, ip_norm. rewrite <- (sqrt_square K hK).
    refine (sqrt_le_mono _ _ (inner_self_nonneg (l2_qinner mu) _) _).
    assert (hff : forall x, continuity_pt (fun t => f t * f t) x)
      by (intros x; exact (continuity_pt_mult _ _ x (hf x) (hf x))).
    change (l2_inner mu f f ≤ K * K).
    rewrite (l2_interval_riemann 0 1 f f hf hf (cont_integrable _ hff 0 1 h01)).
    refine (Rle_trans _ _ _ (RiemannInt_le _ (fun _ => K * K) 0 1 _
              (cont_integrable _ (continuity_pt_const (K * K)) 0 1 h01)
              (fun y l u => sq_le_of_abs_le _ _ (b y l u))) _).
    rewrite RiemannInt_const. assert (e : K * K * (1 - 0) = K * K) by cring_paths.
    rewrite e. exact (Rle_refl _).
  Qed.

  Theorem lint_riemann `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (hf : forall x, continuity_pt f x) (x : R) (l : 0 ≤ x) (u : x ≤ 1)
    (pr : Riemann_integrable f 0 x)
    : lint (l2i_class f hf) x = RiemannInt f 0 x pr.
  Proof.
    change (l2_inner mu f (rind (ico 0 x)) = RiemannInt f 0 x pr). rewrite l2_inner_at.
    pose proof (measurable_of_continuity_pt f hf) as mf.
    pose proof (measurable_rind (ico 0 x) (measurable_ico 0 x)).
    pose proof (measurable_real_mult f (rind (ico 0 x))).
    rewrite (integral_interval 0 1 (fun t => f t * rind (ico 0 x) t)).
    rewrite (lebesgue_riemann f (locally_bounded_continuous f hf) 0 x pr).
    apply integral_ext. intros t. unfold piece.
    destruct (LEM (ico 0 x t) _) as [[l' u'] | n].
    - rewrite (rind_in (ico 0 1) t (l', Rlt_le_trans _ _ _ u' u)). cring_paths.
    - rewrite (rind_out (ico 0 x) t n). cring_paths.
  Qed.

  Theorem derivable_lint `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : R -> R) (hf : forall x, continuity_pt f x) (x : R) (l : 0 < x) (u : x < 1)
    : derivable_pt_lim (lint (l2i_class f hf)) x (f x).
  Proof.
    assert (hd : 0 < Rmin x (1 - x)) by (apply Rmin_pos; linarith).
    refine (derivable_pt_lim_local (primitive f hf 0) _ x (f x) _ hd _
              (derivable_pt_lim_primitive f hf 0 x)).
    intros y hy. unfold Rdist in hy.
    pose proof (Rmin_l x (1 - x)). pose proof (Rmin_r x (1 - x)).
    pose proof (Rle_abs (y - x)). pose proof (Rle_abs (- (y - x))).
    rewrite Rabs_Ropp in *.
    assert (y0 : 0 ≤ y) by linarith.
    assert (y1 : y ≤ 1) by linarith.
    rewrite (primitive_le f hf 0 y y0 (cont_integrable f hf 0 y y0)).
    exact (lint_riemann f hf y y0 y1 _)^.
  Qed.

  (** * 2. The indefinite integral in [L²] *)

  Definition lint_l2 `{lem : ExcludedMiddle} `{ua : Univalence} (g : Lp mu 2) : Lp mu 2
    := l2i_class (lint g) (continuity_pt_lint g).

  Lemma lint_l2_plus `{lem : ExcludedMiddle} `{ua : Univalence} (g h : Lp mu 2)
    : lint_l2 (g + h) = lint_l2 g + lint_l2 h.
  Proof. apply lp_class_eq. exact (ae_of_all mu _ (fun t => lint_plus g h t)). Qed.

  Lemma lint_l2_scalar `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) (g : Lp mu 2)
    : lint_l2 (scalar c g) = scalar c (lint_l2 g).
  Proof. apply lp_class_eq. exact (ae_of_all mu _ (fun t => lint_scalar c g t)). Qed.

  Theorem lint_l2_norm `{lem : ExcludedMiddle} `{ua : Univalence} (g : Lp mu 2)
    : inner_norm (l2_qinner mu) (lint_l2 g) ≤ inner_norm (l2_qinner mu) g.
  Proof.
    exact (l2i_class_norm_le (lint g) (continuity_pt_lint g) _
             (inner_norm_nonneg (l2_qinner mu) g) (fun x _ _ => lint_bound g x)).
  Qed.

End IndefiniteIntegralRiemann.

(** * 3. Examples *)

Example l2i_class_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (f : R -> R) (hf : forall x, continuity_pt f x)
  : l2_qinner (interval_measure 0 1) (l2i_class f hf) (l2i_class f hf)
    = l2_inner (interval_measure 0 1) f f
  := idpath.

Example lint_l2_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (g : Lp (interval_measure 0 1) 2)
  : lint_l2 g = l2i_class (lint g) (continuity_pt_lint g)
  := idpath.

(** The indefinite integral of [1] at [x ∈ [0, 1]] is [x]. *)
Example lint_const_one `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (x : R) (l : 0 ≤ x) (u : x ≤ 1)
  : lint (l2i_class (fun _ => 1) (continuity_pt_const 1)) x = x.
Proof.
  rewrite (lint_riemann _ _ x l u (cont_integrable _ (continuity_pt_const 1) 0 x l)).
  refine (RiemannInt_const 1 0 x _ @ _). cring_paths.
Qed.
