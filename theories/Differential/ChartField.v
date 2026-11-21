(** A vector field read in a chart, as a smooth map on a ball of [Rⁿ]. Let [X] be a vector field
    on [M], [i] a chart, and [B̄(c, r) ⊆ Vcᵢ] a closed ball. With [β] the chart bump of
    Differential/ChartBump and [Yⱼ] the cut-off coordinates of Differential/TangentChart, both
    made from [b = ball_bump c r], the chart field is

      [Fⱼ(y) = ((X Yⱼ)(ψᵢ y) - (yⱼ - cⱼ) (X β)(ψᵢ y)) / b(y)]  ([chart_field]).

    It is smooth on the open ball [B(c, r)], where [b > 0] ([chart_field_smooth]), and it gives
    [X] there:

      [(X f)(ψᵢ y) = Σⱼ Fⱼ(y) ∂ⱼ(f ∘ ψᵢ)(y)]  ([chart_field_expand]).

    The coefficients of [X] at [p = ψᵢ y] are its chart coordinates [aⱼ]
    (Differential/VectorField's [vector_field_chart]). On [Vcᵢ], [Yⱼ ∘ ψᵢ] is
    [(β ∘ ψᵢ)(z) (zⱼ - cⱼ)], so [∂ₖ(Yⱼ ∘ ψᵢ)(y) = ∂ₖ(β ∘ ψᵢ)(y) (yⱼ - cⱼ) + b(y) δⱼₖ]
    ([chart_coord_partial_at]); expanding [X Yⱼ] and [X β] in the chart gives
    [X Yⱼ = (yⱼ - cⱼ) X β + b aⱼ], so [aⱼ = Fⱼ(y)] ([chart_field_coeff]). A bump equal to [1] near
    a point would make [Fⱼ] the plain [X Yⱼ]; the quotient by [b] takes its place, as the product
    by [β²] does in Differential/TangentChart.

    Written here, following Michor, *Topics in Differential Geometry* (2008), author's PDF,
    the proof of Lemma 3.6, p. 23 (rendered 2026-11-20): "In a chart (U, u) on M with x ∈ U the
    equation c'(t) = X(c(t)) is a system of ordinary differential equations"; this file writes
    that system down.

    Contents:
    1. The chart field
    2. Smoothness on the ball
    3. The chart field gives the vector field

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Orders Subsets CRingTactic
  CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives PartialIncrement OpenVec OpenSubsets.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Differential Require Import CkOn CkOnCompose SmoothOn SmoothLocal Chart Atlas SmoothBump
  ClosedBall ChartBump ChartExtend Tangent ChartDerivation TangentChart TangentBasis SmoothInv
  VectorField.

Local Open Scope hierarchy_scope.

Section ChartField.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{PropResizing} {M : Type} `{IsTopology M}
    `{!IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}.

  Local Notation V := (fvec (R := R) n).

  (** * 1. The chart field *)

  (** The chart bump [β], as a smooth function. *)
  Definition chart_bump_sf (i : I) (c : V) (r : R) (sB : subset (vec_closed_ball c r) (Vc i))
    : smooth_function psi Vc
    := (chart_bump Uc phi i c r; chart_bump_smooth Uc phi psi Vc i c r sB).

  Example chart_bump_sf_at (i : I) (c : V) (r : R) (sB : subset (vec_closed_ball c r) (Vc i))
      (z : M)
    : (chart_bump_sf i c r sB).1 z = chart_bump Uc phi i c r z
    := idpath.

  Definition chart_field (X : vector_field psi Vc) (i : I) (c : V) (r : R)
      (sB : subset (vec_closed_ball c r) (Vc i)) (y : V) : V
    := fun j => ((X.1 (chart_coord Uc phi psi Vc i c r sB j)).1 (psi i y)
                 - (y j - c j) * (X.1 (chart_bump_sf i c r sB)).1 (psi i y)) / ball_bump c r y.

  Example chart_field_at (X : vector_field psi Vc) (i : I) (c : V) (r : R)
      (sB : subset (vec_closed_ball c r) (Vc i)) (y : V) (j : Fin n)
    : chart_field X i c r sB y j
      = ((X.1 (chart_coord Uc phi psi Vc i c r sB j)).1 (psi i y)
         - (y j - c j) * (X.1 (chart_bump_sf i c r sB)).1 (psi i y)) / ball_bump c r y
    := idpath.

  (** * 2. Smoothness on the ball *)

  Lemma open_ball_sub (i : I) (c : V) (r : R) (sB : subset (vec_closed_ball c r) (Vc i))
    : subset (vec_open_ball c r) (Vc i).
  Proof. intros y hy. exact (sB y (Rlt_le_incl _ _ hy)). Qed.

  Theorem chart_field_smooth (X : vector_field psi Vc) (i : I) (c : V) (r : R)
      (sB : subset (vec_closed_ball c r) (Vc i)) (j : Fin n)
    : IsSmoothOn (vec_open_ball c r) (fun y => chart_field X i c r sB y j).
  Proof.
    pose proof (isopenvec_open_ball c r) as oB.
    pose proof (open_ball_sub i c r sB) as sV.
    pose proof (issmoothon_subset _ _ sV _ ((X.1 (chart_coord Uc phi psi Vc i c r sB j)).2 i)) as hY.
    pose proof (issmoothon_subset _ _ sV _ ((X.1 (chart_bump_sf i c r sB)).2 i)) as hb.
    pose proof (issmoothon_plus _ oB _ _ (issmoothon_coord _ oB j) (issmoothon_const _ oB (- c j)))
      as hc.
    pose proof (issmoothon_plus _ oB _ _ hY
                  (issmoothon_mult _ oB _ _ (issmoothon_const _ oB (- 1))
                     (issmoothon_mult _ oB _ _ hc hb))) as hnum.
    pose proof (issmoothon_compose _ oB pos_line isopenvec_pos_line (fun y _ => ball_bump c r y)
                  (fun z => / z fin_last) (fun y hy => ball_bump_pos c r y hy)
                  (fun _ => ball_bump_smooth c r _) rinv_smooth) as hinv.
    refine (issmoothon_ext _ _ _ (fun y _ => _) (issmoothon_mult _ oB _ _ hnum hinv)).
    cbn beta. unfold chart_field. cring_paths.
  Qed.

  Corollary chart_field_c1 (X : vector_field psi Vc) (i : I) (c : V) (r : R)
      (sB : subset (vec_closed_ball c r) (Vc i))
    : IsCkMapOn (vec_open_ball c r) 1 (chart_field X i c r sB).
  Proof. intro j. exact (issmoothon_isckon _ _ (chart_field_smooth X i c r sB j) 1%nat). Qed.

  (** * 3. The chart field gives the vector field *)

  (** The chart derivation at [ψᵢ y] is the partial at [y]. *)
  Lemma chart_derivation_read (i : I) (y : V) (vy : Vc i y) (j : Fin n) (g : smooth_function psi Vc)
    : (chart_derivation Uc phi psi Vc i (psi i y) (chart_maps_from (IsChart := atlas_chart i) y vy) j).1 g
      = chart_partial Uc phi psi Vc g i y vy j.
  Proof.
    refine (chart_partial_eq Uc phi psi Vc g i _ _ j _ _).
    exact (transport (fun w => rpartial _ w j _) (chart_right (IsChart := atlas_chart i) y vy)^
             (chart_partial_spec Uc phi psi Vc g i y vy j)).
  Qed.

  (** [∂ₖ(Yⱼ ∘ ψᵢ)(y) = ∂ₖ(β ∘ ψᵢ)(y) (yⱼ - cⱼ) + b(y) δⱼₖ] at every [y] of [Vcᵢ]. *)
  Lemma chart_coord_partial_at (i : I) (c : V) (r : R) (sB : subset (vec_closed_ball c r) (Vc i))
      (y : V) (vy : Vc i y) (j k : Fin n)
    : chart_partial Uc phi psi Vc (chart_coord Uc phi psi Vc i c r sB j) i y vy k
      = chart_partial Uc phi psi Vc (chart_bump_sf i c r sB) i y vy k * (y j - c j)
        + ball_bump c r y * fbasis n j k.
  Proof.
    apply chart_partial_eq.
    pose proof (atlas_open_cod Uc phi psi Vc i y vy) as ho. strip_truncations.
    destruct ho as [d [pd hd]].
    assert (hcoord : rpartial (fun z => z j - c j) y k (fbasis n j k)).
    { refine (transport (rpartial _ y k) _
                (derivable_pt_lim_plus _ _ _ _ _ (rpartial_coord j y k)
                   (derivable_pt_lim_const (- c j) _))).
      cring_paths. }
    pose proof (rpartial_mult _ _ y k _ _
                  (chart_partial_spec Uc phi psi Vc (chart_bump_sf i c r sB) i y vy k) hcoord) as h.
    pose proof (chart_maps_from (IsChart := atlas_chart i) y vy) as uy.
    refine (rpartial_local _ _ y k _ d pd _ (transport (rpartial _ y k) _ h)).
    - intros q hq. pose proof (hd q hq) as vq.
      pose proof (chart_maps_from (IsChart := atlas_chart i) _ vq) as uq.
      change (chart_bump Uc phi i c r (psi i (y + q)) * ((y + q) j - c j)
              = chart_extend Uc phi i c r (fun z => z j - c j) (psi i (y + q))).
      rewrite (chart_bump_on Uc phi i c r _ uq), (chart_extend_on Uc phi i c r _ _ uq).
      rewrite (chart_right (IsChart := atlas_chart i) _ vq). reflexivity.
    - change (chart_partial Uc phi psi Vc (chart_bump_sf i c r sB) i y vy k * (y j - c j)
              + chart_bump Uc phi i c r (psi i y) * fbasis n j k
              = chart_partial Uc phi psi Vc (chart_bump_sf i c r sB) i y vy k * (y j - c j)
                + ball_bump c r y * fbasis n j k).
      rewrite (chart_bump_on Uc phi i c r _ uy), (chart_right (IsChart := atlas_chart i) y vy).
      reflexivity.
  Qed.

  (** The coefficients of [X] at [ψᵢ y] in the chart are the chart field at [y]. *)
  Theorem chart_field_coeff (X : vector_field psi Vc) (i : I) (c : V) (r : R)
      (sB : subset (vec_closed_ball c r) (Vc i)) (y : V) (hy : vec_open_ball c r y) (vy : Vc i y)
    (j : Fin n)
    : tangent_space_chart Uc phi psi Vc i (psi i y) (chart_maps_from (IsChart := atlas_chart i) y vy)
        (vector_field_at psi Vc X (psi i y)) j
      = chart_field X i c r sB y j.
  Proof.
    set (u := chart_maps_from (IsChart := atlas_chart i) y vy).
    set (a := tangent_space_chart Uc phi psi Vc i (psi i y) u (vector_field_at psi Vc X (psi i y))).
    set (db := fun k => chart_partial Uc phi psi Vc (chart_bump_sf i c r sB) i y vy k).
    pose proof (vector_field_chart Uc phi psi Vc X i (psi i y) u (chart_coord Uc phi psi Vc i c r sB j))
      as eY.
    pose proof (vector_field_chart Uc phi psi Vc X i (psi i y) u (chart_bump_sf i c r sB)) as eb.
    rewrite (sum_fin_ext n _ (fun k => a k * (db k * (y j - c j) + ball_bump c r y * fbasis n j k)))
      in eY.
    2:{ intro k. rewrite chart_derivation_read, chart_coord_partial_at. reflexivity. }
    rewrite (sum_fin_ext n _ (fun k => a k * db k)) in eb.
    2:{ intro k. rewrite chart_derivation_read. reflexivity. }
    assert (es : sum_fin n (fun k => a k * (db k * (y j - c j) + ball_bump c r y * fbasis n j k))
                 = (y j - c j) * sum_fin n (fun k => a k * db k) + ball_bump c r y * a j).
    { rewrite <- (dot_fbasis_r a j), !sum_fin_mult_l. unfold dot.
      rewrite <- sum_fin_plus. apply sum_fin_ext; intro k. cring_paths. }
    rewrite es, <- eb in eY.
    pose proof (ball_bump_pos c r y hy) as pb.
    unfold chart_field. rewrite eY. cfield_paths. exact (Rlt_neq _ pb).
  Qed.

  (** [(X f)(ψᵢ y) = Σⱼ Fⱼ(y) ∂ⱼ(f ∘ ψᵢ)(y)] on the open ball. *)
  Theorem chart_field_expand (X : vector_field psi Vc) (i : I) (c : V) (r : R)
      (sB : subset (vec_closed_ball c r) (Vc i)) (y : V) (hy : vec_open_ball c r y) (vy : Vc i y)
    (f : smooth_function psi Vc)
    : (X.1 f).1 (psi i y)
      = sum_fin n (fun j => chart_field X i c r sB y j * chart_partial Uc phi psi Vc f i y vy j).
  Proof.
    rewrite (vector_field_chart Uc phi psi Vc X i (psi i y)
               (chart_maps_from (IsChart := atlas_chart i) y vy) f).
    apply sum_fin_ext; intro j.
    rewrite chart_derivation_read, (chart_field_coeff X i c r sB y hy vy j). reflexivity.
  Qed.

End ChartField.
