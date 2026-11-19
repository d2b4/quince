(** A chart at [p] makes the tangent space [Rⁿ]. For a chart [i] at [p],
    [v ↦ Σⱼ vⱼ ∂/∂uʲ|ₚ] ([chart_vector]) is a linear equivalence from [Rⁿ]
    to the derivations at [p] ([chart_vector_isequiv],
    [tangent_space_chart]), and it sends the standard basis to the chart
    derivations ([chart_vector_fbasis]), so these are a basis of the
    tangent space. The inverse is read off a cut-off coordinate: with
    [Yⱼ] and [β] as in Differential/TangentChart, [∂/∂uᵏ|ₚ Yⱼ = β(p) δⱼₖ]
    ([chart_coord_partial]), since near [φᵢ(p)] the map [Yⱼ ∘ ψᵢ] is
    [(β ∘ ψᵢ)(y) (yⱼ - cⱼ)] and [yⱼ - cⱼ] vanishes at the centre. So
    [X ↦ (X(Yⱼ) / β(p))ⱼ] is a left inverse, and
    Differential/TangentChart's [derivation_chart_expand] makes it a
    right inverse. No choice of a radius survives in the statement, since
    being an equivalence is a mere proposition. Example: [∂/∂uᵏ|ₚ] reads
    as the [k]-th standard basis vector ([tangent_space_chart_derivation]).
    Reading a tangent vector back gives Michor's [X = Σⱼ X(uʲ) ∂/∂uʲ|ₚ]
    ([tangent_chart_expand]).

    Original, following Michor, *Topics in Differential Geometry*
    (2008), author's PDF, 1.7 (p. 6) and 1.8 (pp. 6–7), which reach this
    through the isomorphism [T_x u]; here the chart derivations are the
    primitive notion.

    Contents:
    1. The combination of chart derivations
    2. The cut-off coordinates under the chart derivations
    3. The equivalence

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Sequences Derivatives PartialIncrement.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Differential Require Import CkOn CkOnCompose Chart Atlas SmoothBump ClosedBall ChartBump
  ChartExtend Tangent ChartDerivation TangentChart.

Local Open Scope hierarchy_scope.

Section TangentBasis.

  (** * 1. The combination of chart derivations *)

  (** [Σⱼ vⱼ ∂/∂uʲ|ₚ]. *)
  Definition chart_vector `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (v : fvec (R := R) n)
    : tangent_space psi Vc p
    := tangent_combination psi Vc p n v (chart_derivation Uc phi psi Vc i p u).

  Example chart_vector_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (v : fvec (R := R) n)
    (f : smooth_function psi Vc)
    : (chart_vector Uc phi psi Vc i p u v).1 f
      = sum_fin n (fun j => v j * chart_partial Uc phi psi Vc f i (phi i p)
                                    (chart_maps_to (IsChart := atlas_chart i) p u) j)
    := idpath.

  Lemma chart_vector_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (v w : fvec (R := R) n)
    : chart_vector Uc phi psi Vc i p u (v + w)
      = tangent_plus psi Vc p (chart_vector Uc phi psi Vc i p u v) (chart_vector Uc phi psi Vc i p u w).
  Proof.
    apply path_tangent_space; intro f. change (sum_fin n (fun j => (v j + w j)
      * (chart_derivation Uc phi psi Vc i p u j).1 f)
      = sum_fin n (fun j => v j * (chart_derivation Uc phi psi Vc i p u j).1 f)
        + sum_fin n (fun j => w j * (chart_derivation Uc phi psi Vc i p u j).1 f)).
    rewrite <- sum_fin_plus. apply sum_fin_ext; intro j. cring_paths.
  Qed.

  Lemma chart_vector_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (a : R) (v : fvec (R := R) n)
    : chart_vector Uc phi psi Vc i p u (fun j => a * v j)
      = tangent_scale psi Vc p a (chart_vector Uc phi psi Vc i p u v).
  Proof.
    apply path_tangent_space; intro f. change (sum_fin n (fun j => a * v j
      * (chart_derivation Uc phi psi Vc i p u j).1 f)
      = a * sum_fin n (fun j => v j * (chart_derivation Uc phi psi Vc i p u j).1 f)).
    rewrite sum_fin_mult_l. apply sum_fin_ext; intro j. cring_paths.
  Qed.

  (** The standard basis goes to the chart derivations. *)
  Lemma chart_vector_fbasis `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (k : Fin n)
    : chart_vector Uc phi psi Vc i p u (fbasis n k) = chart_derivation Uc phi psi Vc i p u k.
  Proof.
    apply path_tangent_space; intro f.
    refine (_ @ dot_fbasis_r (fun j => (chart_derivation Uc phi psi Vc i p u j).1 f) k).
    change (sum_fin n (fun j => fbasis n k j * (chart_derivation Uc phi psi Vc i p u j).1 f)
            = sum_fin n (fun j => (chart_derivation Uc phi psi Vc i p u j).1 f * fbasis n k j)).
    apply sum_fin_ext; intro j. cring_paths.
  Qed.

  (** * 2. The cut-off coordinates under the chart derivations *)

  (** [∂/∂uᵏ|ₚ Yⱼ = β(p) δⱼₖ]. *)
  Lemma chart_coord_partial `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (rho : R) (prho : 0 < rho)
    (sB : subset (vec_closed_ball (phi i p) rho) (Vc i)) (j k : Fin n)
    : (chart_derivation Uc phi psi Vc i p u k).1 (chart_coord Uc phi psi Vc i (phi i p) rho sB j)
      = ball_bump (phi i p) rho (phi i p) * fbasis n j k.
  Proof.
    pose proof (chart_left (IsChart := atlas_chart i) p u) as lp.
    set (vp := chart_maps_to (IsChart := atlas_chart i) p u).
    set (c := phi i p) in *.
    set (bb := (chart_bump Uc phi i c rho; chart_bump_smooth Uc phi psi Vc i c rho sB)
               : smooth_function psi Vc).
    assert (hcoord : rpartial (fun y => y j - c j) c k (fbasis n j k)).
    { refine (transport (rpartial _ c k) _
                (derivable_pt_lim_plus _ _ _ _ _ (rpartial_coord j c k)
                   (derivable_pt_lim_const (- c j) _))).
      cring_paths. }
    apply chart_partial_eq.
    pose proof (rpartial_mult _ _ c k _ _ (chart_partial_spec Uc phi psi Vc bb i c vp k) hcoord) as h.
    cbn beta in h. rewrite lp in h.
    refine (rpartial_local _ _ c k _ (rho * rho) (Rmult_lt_0_compat _ _ prho prho) _
              (transport (rpartial _ c k) _ h)).
    - intros q hq.
      assert (bq : vec_closed_ball c rho (c + q)).
      { assert (e : (c + q) - c = q)
          by (apply path_forall; intro l; change (c l + q l - c l = q l); cring_paths).
        change (dot ((c + q) - c) ((c + q) - c) ≤ rho * rho). rewrite e.
        exact (Rlt_le_incl _ _ hq). }
      pose proof (sB _ bq) as vq.
      pose proof (chart_maps_from (IsChart := atlas_chart i) _ vq) as uq.
      change ((chart_bump Uc phi i c rho (psi i (c + q))) * ((c + q) j - c j)
              = chart_extend Uc phi i c rho (fun y => y j - c j) (psi i (c + q))).
      rewrite (chart_bump_on Uc phi i c rho _ uq), (chart_extend_on Uc phi i c rho _ _ uq).
      rewrite (chart_right (IsChart := atlas_chart i) _ vq). reflexivity.
    - change (chart_partial Uc phi psi Vc bb i c vp k * (c j - c j)
              + chart_bump Uc phi i c rho p * fbasis n j k = ball_bump c rho c * fbasis n j k).
      rewrite (chart_bump_on Uc phi i c rho p u). change (phi i p) with c. cring_paths.
  Qed.

  (** * 3. The equivalence *)

  (** The radius comes from the openness of [Vcᵢ], under a truncation that
      being an equivalence absorbs. *)
  Theorem chart_vector_isequiv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) : IsEquiv (chart_vector Uc phi psi Vc i p u).
  Proof.
    pose proof (open_ball_inside (Vc i) (atlas_open_cod Uc phi psi Vc i) (phi i p)
                  (chart_maps_to (IsChart := atlas_chart i) p u)) as hr.
    strip_truncations. destruct hr as [r [pr sV]].
    assert (prho : 0 < r / 2) by exact (Rhalf_pos _ pr).
    assert (hrho : r / 2 * (r / 2) < r * r).
    { assert (hlt : r / 2 < r) by linarith.
      exact (Rlt_trans _ _ _ (Rmult_lt_compat_r _ _ _ prho hlt)
               (Rmult_lt_compat_l _ _ _ pr hlt)). }
    set (rho := r / 2) in *.
    set (sB := fun y k => sV y (closed_ball_sub_open_ball _ rho r hrho y k)).
    set (B := ball_bump (phi i p) rho (phi i p)).
    assert (pB : 0 < B).
    { apply ball_bump_pos.
      assert (e : phi i p - phi i p = 0)
        by (apply path_forall; intro k; change (phi i p k - phi i p k = 0); cring_paths).
      rewrite e, dot_zero_l. exact (Rmult_lt_0_compat _ _ prho prho). }
    refine (isequiv_adjointify (chart_vector Uc phi psi Vc i p u)
              (fun X j => X.1 (chart_coord Uc phi psi Vc i (phi i p) rho sB j) / B) _ _).
    - intro X. apply path_tangent_space; intro f.
      pose proof (derivation_chart_expand Uc phi psi Vc i p u r rho pr prho hrho sV X f) as e.
      change (sum_fin n (fun j => X.1 (chart_coord Uc phi psi Vc i (phi i p) rho sB j) / B
                * chart_partial Uc phi psi Vc f i (phi i p)
                    (chart_maps_to (IsChart := atlas_chart i) p u) j) = X.1 f).
      transitivity (/ B * sum_fin n (fun j => chart_partial Uc phi psi Vc f i (phi i p)
                    (chart_maps_to (IsChart := atlas_chart i) p u) j
                    * X.1 (chart_coord Uc phi psi Vc i (phi i p) rho sB j))).
      + rewrite sum_fin_mult_l. apply sum_fin_ext; intro j. cfield_paths. repeat split; positivity.
      + refine (ap (fun s => / B * s) e^ @ _). change (/ B * (B * X.1 f) = X.1 f).
        cfield_paths. repeat split; positivity.
    - intro v. apply path_forall; intro j.
      change (sum_fin n (fun k => v k * (chart_derivation Uc phi psi Vc i p u k).1
                                     (chart_coord Uc phi psi Vc i (phi i p) rho sB j)) / B = v j).
      rewrite (sum_fin_ext n _ (fun k => B * (v k * fbasis n j k))).
      + rewrite <- sum_fin_mult_l. change (B * dot v (fbasis n j) / B = v j).
        rewrite dot_fbasis_r. cfield_paths. repeat split; positivity.
      + intro k. rewrite (chart_coord_partial Uc phi psi Vc i p u rho prho sB j k). change (ball_bump _ _ _) with B.
        cring_paths.
  Qed.

  (** A chart at [p] gives the tangent space as [Rⁿ]. *)
  Definition tangent_space_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p)
    : tangent_space psi Vc p <~> fvec (R := R) n
    := equiv_inverse (Build_Equiv _ _ (chart_vector Uc phi psi Vc i p u) (chart_vector_isequiv Uc phi psi Vc i p u)).

  Example tangent_space_chart_inverse `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (v : fvec (R := R) n)
    : (tangent_space_chart Uc phi psi Vc i p u)^-1 v = (chart_vector Uc phi psi Vc) i p u v
    := idpath.

  (** The chart derivation [k] reads as the [k]-th standard basis vector. *)
  Lemma tangent_space_chart_derivation `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (k : Fin n)
    : tangent_space_chart Uc phi psi Vc i p u (chart_derivation Uc phi psi Vc i p u k) = fbasis n k.
  Proof.
    rewrite <- (chart_vector_fbasis Uc phi psi Vc i p u k).
    exact (eissect (chart_vector Uc phi psi Vc i p u) (fbasis n k)).
  Qed.

  (** Michor's [X = Σⱼ X(uʲ) ∂/∂uʲ|ₚ], the coefficients being [X]'s coordinates. *)
  Lemma tangent_chart_expand `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (X : tangent_space psi Vc p)
    (f : smooth_function psi Vc)
    : X.1 f = sum_fin n (fun j => (tangent_space_chart Uc phi psi Vc) i p u X j
                                  * (chart_derivation Uc phi psi Vc i p u j).1 f).
  Proof. exact (ap (fun Y => Y.1 f) (eisretr (chart_vector Uc phi psi Vc i p u) X))^. Qed.

  (** The chart is linear, since its inverse is. *)
  Lemma tangent_space_chart_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (X Y : tangent_space psi Vc p)
    : tangent_space_chart Uc phi psi Vc i p u (tangent_plus psi Vc p X Y)
      = (tangent_space_chart Uc phi psi Vc) i p u X + (tangent_space_chart Uc phi psi Vc) i p u Y.
  Proof.
    apply (equiv_inj (chart_vector Uc phi psi Vc i p u)
             (H := chart_vector_isequiv Uc phi psi Vc i p u)).
    refine (eisretr (chart_vector Uc phi psi Vc i p u) _ @ _ @ (chart_vector_plus Uc phi psi Vc i p u _ _)^).
    exact (ap011 (tangent_plus psi Vc p) (eisretr (chart_vector Uc phi psi Vc i p u) X)
             (eisretr (chart_vector Uc phi psi Vc i p u) Y))^.
  Qed.

  Lemma tangent_space_chart_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (a : R)
    (X : tangent_space psi Vc p)
    : tangent_space_chart Uc phi psi Vc i p u (tangent_scale psi Vc p a X)
      = (fun j => a * (tangent_space_chart Uc phi psi Vc) i p u X j).
  Proof.
    apply (equiv_inj (chart_vector Uc phi psi Vc i p u)
             (H := chart_vector_isequiv Uc phi psi Vc i p u)).
    refine (eisretr (chart_vector Uc phi psi Vc i p u) _ @ _ @ (chart_vector_scale Uc phi psi Vc i p u _ _)^).
    exact (ap (tangent_scale psi Vc p a) (eisretr (chart_vector Uc phi psi Vc i p u) X))^.
  Qed.

End TangentBasis.
