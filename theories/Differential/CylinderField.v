(** The line direction on the cylinder [M × R]. At [(p, t)] the vector [∂ₜ]
    ([mcyl_field]) is Michor's unit vector field [T] of 11.4: it differentiates a
    smooth function along the line through [(p, t)] ([mcyl_line_deriv]), so every
    chart gives the same vector, the last vector of the chart's basis
    ([mcyl_field_chart]). The tangent map of the insertion [p ↦ (p, e)] is, in
    charts, [cyl_jacobian] on the components ([mcyl_ins_chart_vector]), since the
    reading of the insertion is [y ↦ (y, e)] ([mcyl_read_map], [mcyl_read_jacobian]).

    Original, following Michor, *Topics in Differential Geometry* (AMS Graduate
    Studies in Mathematics 93, 2008), author's PDF, proof of 11.4 (p. 133). Michor's
    [T] is a vector field on [R × M]; here [∂ₜ] is a tangent vector at each point of
    [M × R], and that these form a smooth vector field is not shown.

    Contents:
    1. Along the line
    2. The vector
    3. The insertion in charts

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule MatrixRing.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Analysis Require Import Derivatives CylinderIntegral.
From Quince.Differential Require Import Chart Atlas FormSums Tangent ChartDerivation
  TangentMap TangentBasis ChartJacobian CylinderOp CylinderAtlas.

Local Open Scope hierarchy_scope.

Section Field.

  Context `{PropResizing} {M : Type} `{IsTopology M} `{!IsHausdorff M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp).

  #[local] Hint Extern 0 (Open (M * R)) => exact open_mcyl : typeclass_instances.
  #[local] Hint Extern 0 (IsSmoothAtlas (mcyl_Uc Uc) (mcyl_phi phi) (mcyl_psi psi) (mcyl_Vc Vc))
    => exact (issmoothatlas_mcyl Uc phi psi Vc) : typeclass_instances.

  Local Notation UcX := (mcyl_Uc Uc).
  Local Notation phiX := (mcyl_phi phi).
  Local Notation psiX := (mcyl_psi psi).
  Local Notation VcX := (mcyl_Vc Vc).
  Local Notation atlasX := (issmoothatlas_mcyl Uc phi psi Vc).
  Local Notation last := (inr tt : Fin n.+1).

  (** * 1. Along the line *)

  (** The chart reads the line through [(p, t)] as the last coordinate. *)
  Local Lemma mcyl_psi_line `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (i : I) (p : M) (u : Uc i p) (t s : R)
    : psiX i (phiX i (p, t) + scalar s (fbasis n.+1 last)) = (p, t + s).
  Proof.
    refine (path_prod' _ _).
    - refine (_ @ chart_left (IsChart := atlas_chart i) p u). apply ap.
      apply path_forall; intro q.
      rewrite fbasis_cyl_last. change (phi i p q + s * 0 = phi i p q). cring_paths.
    - rewrite fbasis_cyl_last. change (t + s * 1 = t + s). cring_paths.
  Qed.

  (** The last partial in any chart is the derivative along the line. *)
  Lemma mcyl_line_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (f : smooth_function psiX VcX) (i : I) (p : M) (t : R) (u : Uc i p)
    (v : VcX i (phiX i (p, t)))
    : derivable_pt_lim (fun s => f.1 (p, t + s)) 0
        (chart_partial UcX phiX psiX VcX f i (phiX i (p, t)) v last).
  Proof.
    refine (transport (fun g => derivable_pt_lim g 0 _) (path_forall _ _ _)
              (chart_partial_spec UcX phiX psiX VcX f i (phiX i (p, t)) v last)).
    intro s. exact (ap f.1 (mcyl_psi_line i p u t s)).
  Qed.

  (** * 2. The vector *)

  Local Lemma mcyl_field_indep `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (p : M) (t : R) (i j : I) (u : UcX i (p, t)) (u' : UcX j (p, t))
    : chart_vector UcX phiX psiX VcX i (p, t) u (fbasis n.+1 last)
      = chart_vector UcX phiX psiX VcX j (p, t) u' (fbasis n.+1 last).
  Proof.
    rewrite !chart_vector_fbasis.
    apply path_tangent_space; intro f.
    exact (uniqueness_limite _ _ _ _ (mcyl_line_deriv f i p t u _) (mcyl_line_deriv f j p t u' _)).
  Qed.

  Definition MCylField `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (p : M) (t : R) : Type
    := {X : tangent_space psiX VcX (p, t)
        & forall (i : I) (u : UcX i (p, t)),
          X = chart_vector UcX phiX psiX VcX i (p, t) u (fbasis n.+1 last)}.

  Global Instance ishprop_mcylfield `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (p : M) (t : R) : IsHProp (MCylField p t).
  Proof.
    apply hprop_allpath. intros [X hX] [Y hY]. apply path_sigma_hprop. cbn.
    pose proof (atlas_cover p) as c. strip_truncations. destruct c as [i u].
    exact (hX i u @ (hY i u)^).
  Qed.

  Definition mcyl_field_value `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (p : M) (t : R) : MCylField p t
    := Trunc_rec (fun c : {i : I & Uc i p} =>
         (chart_vector UcX phiX psiX VcX c.1 (p, t) c.2 (fbasis n.+1 last);
          fun i u => mcyl_field_indep p t c.1 i c.2 u)) (atlas_cover p).

  (** Michor's [T = ∂/∂t]. *)
  Definition mcyl_field `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (p : M) (t : R) : tangent_space psiX VcX (p, t)
    := (mcyl_field_value p t).1.

  Lemma mcyl_field_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (p : M) (t : R) (i : I) (u : UcX i (p, t))
    : mcyl_field p t = chart_vector UcX phiX psiX VcX i (p, t) u (fbasis n.+1 last).
  Proof. exact ((mcyl_field_value p t).2 i u). Qed.

  (** [∂ₜ] applied to a function is its derivative along the line. *)
  Theorem mcyl_field_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (p : M) (t : R) (f : smooth_function psiX VcX)
    : derivable_pt_lim (fun s => f.1 (p, t + s)) 0 ((mcyl_field p t).1 f).
  Proof.
    pose proof (atlas_cover p) as c. strip_truncations. destruct c as [i u].
    rewrite (mcyl_field_chart p t i u), (chart_vector_fbasis UcX phiX psiX VcX i (p, t) u last).
    exact (mcyl_line_deriv f i p t u _).
  Qed.

  (** * 3. The insertion in charts *)

  Local Notation ins e := (mcyl_ins (M := M) e).
  Local Notation hins e := (issmoothmap_mcyl_ins Uc phi psi Vc e).

  Lemma mcyl_read_map `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (e : R) (i : I) (y : fvec (R := R) n) (hy : Vc i y)
    : read_map psi phiX (ins e) i i y = cyl_point y e.
  Proof.
    change (cyl_point (phi i (psi i y)) e = cyl_point y e).
    rewrite (chart_right (IsChart := atlas_chart i) y hy). reflexivity.
  Qed.

  Theorem mcyl_read_jacobian `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (e : R) (i : I) (y : fvec (R := R) n)
    (hy : read_dom psi Vc UcX (ins e) i i y)
    : read_jacobian Uc phi psi Vc UcX phiX psiX VcX (ins e) (hins e) i i y = cyl_jacobian.
  Proof.
    apply path_forall; intro l. apply path_forall; intro k.
    refine (uniqueness_limite _ _ _ _
              (read_jacobian_spec Uc phi psi Vc UcX phiX psiX VcX (ins e) (hins e) i i y hy l k) _).
    refine (rpartial_eq_on _ (read_dom_open Uc phi psi Vc UcX phiX psiX VcX (ins e) (hins e) i i)
              (fun z => cyl_point z e l) (fun z => read_map psi phiX (ins e) i i z l) y hy k _ _
              (rpartial_cyl_point e y l k)).
    intros z hz. exact (ap10 (mcyl_read_map e i z (fst hz)) l)^.
  Qed.

  (** [T insₑ] on the components is [cyl_jacobian]. *)
  Theorem mcyl_ins_chart_vector `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (e : R) (i : I) (p : M) (u : Uc i p) (c : fvec (R := R) n)
    : tangent_map Uc phi psi Vc UcX phiX psiX VcX (ins e) (hins e) p
        (chart_vector Uc phi psi Vc i p u c)
      = chart_vector UcX phiX psiX VcX i (p, e) u (matrix_apply cyl_jacobian c).
  Proof.
    refine (tangent_map_chart_vector Uc phi psi Vc UcX phiX psiX VcX (ins e) (hins e) i i p u u c @ _).
    rewrite (mcyl_read_jacobian e i (phi i p)
               (read_dom_point Uc phi psi Vc UcX (ins e) i i p u u)).
    reflexivity.
  Qed.

End Field.
