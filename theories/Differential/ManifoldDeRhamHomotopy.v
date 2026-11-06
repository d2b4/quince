(** Homotopy invariance of de Rham cohomology on a manifold. The insertions
    [p ↦ (p, 1)] and [p ↦ (p, 0)] pull a closed form on [M × R] back to cohomologous
    forms, [mcyl_op] giving the primitive ([mcylinder_exact]). So maps [F₀, F₁ : M → N]
    joined by a smooth [H : M × R → N] induce one map on cohomology
    ([mderham_homotopy]), Michor's [f* = g* : H(N) → H(M)].

    Original, following Michor, *Topics in Differential Geometry* (AMS Graduate
    Studies in Mathematics 93, 2008), author's PDF, 11.4 (pp. 132-133), there with
    [h] on [R × M]; the shape of [Differential/DeRhamHomotopy].

    Contents:
    1. The insertions in a chart
    2. The difference is exact
    3. Homotopies
    4. Examples

    Layer: Differential.
    Dependencies: ManifoldCylinderOp, CylinderField, CylinderAtlas, CylinderExact,
    CylinderOp, ManifoldDeRhamPullback, ManifoldDeRham, ManifoldClosedForms,
    ManifoldExtDeriv, ManifoldFormPullback, ManifoldForm, FormChart, ChartJacobian, SmoothMap,
    Tangent,    ClosedForms, ExtDeriv, Pullback, Forms, Chart, Atlas; Analysis CylinderIntegral, OpenVec;
    Topology Space, FilterLimit; Algebra FreeModule; Reals Axioms, Ring; Hierarchy FinSets,
    Operations, Notations; HoTT Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat,
    Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core
  Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets Operations Notations.
From Quince.Reals Require Import Axioms Ring.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Analysis Require Import OpenVec CylinderIntegral.
From Quince.Differential Require Import Forms ExtDeriv Pullback ClosedForms Chart Atlas SmoothMap
  Tangent ChartJacobian ManifoldForm ManifoldFormPullback FormChart ManifoldExtDeriv ManifoldClosedForms
  ManifoldDeRham ManifoldDeRhamPullback CylinderOp CylinderExact CylinderAtlas CylinderField
  ManifoldCylinderOp.

Local Open Scope hierarchy_scope.

Section Exact.

  Context `{ExcludedMiddle} `{PropResizing} `{Univalence} {M : Type} `{IsTopology M}
    `{!IsHausdorff M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}.

  #[local] Hint Extern 0 (Open (M * R)) => exact open_mcyl : typeclass_instances.
  #[local] Hint Extern 0 (IsTopology (M * R)) => exact istopology_mcyl : typeclass_instances.
  #[local] Hint Extern 0 (IsHausdorff (M * R)) => exact ishausdorff_mcyl : typeclass_instances.
  #[local] Hint Extern 0 (IsSmoothAtlas (mcyl_Uc Uc) (mcyl_phi phi) (mcyl_psi psi) (mcyl_Vc Vc))
    => exact (issmoothatlas_mcyl Uc phi psi Vc) : typeclass_instances.

  Local Notation UcX := (mcyl_Uc Uc).
  Local Notation phiX := (mcyl_phi phi).
  Local Notation psiX := (mcyl_psi psi).
  Local Notation VcX := (mcyl_Vc Vc).
  Local Notation ins e := (mcyl_ins (M := M) e).
  Local Notation hins e := (issmoothmap_mcyl_ins Uc phi psi Vc e).
  Local Notation oV i := (atlas_open_cod Uc phi psi Vc i).
  Local Notation cformX := (chart_form UcX phiX psiX VcX).
  Local Notation pb e w := (mform_pullback Uc phi psi Vc UcX phiX psiX VcX (ins e) (hins e) w).

  (** * 1. The insertions in a chart *)

  (** The reading of [insₑ* θ] is the pullback of the reading of [θ] along
      [y ↦ (y, e)]. *)
  Theorem chart_form_ins {k : nat} (w : manifold_form psiX VcX k) (e : R) (i : I)
    (y : fvec (R := R) n) (hy : Vc i y) (v : Fin k -> fvec (R := R) n)
    : chart_form Uc phi psi Vc (pb e w) i y v
      = pullback (fun x => cyl_point x e) (fun _ => cyl_jacobian) (cformX w i) y v.
  Proof.
    assert (hu : Uc i (psi i y)) by exact (chart_maps_from (IsChart := atlas_chart i) y hy).
    assert (hd : read_dom psi Vc UcX (ins e) i i y) by exact (hy, hu).
    refine (chart_form_pullback Uc phi psi Vc UcX phiX psiX VcX (ins e) (hins e) w i i y hd v @ _).
    unfold pullback.
    rewrite (mcyl_read_map Uc phi psi Vc e i y hy), (mcyl_read_jacobian Uc phi psi Vc e i y hd).
    reflexivity.
  Qed.

  (** * 2. The difference is exact *)

  (** Michor's [ins₁* φ - ins₀* φ = d I₀¹ i_T φ] for closed [φ]. *)
  Theorem mcylinder_exact {k : nat} (w : manifold_form psiX VcX k)
    (hw : IsSmoothMForm UcX phiX psiX VcX w) (cw : IsMClosed UcX phiX psiX VcX w)
    : IsMExact Uc phi psi Vc (mform_sub psi Vc (pb 1 w) (pb 0 w)).
  Proof.
    assert (hE : forall i, IsSmoothFormOn (cyl_over (Vc i)) (cformX w i)).
    { intro i. exact (isformon_chart_form UcX phiX psiX VcX w (fst hw) i, snd hw i). }
    assert (hC : forall i, IsClosedOn (cyl_over (Vc i)) (cformX w i)).
    { intro i. exact (isclosedon_chart_form UcX phiX psiX VcX w hw cw i). }
    destruct k as [| k].
    - intros p v. pose proof (atlas_cover p) as c. strip_truncations. destruct c as [i u].
      rewrite (mform_chart_read Uc phi psi Vc _ i p u v).
      pose proof (chart_maps_to (IsChart := atlas_chart i) p u) as hy.
      rewrite (chart_form_sub Uc phi psi Vc _ _ i _ hy _),
        (chart_form_ins w 1 i _ hy), (chart_form_ins w 0 i _ hy).
      exact (ap10 (cylinder_exact (Vc i) (oV i) _ (hE i) (hC i) (phi i p) hy) _).
    - refine (tr (mcyl_op Uc phi psi Vc w hw; (issmoothmform_mcyl_op Uc phi psi Vc w hw; _))).
      set (kp := mcyl_op Uc phi psi Vc w hw).
      set (sk := issmoothmform_mcyl_op Uc phi psi Vc w hw).
      intros p X.
      refine (mform_path_chart Uc phi psi Vc _ _ _ p X). intros i y hy v.
      rewrite (chart_form_mform_d Uc phi psi Vc kp (fst sk) (snd sk) i y hy v),
        (chart_form_sub Uc phi psi Vc _ _ i y hy v), (chart_form_ins w 1 i y hy),
        (chart_form_ins w 0 i y hy).
      exact (ap10 (cylinder_op_deriv (Vc i) (oV i) _ (hE i) (hC i) _
                     (iscylinderop_chart Uc phi psi Vc w hw i) _
                     (isformderivon_chart Uc phi psi Vc kp (snd sk) i) y hy) v).
  Qed.

End Exact.

Section Homotopy.

  Context `{ExcludedMiddle} `{PropResizing} `{Univalence} {M N : Type} `{IsTopology M}
    `{!IsHausdorff M} `{IsTopology N} `{!IsHausdorff N} {n m : nat} {I J : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
    (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
    (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}.

  #[local] Hint Extern 0 (Open (M * R)) => exact open_mcyl : typeclass_instances.
  #[local] Hint Extern 0 (IsTopology (M * R)) => exact istopology_mcyl : typeclass_instances.
  #[local] Hint Extern 0 (IsHausdorff (M * R)) => exact ishausdorff_mcyl : typeclass_instances.
  #[local] Hint Extern 0 (IsSmoothAtlas (mcyl_Uc Uc) (mcyl_phi phi) (mcyl_psi psi) (mcyl_Vc Vc))
    => exact (issmoothatlas_mcyl Uc phi psi Vc) : typeclass_instances.

  Local Notation UcX := (mcyl_Uc Uc).
  Local Notation phiX := (mcyl_phi phi).
  Local Notation psiX := (mcyl_psi psi).
  Local Notation VcX := (mcyl_Vc Vc).
  Local Notation ins e := (mcyl_ins (M := M) e).
  Local Notation hins e := (issmoothmap_mcyl_ins Uc phi psi Vc e).

  Context (Hm : M * R -> N) (hH : IsSmoothMap psiX VcX Uc' phi' Hm).

  (** * 3. Homotopies *)

  Local Notation pH w := (mform_pullback UcX phiX psiX VcX Uc' phi' psi' Vc' Hm hH w).

  (** [F₁* w - F₀* w] is exact for closed [w], whichever proofs say [Fₑ] is smooth. *)
  Theorem ismexact_homotopy {k : nat} (h1 : IsSmoothMap psi Vc Uc' phi' (fun p => Hm (p, 1)))
    (h0 : IsSmoothMap psi Vc Uc' phi' (fun p => Hm (p, 0)))
    (w : manifold_form psi' Vc' k) (hw : IsSmoothMForm Uc' phi' psi' Vc' w)
    (cw : IsMClosed Uc' phi' psi' Vc' w)
    : IsMExact Uc phi psi Vc
        (mform_sub psi Vc (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' (fun p => Hm (p, 1)) h1 w)
           (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' (fun p => Hm (p, 0)) h0 w)).
  Proof.
    refine (ismexact_ext Uc phi psi Vc _ _ (fun p v => _)
              (mcylinder_exact Uc phi psi Vc (pH w)
                 (issmoothmform_pullback UcX phiX psiX VcX Uc' phi' psi' Vc' Hm hH w hw)
                 (ismclosed_pullback UcX phiX psiX VcX Uc' phi' psi' Vc' Hm hH w hw cw))).
    unfold mform_sub.
    rewrite (mform_pullback_compose Uc phi psi Vc UcX phiX psiX VcX Uc' phi' psi' Vc'
               (ins 1) Hm (hins 1) hH h1 w p v),
      (mform_pullback_compose Uc phi psi Vc UcX phiX psiX VcX Uc' phi' psi' Vc'
         (ins 0) Hm (hins 0) hH h0 w p v).
    reflexivity.
  Qed.

  (** Michor's [f* = g* : H(N) → H(M)]. *)
  Theorem mderham_homotopy (F0 F1 : M -> N) (h0 : IsSmoothMap psi Vc Uc' phi' F0)
    (h1 : IsSmoothMap psi Vc Uc' phi' F1) (e0 : forall p, Hm (p, 0) = F0 p)
    (e1 : forall p, Hm (p, 1) = F1 p) (k : nat) (c : mderham Uc' phi' psi' Vc' k)
    : mderham_pullback Uc phi psi Vc Uc' phi' psi' Vc' F1 h1 k c
      = mderham_pullback Uc phi psi Vc Uc' phi' psi' Vc' F0 h0 k c.
  Proof.
    destruct (path_forall (fun p => Hm (p, 0)) F0 e0).
    destruct (path_forall (fun p => Hm (p, 1)) F1 e1).
    revert c. refine (Quotient_ind_hprop _ _ _). intro a.
    refine (qglue _).
    exact (ismexact_homotopy h1 h0 a.1 (fst a.2) (snd a.2)).
  Qed.

End Homotopy.

(** * 4. Examples *)

Section Ends.

  Context `{ExcludedMiddle} `{PropResizing} `{Univalence} {M : Type} `{IsTopology M}
    `{!IsHausdorff M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}.

  #[local] Hint Extern 0 (Open (M * R)) => exact open_mcyl : typeclass_instances.
  #[local] Hint Extern 0 (IsTopology (M * R)) => exact istopology_mcyl : typeclass_instances.
  #[local] Hint Extern 0 (IsHausdorff (M * R)) => exact ishausdorff_mcyl : typeclass_instances.
  #[local] Hint Extern 0 (IsSmoothAtlas (mcyl_Uc Uc) (mcyl_phi phi) (mcyl_psi psi) (mcyl_Vc Vc))
    => exact (issmoothatlas_mcyl Uc phi psi Vc) : typeclass_instances.

  (** The two ends of the cylinder induce one map, the case [H = id]. *)
  Theorem mderham_ins_path (k : nat)
    (c : mderham (mcyl_Uc Uc) (mcyl_phi phi) (mcyl_psi psi) (mcyl_Vc Vc) k)
    : mderham_pullback Uc phi psi Vc (mcyl_Uc Uc) (mcyl_phi phi) (mcyl_psi psi) (mcyl_Vc Vc)
        (mcyl_ins 1) (issmoothmap_mcyl_ins Uc phi psi Vc 1) k c
      = mderham_pullback Uc phi psi Vc (mcyl_Uc Uc) (mcyl_phi phi) (mcyl_psi psi) (mcyl_Vc Vc)
          (mcyl_ins 0) (issmoothmap_mcyl_ins Uc phi psi Vc 0) k c.
  Proof.
    exact (mderham_homotopy Uc phi psi Vc (mcyl_Uc Uc) (mcyl_phi phi) (mcyl_psi psi) (mcyl_Vc Vc)
             idmap (issmoothmap_idmap (mcyl_Uc Uc) (mcyl_phi phi) (mcyl_psi psi) (mcyl_Vc Vc))
             (mcyl_ins 0) (mcyl_ins 1) (issmoothmap_mcyl_ins Uc phi psi Vc 0)
             (issmoothmap_mcyl_ins Uc phi psi Vc 1) (fun _ => idpath) (fun _ => idpath) k c).
  Qed.

End Ends.
