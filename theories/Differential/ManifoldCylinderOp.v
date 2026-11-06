(** The cylinder operator on a manifold. For a smooth [k + 1]-form [θ] on [M × R],
    [κ θ] ([mcyl_op]) is the [k]-form on [M] with
    [(κ θ)ₚ (X₁, …, X_k) = ∫₀¹ θ_{(p, t)} (∂ₜ, T insₜ X₁, …, T insₜ X_k) dt],
    Michor's [I₀¹ ∘ i_T]. The value needs no chart: an integral has one value, and any
    chart at [p] shows the integrand integrable ([mcyl_integrand_chart]). Read in a
    chart it is [Differential/CylinderOp]'s operator on the reading of [θ]
    ([iscylinderop_chart]), so it is a smooth form ([issmoothmform_mcyl_op]). A closed
    form reads as a closed form ([isclosedon_chart_form]).

    Original, following Michor, *Topics in Differential Geometry* (AMS Graduate
    Studies in Mathematics 93, 2008), author's PDF, proof of 11.4 (p. 133).

    Contents:
    1. Forms through their readings
    2. The integrand
    3. The operator
    4. Its readings

    Layer: Differential.
    Dependencies: CylinderField, CylinderAtlas, CylinderOp, CylinderSmooth, ClosedForms,
    ManifoldClosedForms, ManifoldExtDeriv, FormChart, SmoothForm, ManifoldForm, TangentMap,
    TangentBasis, Tangent, ChartExtDeriv, VecPrepend, ExtDeriv, Forms, SmoothMap, Chart,
    Atlas, CkOn; Tensor Multilinear, Alternating; Differential VecInsert; Analysis Integral,
    CylinderIntegral, OpenVec; Topology Space, FilterLimit; Algebra Module, FreeModule;
    Reals Axioms, Derived, Ring; Hierarchy Update, List, FinSets, Operations, Notations; HoTT
    Basics, Types, Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations Update.
From Quince.Reals Require Import Axioms Derived Ring.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Analysis Require Import Integral OpenVec CylinderIntegral.
From Quince.Tensor Require Import Multilinear Alternating.
From Quince.Differential Require Import VecInsert.
From Quince.Differential Require Import CkOn Forms ExtDeriv Chart Atlas SmoothMap Tangent TangentMap
  TangentBasis ManifoldForm FormChart SmoothForm ChartExtDeriv ManifoldExtDeriv ManifoldClosedForms
  ClosedForms VecPrepend CylinderSmooth CylinderOp CylinderAtlas CylinderField.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Forms through their readings *)

Section Readings.

  Context `{ExcludedMiddle} `{PropResizing} `{Univalence} {M : Type} `{IsTopology M}
    `{!IsHausdorff M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}.

  #[local] Existing Instances plus_tangent scalar_tangent.

  (** Readings that are forms make a form. *)
  Lemma ismanifoldform_of_readings {k : nat} (w : manifold_form psi Vc k)
    (h : forall i, IsFormOn (Vc i) (chart_form Uc phi psi Vc w i)) : IsManifoldForm psi Vc w.
  Proof.
    intro p. pose proof (ishprop_form_at psi Vc p (w p)) as hp.
    pose proof (atlas_cover p) as c. strip_truncations. destruct c as [i u].
    set (cv := tangent_space_chart Uc phi psi Vc i p u).
    destruct (h i (phi i p) (chart_maps_to (IsChart := atlas_chart i) p u)) as [mw aw].
    set (r := chart_form Uc phi psi Vc w i (phi i p)) in *.
    assert (e : w p = fun X => r (fun a => cv (X a))).
    { apply path_forall; intro X. exact (mform_chart_read Uc phi psi Vc w i p u X). }
    rewrite e. clear e. split.
    - constructor.
      + intros X a x z. rewrite !update_after.
        change (cv (x + z)) with (tangent_space_chart Uc phi psi Vc i p u (x + z)).
        rewrite (tangent_space_chart_plus Uc phi psi Vc i p u x z).
        exact (multilinear_plus (f := r) _ a _ _).
      + intros X a s x. rewrite !update_after.
        change (cv (scalar s x)) with (tangent_space_chart Uc phi psi Vc i p u (scalar s x)).
        rewrite (tangent_space_chart_scale Uc phi psi Vc i p u s x).
        exact (multilinear_scalar (f := r) _ a s _).
    - intros X a b q ev.
      exact (alternating_eq r (fun c => cv (X c)) a b q (ap cv ev)).
  Qed.

  (** A closed form reads as a closed form. *)
  Theorem isclosedon_chart_form {k : nat} (w : manifold_form psi Vc k)
    (hw : IsSmoothMForm Uc phi psi Vc w) (cw : IsMClosed Uc phi psi Vc w) (i : I)
    : IsClosedOn (Vc i) (chart_form Uc phi psi Vc w i).
  Proof.
    intros D hD y hy. apply path_forall; intro v.
    refine (ap10 (ext_deriv_unique (Vc i) (atlas_open_cod Uc phi psi Vc i) _ _ (fun _ _ _ => idpath)
                    _ _ hD (isformderivon_chart Uc phi psi Vc w (snd hw) i) y hy) v @ _).
    refine ((chart_form_mform_d Uc phi psi Vc w (fst hw) (snd hw) i y hy v)^ @ _).
    rewrite (chart_form_on Uc phi psi Vc _ i y hy v).
    exact (cw (fst hw) (snd hw) _ _).
  Qed.

End Readings.

(** Being the integral is a proposition, so one value is a proposition too. *)
Lemma ishprop_is_integral `{Funext} (f : R -> R) (a b r : R) : IsHProp (is_integral f a b r).
Proof.
  pose proof (Rle_ishprop : forall x y : R, IsHProp (x ≤ y)) as hl.
  unfold is_integral. exact _.
Qed.

Section Operator.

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
  Local Notation comps i p u X
    := (fun a => tangent_space_chart Uc phi psi Vc i p u (X a)).

  Context {k : nat} (th : manifold_form psiX VcX k.+1) (hth : IsSmoothMForm UcX phiX psiX VcX th).

  (** * 2. The integrand *)

  (** [θ_{(p, t)} (∂ₜ, T insₜ X₁, …, T insₜ X_k)]. *)
  Definition mcyl_integrand (p : M) (X : Fin k -> tangent_space psi Vc p) (t : R) : R
    := th (p, t) (fprepend (mcyl_field Uc phi psi Vc p t)
         (fun a => tangent_map Uc phi psi Vc UcX phiX psiX VcX (ins t) (hins t) p (X a))).

  Lemma mcyl_integrand_chart (i : I) (p : M) (u : Uc i p) (X : Fin k -> tangent_space psi Vc p)
    : mcyl_integrand p X
      = fun t => cformX th i (cyl_point (phi i p) t) (cyl_slot (comps i p u X)).
  Proof.
    apply path_forall; intro t.
    refine (_ @ (chart_form_point UcX phiX psiX VcX th i (p, t) u _)^).
    refine (ap (th (p, t)) (path_forall _ _ _)).
    refine (fskip_cases k fin_zero _ _ _).
    - unfold cyl_slot. rewrite !fprepend_zero. exact (mcyl_field_chart Uc phi psi Vc p t i u).
    - intro q. unfold cyl_slot. rewrite !fprepend_skip.
      refine (ap (tangent_map Uc phi psi Vc UcX phiX psiX VcX (ins t) (hins t) p)
                (eisretr (chart_vector Uc phi psi Vc i p u) (X q))^ @ _).
      exact (mcyl_ins_chart_vector Uc phi psi Vc t i p u _).
  Qed.

  Local Lemma hE (i : I) : IsSmoothFormOn (cyl_over (Vc i)) (cformX th i).
  Proof.
    exact (isformon_chart_form UcX phiX psiX VcX th (fst hth) i, snd hth i).
  Qed.

  (** * 3. The operator *)

  Definition MCylValue (p : M) (X : Fin k -> tangent_space psi Vc p) : Type
    := {r : R & is_integral (mcyl_integrand p X) 0 1 r}.

  Global Instance ishprop_mcylvalue (p : M) (X : Fin k -> tangent_space psi Vc p)
    : IsHProp (MCylValue p X).
  Proof.
    pose proof (ishprop_is_integral (mcyl_integrand p X) 0 1) as hi.
    apply hprop_allpath. intros [r hr] [s hs]. apply path_sigma_hprop. cbn.
    pose proof (atlas_cover p) as c. strip_truncations. destruct c as [i u].
    pose proof (cyl_integrable (Vc i) _ (cyl_smooth_continuous (Vc i) (oV i) _ (snd (hE i) (cyl_slot (comps i p u X))))
                  (phi i p) (chart_maps_to (IsChart := atlas_chart i) p u)) as q.
    rewrite <- (mcyl_integrand_chart i p u X) in q.
    exact (is_integral_unique _ 0 1 _ _ q hr hs).
  Qed.

  Local Definition mcyl_value_at (p : M) (X : Fin k -> tangent_space psi Vc p)
    (c : {i : I & Uc i p}) : MCylValue p X.
  Proof.
    destruct c as [i u].
    destruct (cyl_op_exists (Vc i) (oV i) _ (hE i)) as [kap hk].
    exists (kap (phi i p) (comps i p u X)).
    rewrite (mcyl_integrand_chart i p u X).
    exact (hk _ (chart_maps_to (IsChart := atlas_chart i) p u) _).
  Qed.

  Definition mcyl_value (p : M) (X : Fin k -> tangent_space psi Vc p) : MCylValue p X
    := Trunc_rec (mcyl_value_at p X) (atlas_cover p).

  (** Michor's [I₀¹ ∘ i_T] on [θ]. *)
  Definition mcyl_op : manifold_form psi Vc k := fun p X => (mcyl_value p X).1.

  Lemma mcyl_op_spec (p : M) (X : Fin k -> tangent_space psi Vc p)
    : is_integral (mcyl_integrand p X) 0 1 (mcyl_op p X).
  Proof. exact (mcyl_value p X).2. Qed.

  (** * 4. Its readings *)

  Theorem iscylinderop_chart (i : I)
    : IsCylinderOp (Vc i) (cformX th i) (chart_form Uc phi psi Vc mcyl_op i).
  Proof.
    intros y hy v.
    rewrite (chart_form_on Uc phi psi Vc mcyl_op i y hy v).
    set (u := chart_maps_from (IsChart := atlas_chart i) y hy).
    set (X := fun a => chart_vector Uc phi psi Vc i (psi i y) u (v a)).
    pose proof (mcyl_op_spec (psi i y) X) as s.
    rewrite (mcyl_integrand_chart i (psi i y) u X) in s.
    assert (ec : (fun a => tangent_space_chart Uc phi psi Vc i (psi i y) u (X a)) = v).
    { apply path_forall; intro a. exact (eissect (chart_vector Uc phi psi Vc i (psi i y) u) (v a)). }
    rewrite ec, (chart_right (IsChart := atlas_chart i) y hy) in s.
    exact s.
  Qed.

  Theorem issmoothmform_mcyl_op : IsSmoothMForm Uc phi psi Vc mcyl_op.
  Proof.
    refine (ismanifoldform_of_readings Uc phi psi Vc mcyl_op
              (fun i => isformon_cyl_op (Vc i) (oV i) _ (hE i) _ (iscylinderop_chart i)), _).
    intros i v.
    exact (snd (issmoothformon_cyl_op (Vc i) (oV i) _ (hE i) _ (iscylinderop_chart i)) v).
  Qed.

End Operator.

(** The zero form has zero integrand. *)
Example mcyl_integrand_at `{ExcludedMiddle} `{PropResizing} `{Univalence} {M : Type} `{IsTopology M}
  `{!IsHausdorff M} {n : nat} {I : Type}
  (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
  (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc} {k : nat}
  (p : M) (X : Fin k -> tangent_space psi Vc p) (t : R)
  : mcyl_integrand Uc phi psi Vc (k := k) (fun _ _ => 0) p X t = 0
  := idpath.
