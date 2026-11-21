(** Charts. A chart of a space [M] onto [Rⁿ] is unbundled data
    [(Uc, φ, ψ, Vc)]: [Uc] open in [M], [Vc] open in [Rⁿ], and [φ], [ψ]
    inverse to each other between them, with open sets corresponding on
    both sides ([IsChart]). So [fvec n] needs no [Open] instance: its
    open sets are Analysis/OpenVec's [IsOpenVec]. Two charts give the
    transition map [φⱼ ∘ ψᵢ] on [Vcᵢ ∩ ψᵢ⁻¹(Ucⱼ)], which is open
    ([chart_transition_open]); it maps into the transition domain the
    other way round ([chart_transition_into]), and the two transitions
    are inverse ([chart_transition_inv]). A chart is a chart onto the
    model space [Rⁿ] of Differential/ModelChart, with [IsOpenVec] as its
    open sets ([ischart_modelchart], [modelchart_ischart]).

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), 1.1 (p. 1), with the
    shape of the AFP entry *Smooth Manifolds* (Immler and Zhan, 2018),
    theory [Chart].

    Contents:
    1. Charts
    2. Transitions
    3. Charts onto a model space
    4. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space.
From Quince.Analysis Require Import OpenVec OpenSubsets.
From Quince.Differential Require Import ModelChart.

Local Open Scope hierarchy_scope.

(** * 1. Charts *)

(** [φ] maps the open [Uc] of [M] onto the open [Vc] of [Rⁿ], with
    inverse [ψ]; open subsets of [Uc] and of [Vc] correspond. *)
Class IsChart {M : Type} `{Open M} {n : nat} (Uc : M -> HProp) (phi : M -> fvec (R := R) n)
  (psi : fvec (R := R) n -> M) (Vc : fvec (R := R) n -> HProp) := {
  chart_open_dom : is_open Uc ;
  chart_open_cod : IsOpenVec Vc ;
  chart_maps_to : forall x, Uc x -> Vc (phi x) ;
  chart_maps_from : forall y, Vc y -> Uc (psi y) ;
  chart_left : forall x, Uc x -> psi (phi x) = x ;
  chart_right : forall y, Vc y -> phi (psi y) = y ;
  chart_open_image : forall O, is_open O -> IsOpenVec (Vc ⊓ preimage psi O) ;
  chart_open_preimage : forall W, IsOpenVec W -> is_open (Uc ⊓ preimage phi W) }.

Section Charts.

  Context {M : Type} `{Open M} {n : nat}.

  Lemma chart_phi_inj (Uc : M -> HProp) (phi : M -> fvec (R := R) n) (psi : fvec (R := R) n -> M)
    (Vc : fvec (R := R) n -> HProp) `{!IsChart Uc phi psi Vc}
    (x x' : M) (ux : Uc x) (ux' : Uc x') (p : phi x = phi x') : x = x'.
  Proof. exact ((chart_left x ux)^ @ ap psi p @ chart_left x' ux'). Qed.

  Lemma chart_psi_inj (Uc : M -> HProp) (phi : M -> fvec (R := R) n) (psi : fvec (R := R) n -> M)
    (Vc : fvec (R := R) n -> HProp) `{!IsChart Uc phi psi Vc}
    (y y' : fvec (R := R) n) (vy : Vc y) (vy' : Vc y') (p : psi y = psi y') : y = y'.
  Proof. exact ((chart_right y vy)^ @ ap phi p @ chart_right y' vy'). Qed.

  (** * 2. Transitions *)

  Context (Ui Uj : M -> HProp) (phii phij : M -> fvec (R := R) n)
    (psii psij : fvec (R := R) n -> M) (Vi Vj : fvec (R := R) n -> HProp)
    `{ci : !IsChart Ui phii psii Vi} `{cj : !IsChart Uj phij psij Vj}.

  (** The domain [Vcᵢ ∩ ψᵢ⁻¹(Ucⱼ)] of the transition [φⱼ ∘ ψᵢ] is open. *)
  Lemma chart_transition_open : IsOpenVec (Vi ⊓ preimage psii Uj).
  Proof. exact (chart_open_image (IsChart := ci) Uj (chart_open_dom (IsChart := cj))). Qed.

  Lemma chart_transition_into
    : MapsInto (Vi ⊓ preimage psii Uj) (Vj ⊓ preimage psij Ui) (fun y => phij (psii y)).
  Proof.
    intros y [vy uy]. split.
    - exact (chart_maps_to (IsChart := cj) _ uy).
    - change (Ui (psij (phij (psii y)))). rewrite (chart_left (IsChart := cj) _ uy).
      exact (chart_maps_from (IsChart := ci) y vy).
  Qed.

  Lemma chart_transition_inv (y : fvec (R := R) n) (hy : (Vi ⊓ preimage psii Uj) y)
    : phii (psij (phij (psii y))) = y.
  Proof.
    destruct hy as [vy uy].
    rewrite (chart_left (IsChart := cj) (psii y) uy). exact (chart_right (IsChart := ci) y vy).
  Qed.

End Charts.

(** * 3. Charts onto a model space *)

(** [Rⁿ] with its open sets [IsOpenVec]. *)
Definition open_fvec (n : nat) : Open (fvec (R := R) n) := fun U => IsOpenVec U.

(** A chart onto [Rⁿ] is a chart onto the model space [Rⁿ] with the open
    sets [IsOpenVec], and conversely: the fields are the same. *)
Definition ischart_modelchart {M : Type} `{Open M} {n : nat} (Uc : M -> HProp)
  (phi : M -> fvec (R := R) n) (psi : fvec (R := R) n -> M) (Vc : fvec (R := R) n -> HProp)
  (c : IsChart Uc phi psi Vc)
  : IsModelChart (openE := open_fvec n) Uc phi psi Vc
  := Build_IsModelChart _ _ _ (open_fvec n) _ _ _ _
       (chart_open_dom (IsChart := c)) (chart_open_cod (IsChart := c))
       (chart_maps_to (IsChart := c)) (chart_maps_from (IsChart := c))
       (chart_left (IsChart := c)) (chart_right (IsChart := c))
       (chart_open_image (IsChart := c)) (chart_open_preimage (IsChart := c)).

Definition modelchart_ischart {M : Type} `{Open M} {n : nat} (Uc : M -> HProp)
  (phi : M -> fvec (R := R) n) (psi : fvec (R := R) n -> M) (Vc : fvec (R := R) n -> HProp)
  (c : IsModelChart (openE := open_fvec n) Uc phi psi Vc)
  : IsChart Uc phi psi Vc
  := Build_IsChart _ _ _ _ _ _ _
       (modelchart_open_dom (IsModelChart := c)) (modelchart_open_cod (IsModelChart := c))
       (modelchart_maps_to (IsModelChart := c)) (modelchart_maps_from (IsModelChart := c))
       (modelchart_left (IsModelChart := c)) (modelchart_right (IsModelChart := c))
       (modelchart_open_image (IsModelChart := c))
       (modelchart_open_preimage (IsModelChart := c)).

(** * 4. Examples *)

(** The identity chart on [Rⁿ]. *)

Definition ischart_id `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  : @IsChart (fvec (R := R) n) (open_fvec n) n (fun _ => Build_HProp Unit) idmap idmap
      (fun _ => Build_HProp Unit).
Proof.
  snapply Build_IsChart.
  - exact isopenvec_full.
  - exact isopenvec_full.
  - intros; exact tt.
  - intros; exact tt.
  - reflexivity.
  - reflexivity.
  - intros O oO. exact (isopenvec_meet _ _ isopenvec_full oO).
  - intros W oW. exact (isopenvec_meet _ _ isopenvec_full oW).
Defined. (* computes: the Example ischart_id_left *)

Example ischart_id_left `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (x : fvec (R := R) n)
  : @chart_left _ (open_fvec n) n _ _ _ _ (ischart_id n) x tt = idpath
  := idpath.

(** Read as a chart onto a model space and back, a chart is itself, by
    computation. *)
Example modelchart_ischart_roundtrip {M : Type} `{Open M} {n : nat} (Uc : M -> HProp)
    (phi : M -> fvec (R := R) n) (psi : fvec (R := R) n -> M) (Vc : fvec (R := R) n -> HProp)
    (c : IsChart Uc phi psi Vc)
  : modelchart_ischart Uc phi psi Vc (ischart_modelchart Uc phi psi Vc c) = c
  := idpath.
