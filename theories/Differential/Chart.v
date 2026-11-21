(** Charts. A chart of a space [M] onto [Rⁿ] is unbundled data
    [(Uc, φ, ψ, Vc)]: [Uc] open in [M], [Vc] open in [Rⁿ], and [φ], [ψ]
    inverse to each other between them, with open sets corresponding on
    both sides ([IsChart]). So [fvec n] needs no [Open] instance: its
    open sets are Analysis/OpenVec's [IsOpenVec]. Two charts give the
    transition map [φⱼ ∘ ψᵢ] on [Vcᵢ ∩ ψᵢ⁻¹(Ucⱼ)], which is open
    ([chart_transition_open]); it maps into the transition domain the
    other way round ([chart_transition_into]), and the two transitions
    are inverse ([chart_transition_inv]). [IsChart] is defined as a
    chart onto the model space [Rⁿ] of Differential/ModelChart, with
    [IsOpenVec] as its open sets ([open_fvec]), so its fields are
    [IsModelChart]'s ([ischart_modelchart], [modelchart_ischart]).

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

(** [Rⁿ] with its open sets [IsOpenVec]. *)
Definition open_fvec (n : nat) : Open (fvec (R := R) n) := fun U => IsOpenVec U.

(** [φ] maps the open [Uc] of [M] onto the open [Vc] of [Rⁿ], with
    inverse [ψ]; open subsets of [Uc] and of [Vc] correspond. It is a
    chart onto the model space [Rⁿ] of Differential/ModelChart, with
    the open sets [IsOpenVec], and its fields are [IsModelChart]'s
    ([modelchart_open_dom] to [modelchart_open_preimage]). A
    definition and no class: a chart is passed by name, as
    [(IsModelChart := c)]. *)
Definition IsChart {M : Type} `{Open M} {n : nat} (Uc : M -> HProp)
  (phi : M -> fvec (R := R) n) (psi : fvec (R := R) n -> M) (Vc : fvec (R := R) n -> HProp)
  : Type
  := IsModelChart (openE := open_fvec n) Uc phi psi Vc.

Section Charts.

  Context {M : Type} `{Open M} {n : nat}.

  Lemma chart_phi_inj (Uc : M -> HProp) (phi : M -> fvec (R := R) n) (psi : fvec (R := R) n -> M)
    (Vc : fvec (R := R) n -> HProp) `{c : !IsChart Uc phi psi Vc}
    (x x' : M) (ux : Uc x) (ux' : Uc x') (p : phi x = phi x') : x = x'.
  Proof. exact (@modelchart_phi_inj _ _ _ (open_fvec n) Uc phi psi Vc c x x' ux ux' p). Qed.

  Lemma chart_psi_inj (Uc : M -> HProp) (phi : M -> fvec (R := R) n) (psi : fvec (R := R) n -> M)
    (Vc : fvec (R := R) n -> HProp) `{c : !IsChart Uc phi psi Vc}
    (y y' : fvec (R := R) n) (vy : Vc y) (vy' : Vc y') (p : psi y = psi y') : y = y'.
  Proof. exact (@modelchart_psi_inj _ _ _ (open_fvec n) Uc phi psi Vc c y y' vy vy' p). Qed.

  (** * 2. Transitions *)

  Context (Ui Uj : M -> HProp) (phii phij : M -> fvec (R := R) n)
    (psii psij : fvec (R := R) n -> M) (Vi Vj : fvec (R := R) n -> HProp)
    `{ci : !IsChart Ui phii psii Vi} `{cj : !IsChart Uj phij psij Vj}.

  (** The domain [Vcᵢ ∩ ψᵢ⁻¹(Ucⱼ)] of the transition [φⱼ ∘ ψᵢ] is open. *)
  Lemma chart_transition_open : IsOpenVec (Vi ⊓ preimage psii Uj).
  Proof.
    exact (modelchart_open_image (IsModelChart := ci) Uj
             (modelchart_open_dom (IsModelChart := cj))).
  Qed.

  Lemma chart_transition_into
    : MapsInto (Vi ⊓ preimage psii Uj) (Vj ⊓ preimage psij Ui) (fun y => phij (psii y)).
  Proof.
    intros y [vy uy]. split.
    - exact (modelchart_maps_to (IsModelChart := cj) _ uy).
    - change (Ui (psij (phij (psii y)))). rewrite (modelchart_left (IsModelChart := cj) _ uy).
      exact (modelchart_maps_from (IsModelChart := ci) y vy).
  Qed.

  Lemma chart_transition_inv (y : fvec (R := R) n) (hy : (Vi ⊓ preimage psii Uj) y)
    : phii (psij (phij (psii y))) = y.
  Proof.
    destruct hy as [vy uy].
    rewrite (modelchart_left (IsModelChart := cj) (psii y) uy).
    exact (modelchart_right (IsModelChart := ci) y vy).
  Qed.

End Charts.

(** * 3. Charts onto a model space *)

(** A chart onto [Rⁿ] is a chart onto the model space [Rⁿ] with the open
    sets [IsOpenVec], and conversely, by definition. *)
Definition ischart_modelchart {M : Type} `{Open M} {n : nat} (Uc : M -> HProp)
  (phi : M -> fvec (R := R) n) (psi : fvec (R := R) n -> M) (Vc : fvec (R := R) n -> HProp)
  (c : IsChart Uc phi psi Vc)
  : IsModelChart (openE := open_fvec n) Uc phi psi Vc
  := c.

Definition modelchart_ischart {M : Type} `{Open M} {n : nat} (Uc : M -> HProp)
  (phi : M -> fvec (R := R) n) (psi : fvec (R := R) n -> M) (Vc : fvec (R := R) n -> HProp)
  (c : IsModelChart (openE := open_fvec n) Uc phi psi Vc)
  : IsChart Uc phi psi Vc
  := c.

(** * 4. Examples *)

(** The identity chart on [Rⁿ]. *)

Definition ischart_id `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  : @IsChart (fvec (R := R) n) (open_fvec n) n (fun _ => Build_HProp Unit) idmap idmap
      (fun _ => Build_HProp Unit).
Proof.
  snapply Build_IsModelChart.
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
  : modelchart_left (IsModelChart := ischart_id n) x tt = idpath
  := idpath.

(** Read as a chart onto a model space and back, a chart is itself, by
    computation. *)
Example modelchart_ischart_roundtrip {M : Type} `{Open M} {n : nat} (Uc : M -> HProp)
    (phi : M -> fvec (R := R) n) (psi : fvec (R := R) n -> M) (Vc : fvec (R := R) n -> HProp)
    (c : IsChart Uc phi psi Vc)
  : modelchart_ischart Uc phi psi Vc (ischart_modelchart Uc phi psi Vc c) = c
  := idpath.
