(** Charts onto a model space. A chart of a space [M] onto a space [E]
    is unbundled data [(Uc, φ, ψ, Vc)]: [Uc] open in [M], [Vc] open in
    [E], and [φ], [ψ] inverse to each other between them, with open sets
    corresponding on both sides ([IsModelChart]). The model [E] is any
    space: [Rⁿ] for section 24's charts (Differential/Chart, whose
    [IsChart] is the case [E = Rⁿ]), a normed space for Banach manifolds
    (Differential/BanachAtlas). Two charts give the transition map
    [φⱼ ∘ ψᵢ] on [Vcᵢ ∩ ψᵢ⁻¹(Ucⱼ)], which is open
    ([modelchart_transition_open]); it maps into the transition domain
    the other way round ([modelchart_transition_into]), and the two
    transitions are inverse ([modelchart_transition_inv]).

    Original, following Kriegl and Michor, *The Convenient Setting of
    Global Analysis* (AMS Mathematical Surveys and Monographs 53, 1997),
    27.1 (p. 264), for charts onto open subsets of a model space and
    their chart changings, in the form of Differential/Chart. Kriegl and
    Michor's [M] is a set whose topology the charts induce; here, as in
    section 24, [M] is a space and the charts are homeomorphisms.

    Contents:
    1. Charts
    2. Transitions
    3. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Notations Subsets.
From Quince.Topology Require Import Space.

Local Open Scope hierarchy_scope.

(** * 1. Charts *)

(** [φ] maps the open [Uc] of [M] onto the open [Vc] of [E], with
    inverse [ψ]; open subsets of [Uc] and of [Vc] correspond. *)
Class IsModelChart {M E : Type} `{openM : Open M} `{openE : Open E} (Uc : M -> HProp)
  (phi : M -> E) (psi : E -> M) (Vc : E -> HProp) := {
  modelchart_open_dom : is_open Uc ;
  modelchart_open_cod : is_open Vc ;
  modelchart_maps_to : forall x, Uc x -> Vc (phi x) ;
  modelchart_maps_from : forall y, Vc y -> Uc (psi y) ;
  modelchart_left : forall x, Uc x -> psi (phi x) = x ;
  modelchart_right : forall y, Vc y -> phi (psi y) = y ;
  modelchart_open_image : forall O, is_open O -> is_open (Vc ⊓ preimage psi O) ;
  modelchart_open_preimage : forall W, is_open W -> is_open (Uc ⊓ preimage phi W) }.

Section Charts.

  Context {M E : Type} `{openM : Open M} `{openE : Open E}.

  Lemma modelchart_phi_inj (Uc : M -> HProp) (phi : M -> E) (psi : E -> M) (Vc : E -> HProp)
    `{!IsModelChart Uc phi psi Vc} (x x' : M) (ux : Uc x) (ux' : Uc x') (p : phi x = phi x')
    : x = x'.
  Proof. exact ((modelchart_left x ux)^ @ ap psi p @ modelchart_left x' ux'). Qed.

  Lemma modelchart_psi_inj (Uc : M -> HProp) (phi : M -> E) (psi : E -> M) (Vc : E -> HProp)
    `{!IsModelChart Uc phi psi Vc} (y y' : E) (vy : Vc y) (vy' : Vc y') (p : psi y = psi y')
    : y = y'.
  Proof. exact ((modelchart_right y vy)^ @ ap phi p @ modelchart_right y' vy'). Qed.

  (** * 2. Transitions *)

  Context (Ui Uj : M -> HProp) (phii phij : M -> E) (psii psij : E -> M) (Vi Vj : E -> HProp)
    `{ci : !IsModelChart Ui phii psii Vi} `{cj : !IsModelChart Uj phij psij Vj}.

  (** The domain [Vcᵢ ∩ ψᵢ⁻¹(Ucⱼ)] of the transition [φⱼ ∘ ψᵢ] is open. *)
  Lemma modelchart_transition_open : is_open (Vi ⊓ preimage psii Uj).
  Proof.
    exact (modelchart_open_image (IsModelChart := ci) Uj
             (modelchart_open_dom (IsModelChart := cj))).
  Qed.

  Lemma modelchart_transition_into
    : forall y, (Vi ⊓ preimage psii Uj) y -> (Vj ⊓ preimage psij Ui) (phij (psii y)).
  Proof.
    intros y [vy uy]. split.
    - exact (modelchart_maps_to (IsModelChart := cj) _ uy).
    - change (Ui (psij (phij (psii y)))). rewrite (modelchart_left (IsModelChart := cj) _ uy).
      exact (modelchart_maps_from (IsModelChart := ci) y vy).
  Qed.

  Lemma modelchart_transition_inv (y : E) (hy : (Vi ⊓ preimage psii Uj) y)
    : phii (psij (phij (psii y))) = y.
  Proof.
    destruct hy as [vy uy].
    rewrite (modelchart_left (IsModelChart := cj) (psii y) uy).
    exact (modelchart_right (IsModelChart := ci) y vy).
  Qed.

End Charts.

(** * 3. Examples *)

(** A topological space is a chart of itself, by the identity on the
    whole space. *)
Definition ismodelchart_id {E : Type} `{openE : Open E} `{!IsTopology E}
  : IsModelChart (openM := openE) (openE := openE) (⊤ : E -> HProp) idmap idmap ⊤.
Proof.
  snapply Build_IsModelChart.
  - exact open_top.
  - exact open_top.
  - intros; exact tt.
  - intros; exact tt.
  - reflexivity.
  - reflexivity.
  - intros O oO. exact (open_meet _ _ open_top oO).
  - intros W oW. exact (open_meet _ _ open_top oW).
Defined. (* computes: the Example ismodelchart_id_right *)

Example ismodelchart_id_right {E : Type} `{openE : Open E} `{!IsTopology E} (y : E)
  : modelchart_right (IsModelChart := ismodelchart_id) y tt = idpath
  := idpath.
