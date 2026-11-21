(** Smooth atlases modelled on a normed space. A normed space [E] has
    the open sets of its metric [‖x - y‖] ([open_normed]). A map
    [f : E -> F] is smooth on [U] when it has a smooth tower there,
    Differential/DerivTowerOn's [IsSmoothTowerOn] ([HasSmoothTowerOn]).
    A smooth atlas on a space [M] modelled on [E] is a family of charts
    onto open sets of [E] (Differential/ModelChart) over an index type
    [I], covering [M], whose transitions [φⱼ ∘ ψᵢ] are smooth on their
    open domains ([IsBanachAtlas]); with [E] complete, [M] is a Banach
    manifold. A function [f : M → F] into a normed space is smooth when
    [f ∘ ψᵢ] is smooth on every [Vcᵢ] ([IsBanachSmoothFunction]). Read
    through chart [i] on the domain of a transition, [f ∘ ψⱼ] smooth on
    [Vcⱼ] gives [f ∘ ψᵢ] smooth there, as the transition followed by
    [f ∘ ψⱼ], by Faà di Bruno's formula ([banach_read_transition]).

    The results take [ExcludedMiddle] and, through the reals,
    [Univalence], but no choice.

    Original, following Kriegl and Michor, *The Convenient Setting of
    Global Analysis* (AMS Mathematical Surveys and Monographs 53, 1997),
    27.1 (p. 264): an atlas is a family of charts covering [M] whose
    chart changings are defined on open sets, and a [C^∞]-atlas one
    whose chart changings are smooth. Not as there: the model is a
    normed space, not a convenient vector space; smoothness is by
    Fréchet derivative towers, which on Banach spaces Kriegl and Michor
    show to agree with their smoothness by curves, not proved here; and
    [M] is a space, as in section 24 (Differential/Atlas), not a set.

    Contents:
    1. Open sets of a normed space
    2. Atlases
    3. Smooth functions
    4. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets.
From Quince.Reals Require Import Axioms Abs.
From Quince.Algebra Require Import Module.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear
  BoundedMultilinearSpace.
From Quince.Topology Require Import Space Metric.
From Quince.Differential Require Import DerivTower FaaDiBrunoTower DerivTowerOn ModelChart.

Local Open Scope hierarchy_scope.

(** * 1. Open sets of a normed space *)

Section NormedOpen.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}.
  Context {E : Type} `{Plus E, Zero E, Neg E, Scalar R E} (nE : E -> R)
    {hE : IsNormedModule E Rabs nE}.

  (** The open sets of the metric [‖x - y‖]. *)
  Definition open_normed : Open E := open_metric (norm_dist nE).

  Definition istopology_normed : IsTopology E (H := open_normed)
    := istopology_metric (norm_dist nE) (IsMetric0 := ismetric_norm_dist Rabs nE).
End NormedOpen.

(** * 2. Atlases *)

Section Atlas.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}.
  Context {E : Type} `{Plus E, Zero E, Neg E, Scalar R E} (nE : E -> R)
    {hE : IsNormedModule E Rabs nE}.

  (** [f] has a smooth tower on [U]. *)
  Definition HasSmoothTowerOn {F : Type} `{Plus F, Zero F, Neg F, Scalar R F} (nF : F -> R)
      {hF : IsNormedModule F Rabs nF} (U : E -> HProp) (f : E -> F) : Type
    := {D : forall k : nat, E -> BoundedMultilinear R nE nF k & IsSmoothTowerOn nE nF U f D}.

  (** Charts [(Ucᵢ, φᵢ, ψᵢ, Vcᵢ)] onto open sets of [E], covering [M],
      with smooth transitions. *)
  Class IsBanachAtlas {M : Type} `{Open M} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> E) (psi : I -> E -> M) (Vc : I -> E -> HProp) := {
    banachatlas_chart : forall i,
      IsModelChart (openE := open_normed nE) (Uc i) (phi i) (psi i) (Vc i) ;
    banachatlas_cover : forall x, merely {i : I & Uc i x} ;
    banachatlas_smooth : forall i j,
      HasSmoothTowerOn nE (Vc i ⊓ preimage (psi i) (Uc j)) (fun y => phi j (psi i y)) }.

  (** * 3. Smooth functions *)

  Context {M : Type} `{Open M} {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> E)
    (psi : I -> E -> M) (Vc : I -> E -> HProp) `{atl : !IsBanachAtlas Uc phi psi Vc}.
  Context {F : Type} `{Plus F, Zero F, Neg F, Scalar R F} (nF : F -> R)
    {hF : IsNormedModule F Rabs nF}.

  (** [f] read through every chart is smooth. *)
  Definition IsBanachSmoothFunction (f : M -> F) : Type
    := forall i, HasSmoothTowerOn nF (Vc i) (fun y => f (psi i y)).

  (** If [f] read through chart [j] is smooth, then read through chart
      [i] it is smooth on the domain of the transition [φⱼ ∘ ψᵢ]: there
      it is the transition followed by [f ∘ ψⱼ]. *)
  Theorem banach_read_transition (i j : I) (f : M -> F)
      (hf : HasSmoothTowerOn nF (Vc j) (fun y => f (psi j y)))
    : HasSmoothTowerOn nF (Vc i ⊓ preimage (psi i) (Uc j)) (fun y => f (psi i y)).
  Proof.
    pose (ci := banachatlas_chart i). pose (cj := banachatlas_chart j).
    destruct (banachatlas_smooth i j) as [Dt ht]. destruct hf as [Df hDf].
    exists (fdb_bml nE nE nF (fun y => bml0_eval nE nE (Dt 0%nat y)) Dt Df).
    intro n. refine (derivtoweron_ext nE nF _ n _ _ (fun y hy => _) _
                       (smoothtoweron_compose nE nE nF _ (Vc j) _ _ Dt Df
                          (fun y hy => fst (modelchart_transition_into (ci := ci) (cj := cj)
                                             (Uc i) (Uc j) (phi i) (phi j) (psi i) (psi j)
                                             (Vc i) (Vc j) y hy)) ht hDf n)).
    exact (ap f (modelchart_left (IsModelChart := cj) (psi i y) (snd hy))).
  Qed.

  (** A smooth function is smooth on the domain of every transition. *)
  Corollary banach_smooth_transition (i j : I) (f : M -> F) (hf : IsBanachSmoothFunction f)
    : HasSmoothTowerOn nF (Vc i ⊓ preimage (psi i) (Uc j)) (fun y => f (psi i y)).
  Proof. exact (banach_read_transition i j f (hf j)). Qed.
End Atlas.

(** * 4. Examples *)

(** A constant has a smooth tower on every subset. *)
Example hassmoothtoweron_const `{lem : ExcludedMiddle} `{ua : Univalence}
    {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    (nE : E -> R) (nF : F -> R) {hE : IsNormedModule E Rabs nE} {hF : IsNormedModule F Rabs nF}
    (U : E -> HProp) (c : F)
  : HasSmoothTowerOn nE nF U (fun _ => c)
  := (derivtower_const nE nF c;
      fun n => derivtoweron_of_tower nE nF U n _ _ (isderivtower_const nE nF n c)).

(** A normed space is a manifold modelled on itself, by the one chart
    [idmap] on the whole space. *)
Definition isbanachatlas_id `{lem : ExcludedMiddle} `{ua : Univalence}
    {E : Type} `{Plus E, Zero E, Neg E, Scalar R E} (nE : E -> R) {hE : IsNormedModule E Rabs nE}
  : @IsBanachAtlas _ _ _ _ _ _ _ nE _ _ (open_normed nE) Unit (fun _ => ⊤) (fun _ => idmap)
      (fun _ => idmap) (fun _ => ⊤).
Proof.
  snapply Build_IsBanachAtlas.
  - intro i. exact (ismodelchart_id (IsTopology0 := istopology_normed nE)).
  - intro x. exact (tr (tt; tt)).
  - intros i j. exists (derivtower_linear nE nE idmap (IsBoundedLinear0 := isboundedlinear_idmap nE)).
    intro n. exact (derivtoweron_of_tower nE nE _ n _ _ (isderivtower_linear nE nE n idmap)).
Defined. (* computes: the Example isbanachatlas_id_cover *)

Example isbanachatlas_id_cover `{lem : ExcludedMiddle} `{ua : Univalence}
    {E : Type} `{Plus E, Zero E, Neg E, Scalar R E} (nE : E -> R) {hE : IsNormedModule E Rabs nE}
    (x : E)
  : banachatlas_cover nE (IsBanachAtlas := isbanachatlas_id nE) x = tr (tt; tt)
  := idpath.

(** On any atlas, a constant is a smooth function. *)
Example isbanachsmoothfunction_const `{lem : ExcludedMiddle} `{ua : Univalence}
    {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E} `{Plus F, Zero F, Neg F, Scalar R F}
    (nE : E -> R) (nF : F -> R) {hE : IsNormedModule E Rabs nE} {hF : IsNormedModule F Rabs nF}
    {M : Type} `{Open M} {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> E)
    (psi : I -> E -> M) (Vc : I -> E -> HProp) (c : F)
  : IsBanachSmoothFunction nE psi Vc nF (fun _ => c)
  := fun i => hassmoothtoweron_const nE nF (Vc i) c.

(** The open sets of [R] as a normed space include its open balls. *)
Example open_normed_ball `{lem : ExcludedMiddle} `{ua : Univalence} (x e : R)
  : is_open (Open := open_normed Rabs) (ball (norm_dist Rabs) x e)
  := open_ball _ x e.
