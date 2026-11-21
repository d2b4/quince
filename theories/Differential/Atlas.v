(** Smooth atlases and smooth functions on a manifold. A smooth atlas
    on a space [M] is a family of charts (Differential/Chart) over an
    index type [I], covering [M], whose transitions [φⱼ ∘ ψᵢ] are smooth
    on their open domains ([IsSmoothAtlas]); the smooth structure is
    this data, an explicit parameter. [M] is second countable when a
    countable family of open sets is a base of its topology
    ([IsSecondCountable]). A function [f : M → R] is smooth when
    [f ∘ ψᵢ] is smooth on every [Vcᵢ] ([IsSmoothFunction]); smooth
    functions contain the constants and are closed under sums and
    products, and read through chart [j] on the domain of a transition
    they are the transition composed with [f ∘ ψⱼ], smooth there
    ([issmoothfunction_transition]). Smoothness on an open set restricts
    to an open subset ([issmoothon_subset]).

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), 1.1–1.4 (pp. 1–4), with
    the shape of the AFP entry *Smooth Manifolds* (Immler and Zhan,
    2018), locale [c_manifold]. Michor's manifolds are separable and
    metrizable; Hausdorff with a countable base is the hypothesis used
    later, and Urysohn's metrization theorem, which Quince lacks, makes
    the two agree.

    Contents:
    1. Atlases
    2. Smooth functions
    3. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space Base.
From Quince.Analysis Require Import OpenVec OpenSubsets.
From Quince.Differential Require Import CkOn SmoothOn ModelChart Chart.

Local Open Scope hierarchy_scope.

(** * 1. Atlases *)

(** Charts [(Ucᵢ, φᵢ, ψᵢ, Vcᵢ)] covering [M], with smooth transitions. *)
Class IsSmoothAtlas `{lem : ExcludedMiddle} `{ua : Univalence}
  {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
  (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
  (Vc : I -> fvec (R := R) n -> HProp) := {
  atlas_chart : forall i, IsChart (Uc i) (phi i) (psi i) (Vc i) ;
  atlas_cover : forall x, merely {i : I & Uc i x} ;
  atlas_smooth : forall i j,
    IsSmoothMapOn (Vc i ⊓ preimage (psi i) (Uc j)) (fun y => phi j (psi i y)) }.

(** A countable family of open sets from which every open set is a
    union: Topology/Base's [open_base] holds of every open set. *)
Class IsSecondCountable (M : Type) `{Open M}
  := second_countable : merely {B : nat -> M -> HProp
       & ((forall k, is_open (B k)) * (forall U, is_open U -> @is_open M (open_base B) U))%type}.

(** Smoothness on an open set holds on its open subsets. *)
Lemma issmoothon_subset `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (U V : fvec (R := R) n -> HProp) (sVU : subset V U)
  (f : fvec (R := R) n -> R) (hf : IsSmoothOn U f) : IsSmoothOn V f.
Proof.
  strip_truncations. destruct hf as [P hP]. apply tr. exists P. intro K.
  destruct (hP K) as [[h0 hs] hc]. refine ((_, _), _).
  - intros y vy. exact (h0 y (sVU y vy)).
  - intros w lw y vy i. exact (hs w lw y (sVU y vy) i).
  - intros w lw y vy. exact (hc w lw y (sVU y vy)).
Qed.

(** * 2. Smooth functions *)

Section Smooth.

  Context {M : Type} `{Open M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp).

  (** [f] is smooth through every chart. *)
  Definition IsSmoothFunction `{lem : ExcludedMiddle} `{ua : Univalence} (f : M -> R) : Type
    := forall i, IsSmoothOn (Vc i) (fun y => f (psi i y)).

  Definition smooth_function `{lem : ExcludedMiddle} `{ua : Univalence}
    : Type := {f : M -> R & IsSmoothFunction f}.

  Lemma atlas_open_cod `{lem : ExcludedMiddle} `{ua : Univalence}
    `{A : !IsSmoothAtlas Uc phi psi Vc}
    (i : I) : IsOpenVec (Vc i).
  Proof. exact (modelchart_open_cod (IsModelChart := atlas_chart i)). Qed.

  Lemma issmoothfunction_const `{lem : ExcludedMiddle} `{ua : Univalence}
    `{A : !IsSmoothAtlas Uc phi psi Vc}
    (c : R) : IsSmoothFunction (fun _ => c).
  Proof. intro i. exact (issmoothon_const (Vc i) (atlas_open_cod i) c). Qed.

  Lemma issmoothfunction_plus `{lem : ExcludedMiddle} `{ua : Univalence}
    `{A : !IsSmoothAtlas Uc phi psi Vc}
    (f g : M -> R) (hf : IsSmoothFunction f) (hg : IsSmoothFunction g)
    : IsSmoothFunction (fun x => f x + g x).
  Proof. intro i. exact (issmoothon_plus (Vc i) (atlas_open_cod i) _ _ (hf i) (hg i)). Qed.

  Lemma issmoothfunction_mult `{lem : ExcludedMiddle} `{ua : Univalence}
    `{A : !IsSmoothAtlas Uc phi psi Vc}
    (f g : M -> R) (hf : IsSmoothFunction f) (hg : IsSmoothFunction g)
    : IsSmoothFunction (fun x => f x * g x).
  Proof. intro i. exact (issmoothon_mult (Vc i) (atlas_open_cod i) _ _ (hf i) (hg i)). Qed.

  (** Read through chart [j] on the domain of the transition from [i],
      a smooth function is [f ∘ ψⱼ] after the transition, and smooth. *)
  Lemma issmoothfunction_transition `{lem : ExcludedMiddle} `{ua : Univalence}
    `{A : !IsSmoothAtlas Uc phi psi Vc}
    (f : M -> R) (hf : IsSmoothFunction f) (i j : I)
    : IsSmoothOn (Vc i ⊓ preimage (psi i) (Uc j)) (fun y => f (psi j (phi j (psi i y)))).
  Proof.
    refine (issmoothon_compose _ (chart_transition_open (Uc i) (Uc j) (phi i) (phi j) (psi i) (psi j)
                                    (Vc i) (Vc j) (ci := atlas_chart i) (cj := atlas_chart j))
              (Vc j) (atlas_open_cod j) (fun y => phi j (psi i y)) (fun z => f (psi j z)) _
              (atlas_smooth i j) (hf j)).
    intros y hy. exact (fst (chart_transition_into (Uc i) (Uc j) (phi i) (phi j) (psi i) (psi j)
                               (Vc i) (Vc j) (ci := atlas_chart i) (cj := atlas_chart j) y hy)).
  Qed.

  Lemma transition_read `{lem : ExcludedMiddle} `{ua : Univalence}
    `{A : !IsSmoothAtlas Uc phi psi Vc}
    (f : M -> R) (i j : I) (y : fvec (R := R) n)
    (hy : (Vc i ⊓ preimage (psi i) (Uc j)) y)
    : f (psi j (phi j (psi i y))) = f (psi i y).
  Proof. exact (ap f (modelchart_left (IsModelChart := atlas_chart j) (psi i y) (snd hy))). Qed.

End Smooth.

(** * 3. Examples *)

(** [Rⁿ] with the single identity chart. *)
Definition issmoothatlas_id `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  : @IsSmoothAtlas _ _ (fvec (R := R) n) (open_fvec n) n Unit (fun _ _ => Build_HProp Unit)
      (fun _ => idmap) (fun _ => idmap) (fun _ _ => Build_HProp Unit).
Proof.
  snapply Build_IsSmoothAtlas.
  - intro i. exact (ischart_id n).
  - intro x. exact (tr (tt; tt)).
  - intros i j k.
    exact (issmoothon_coord _ (isopenvec_meet _ _ isopenvec_full isopenvec_full) k).
Qed.

(** A coordinate is a smooth function on [Rⁿ]. *)
Example issmoothfunction_coord `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (k : Fin n)
  : @IsSmoothFunction (fvec (R := R) n) n Unit (fun _ => idmap) (fun _ _ => Build_HProp Unit)
      _ _ (fun x => x k)
  := fun _ => issmoothon_coord _ isopenvec_full k.

Example issmoothfunction_at `{lem : ExcludedMiddle} `{ua : Univalence}
  {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
  (Vc : I -> fvec (R := R) n -> HProp) (f : M -> R)
  : IsSmoothFunction psi Vc f = forall i, IsSmoothOn (Vc i) (fun y => f (psi i y))
  := idpath.

Example issecondcountable_at (M : Type) `{Open M}
  : IsSecondCountable M
    = merely {B : nat -> M -> HProp
        & ((forall k, is_open (B k)) * (forall U, is_open U -> @is_open M (open_base B) U))%type}
  := idpath.

