(** The [n]-th exterior power [Λⁿ(M)], the span in [Λ(M)] of the
    products of [n] letters, and the algebra map [Λ(f)] a linear map
    [f] induces. [Λⁿ(M)] is the image of the linear map from the free
    module on [n]-tuples. [Λ(f)] is the lift of [ι ∘ f], whose squares
    vanish; it takes a product of letters to the product of their
    images, so [Λⁿ(M)] into [Λⁿ(M')], and [Λ] is a functor.

    Original, over [Tensor/ExteriorWedge] and
    [Tensor/ExteriorAlgebraRec]; Mathlib [exteriorPower] and
    [ExteriorAlgebra.map] read for the statement shapes.

    Contents:
    1. The n-th exterior power
    2. The induced map
    3. Examples

    Layer: Tensor.
    Dependencies: ExteriorWedge, ExteriorAlgebraRec, ExteriorAlgebra,
    FreeModuleOn, FreeModuleOnRec; Algebra Submodule, KernelImage,
    AlgebraOver, RingHom, Module, ModuleHom; Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Truncations,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module ModuleHom RingHom KernelImage Submodule AlgebraOver.
From Quince.Tensor Require Import FreeModuleOn FreeModuleOnRec ExteriorAlgebra ExteriorAlgebraRec
  ExteriorWedge.

Local Open Scope hierarchy_scope.

(** * 1. The n-th exterior power *)

Section Power.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M} (n : nat).

  Local Notation E := (ealg_carrier (R := R) M).

  Definition ealg_power_map : fm_carrier (R := R) (Fin n -> M) -> E
    := fm_rec (Fin n -> M) (ealg_wedge n).

  Global Instance ismodulehom_ealg_power_map : IsModuleHom (R := R) ealg_power_map
    := ismodulehom_fm_rec _ _.

  (** [Λⁿ(M)]: the span of the products of [n] letters. *)
  Definition ealg_power : E -> Type := image ealg_power_map.

  Global Instance issubmodule_ealg_power : IsSubmodule (R := R) ealg_power
    := issubmodule_image ealg_power_map.

  Lemma ealg_power_wedge (v : Fin n -> M) : ealg_power (ealg_wedge n v).
  Proof. exact (tr (fm_gen _ v; fm_rec_gen _ _ v)). Qed.

End Power.

(** * 2. The induced map *)

Section Map.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {M' : Type} `{Plus M', Zero M', Neg M', Scalar R M'} `{!IsLeftModule R M'}
    (f : M -> M') `{!IsModuleHom (R := R) f}.

  Local Notation E := (ealg_carrier (R := R) M).
  Local Notation E' := (ealg_carrier (R := R) M').

  (** [Λ(f)], from [ι ∘ f], whose squares vanish. *)
  Definition ealg_map : E -> E'
    := ealg_rec (fun u => ealg_iota M' (f u)) (fun u => ealg_iota_sq M' (f u)).

  Global Instance isringhom_ealg_map : IsRingHom ealg_map := isringhom_ealg_rec _ _.

  Global Instance ismodulehom_ealg_map : IsModuleHom (R := R) ealg_map := ismodulehom_ealg_rec _ _.

  Lemma ealg_map_iota (u : M) : ealg_map (ealg_iota M u) = ealg_iota M' (f u).
  Proof. exact (ealg_rec_iota _ _ u). Qed.

  Theorem ealg_map_wedge (k : nat) (v : Fin k -> M)
    : ealg_map (ealg_wedge k v) = ealg_wedge k (fun i => f (v i)).
  Proof.
    induction k as [| k IH]; [exact (ringhom_one ealg_map) |].
    cbn [ealg_wedge]. rewrite (ringhom_mult ealg_map), IH, ealg_map_iota. reflexivity.
  Qed.

  Theorem ealg_map_power (k : nat) (x : E) (hx : ealg_power k x) : ealg_power k (ealg_map x).
  Proof.
    unfold ealg_power, image in *. strip_truncations. destruct hx as [c p]. destruct p. apply tr.
    pose (h := fm_rec (R := R) (Fin k -> M) (fun v => fm_gen (R := R) (Fin k -> M') (fun i => f (v i)))).
    exists (h c).
    refine (fm_hom_ext (Fin k -> M) (fun c => ealg_power_map k (h c))
              (fun c => ealg_map (ealg_power_map k c)) _ c).
    intro v. unfold h, ealg_power_map. rewrite !fm_rec_gen. exact (ealg_map_wedge k v)^.
  Qed.

End Map.

Theorem ealg_map_compose `{Funext} {R : Type} `{IsCommutativeRing R}
  {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
  {M' : Type} `{Plus M', Zero M', Neg M', Scalar R M'} `{!IsLeftModule R M'}
  {M'' : Type} `{Plus M'', Zero M'', Neg M'', Scalar R M''} `{!IsLeftModule R M''}
  (f : M -> M') `{!IsModuleHom (R := R) f} (f' : M' -> M'') `{!IsModuleHom (R := R) f'}
  (x : ealg_carrier (R := R) M)
  : ealg_map (fun u => f' (f u)) x = ealg_map f' (ealg_map f x).
Proof.
  refine (ealg_hom_ext _ (fun x => ealg_map f' (ealg_map f x)) _ x). intro u.
  rewrite !ealg_map_iota. reflexivity.
Qed.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}.

  (** The empty product [1] spans [Λ⁰(M)]. *)
  Example ealg_power_one : ealg_power (R := R) (M := M) 0 1
    := ealg_power_wedge 0 (fun i : Fin 0 => match i with end).

  (** The induced map of the identity on a letter. *)
  Example ealg_map_idmap_iota (u : M) : ealg_map (R := R) idmap (ealg_iota M u) = ealg_iota M u
    := ealg_map_iota idmap u.

End Examples.
