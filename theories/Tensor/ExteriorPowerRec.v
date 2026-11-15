(** The universal property of the [n]-th exterior power [Λⁿ(M)]. The
    free module on [n]-tuples covers [Λⁿ(M)], each generator going to
    its product [ι v₀ ⋯ ι vₙ₋₁], so two homomorphisms on [Λⁿ(M)] that
    agree on these products are equal. An alternating [n]-linear map
    [g : Mⁿ -> N] lifts to [Λ(M)] ([Tensor/ExteriorLift]); restricted
    to [Λⁿ(M)] it is a homomorphism taking each product to the value of
    [g], and the only one. A homomorphism [φ] on [Λⁿ(M)] restricts to
    the alternating [n]-linear map [v ↦ φ (ι v₀ ⋯ ι vₙ₋₁)]. So the type
    of alternating [n]-linear maps [Mⁿ -> N] is equivalent to the type
    of homomorphisms [Λⁿ(M) -> N].

    Original, over [Tensor/ExteriorPower], [Tensor/ExteriorLift] and
    [Tensor/ExteriorWedge], with [LinearAlgebra/LinearMap] for being a
    homomorphism as a proposition; Mathlib
    [exteriorPower.alternatingMapLinearEquiv] read for the statement
    shape only. There the correspondence is a linear equivalence; here
    it is an equivalence of types, the maps paired with their
    [IsMultilinear] and [IsAlternating] or [IsModuleHom] instances.

    Contents:
    1. Products of n letters span
    2. The lift of an alternating map
    3. The equivalence
    4. Examples

    Layer: Tensor.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring.
From Quince.Algebra Require Import Module ModuleHom KernelImage Submodule.
From Quince.LinearAlgebra Require Import LinearMap.
From Quince.Tensor Require Import FreeModuleOn FreeModuleOnRec Multilinear Alternating ExteriorAlgebra
  ExteriorWedge ExteriorLift ExteriorPower.

Local Open Scope hierarchy_scope.

(** * 1. Products of n letters span *)

Section Span.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M} (n : nat).

  Local Notation L := (submodule_carrier (ealg_power (R := R) (M := M) n)).

  (** [ι v₀ ⋯ ι vₙ₋₁] as an element of [Λⁿ(M)]. *)
  Definition ealg_power_wedge_elem (v : Fin n -> M) : L := (ealg_wedge n v; ealg_power_wedge n v).

  Global Instance ismultilinear_ealg_power_wedge_elem
    : IsMultilinear (R := R) (M := fun _ => M) ealg_power_wedge_elem.
  Proof.
    constructor.
    - intros v i x y. apply path_sigma_hprop. exact (multilinear_plus (f := ealg_wedge n) v i x y).
    - intros v i r x. apply path_sigma_hprop. exact (multilinear_scalar (f := ealg_wedge n) v i r x).
  Qed.

  Global Instance isalternating_ealg_power_wedge_elem : IsAlternating ealg_power_wedge_elem.
  Proof.
    intros v a b hab hv. apply path_sigma_hprop. exact (alternating_eq (ealg_wedge n) v a b hab hv).
  Qed.

  (** The free module on [n]-tuples onto [Λⁿ(M)]. *)
  Definition ealg_power_cover (m : fm_carrier (R := R) (Fin n -> M)) : L
    := (ealg_power_map n m; tr (m; idpath)).

  Global Instance ismodulehom_ealg_power_cover : IsModuleHom (R := R) ealg_power_cover.
  Proof.
    constructor.
    - intros m m'. apply path_sigma_hprop. exact (modulehom_plus (ealg_power_map n) m m').
    - intros r m. apply path_sigma_hprop. exact (modulehom_scalar (ealg_power_map n) r m).
  Qed.

  Lemma ealg_power_cover_gen (v : Fin n -> M) : ealg_power_cover (fm_gen _ v) = ealg_power_wedge_elem v.
  Proof. apply path_sigma_hprop. exact (fm_rec_gen _ _ v). Qed.

  (** Two homomorphisms on [Λⁿ(M)] agreeing on the products of [n]
      letters are equal. *)
  Theorem ealg_power_hom_ext {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N}
    (φ ψ : L -> N) `{!IsModuleHom (R := R) φ} `{!IsModuleHom (R := R) ψ}
    (e : forall v, φ (ealg_power_wedge_elem v) = ψ (ealg_power_wedge_elem v)) (x : L) : φ x = ψ x.
  Proof.
    destruct x as [y p].
    refine (Trunc_ind (fun p' : ealg_power n y => φ (y; p') = ψ (y; p')) (fun q => _) p).
    destruct q as [m q].
    assert (c : ealg_power_cover m = (y; tr (m; q))) by (apply path_sigma_hprop; exact q).
    refine ((ap φ c)^ @ _ @ ap ψ c).
    refine (fm_hom_ext _ (fun m => φ (ealg_power_cover m)) (fun m => ψ (ealg_power_cover m)) (fun v => _) m).
    rewrite ealg_power_cover_gen. exact (e v).
  Qed.
End Span.

(** * 2. The lift of an alternating map *)

Section Lift.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N} (n : nat).

  Local Notation L := (submodule_carrier (ealg_power (R := R) (M := M) n)).

  Section Alt.

    Context (g : (Fin n -> M) -> N) `{!IsMultilinear (R := R) (M := fun _ => M) g} `{!IsAlternating g}.

    (** The lift of [g] restricted to [Λⁿ(M)]. *)
    Definition ealg_power_lift (x : L) : N := ealg_lift n g x.1.

    Global Instance ismodulehom_ealg_power_lift : IsModuleHom (R := R) ealg_power_lift
      := ismodulehom_compose pr1 (ealg_lift n g).

    Theorem ealg_power_lift_wedge (v : Fin n -> M) : ealg_power_lift (ealg_power_wedge_elem n v) = g v.
    Proof. exact (ealg_lift_wedge n g v). Qed.

    Theorem ealg_power_lift_unique (φ : L -> N) `{!IsModuleHom (R := R) φ}
      (e : forall v, φ (ealg_power_wedge_elem n v) = g v) (x : L) : φ x = ealg_power_lift x.
    Proof.
      exact (ealg_power_hom_ext n φ ealg_power_lift (fun v => e v @ (ealg_power_lift_wedge v)^) x).
    Qed.
  End Alt.

  (** A homomorphism on [Λⁿ(M)] restricts to an alternating [n]-linear map. *)
  Definition ealg_power_restrict (φ : L -> N) (v : Fin n -> M) : N := φ (ealg_power_wedge_elem n v).

  Global Instance ismultilinear_ealg_power_restrict (φ : L -> N) `{!IsModuleHom (R := R) φ}
    : IsMultilinear (R := R) (M := fun _ => M) (ealg_power_restrict φ)
    := ismultilinear_compose (ealg_power_wedge_elem n) φ.

  Global Instance isalternating_ealg_power_restrict (φ : L -> N) `{!IsModuleHom (R := R) φ}
    : IsAlternating (ealg_power_restrict φ).
  Proof.
    intros v a b hab hv. unfold ealg_power_restrict.
    rewrite (alternating_eq (ealg_power_wedge_elem n) v a b hab hv). exact (modulehom_zero φ).
  Qed.
End Lift.

(** * 3. The equivalence *)

Section Universal.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    {N : Type} `{Plus N, Zero N, Neg N, Scalar R N} `{!IsLeftModule R N} (n : nat).

  Local Notation L := (submodule_carrier (ealg_power (R := R) (M := M) n)).

  (** The alternating [n]-linear maps [Mⁿ -> N] and the homomorphisms [Λⁿ(M) -> N]. *)
  Local Notation Alt
    := {g : (Fin n -> M) -> N & IsMultilinear (R := R) (M := fun _ => M) g * IsAlternating g}.
  Local Notation Hom := {φ : L -> N & IsModuleHom (R := R) φ}.

  Definition ealg_power_lift_alt (ga : Alt) : Hom
    := (ealg_power_lift n ga.1 (IsMultilinear0 := fst ga.2) (IsAlternating0 := snd ga.2);
        ismodulehom_ealg_power_lift n ga.1 (IsMultilinear0 := fst ga.2) (IsAlternating0 := snd ga.2)).

  Definition ealg_power_restrict_hom (φh : Hom) : Alt
    := (ealg_power_restrict n φh.1;
        (ismultilinear_ealg_power_restrict n φh.1 (IsModuleHom0 := φh.2),
         isalternating_ealg_power_restrict n φh.1 (IsModuleHom0 := φh.2))).

  Theorem ealg_power_restrict_lift (ga : Alt) : ealg_power_restrict_hom (ealg_power_lift_alt ga) = ga.
  Proof.
    destruct ga as [g [hm ha]]. apply path_sigma_hprop. apply path_forall; intro v.
    exact (ealg_power_lift_wedge n g (IsMultilinear0 := hm) (IsAlternating0 := ha) v).
  Qed.

  Theorem ealg_power_lift_restrict (φh : Hom) : ealg_power_lift_alt (ealg_power_restrict_hom φh) = φh.
  Proof.
    destruct φh as [φ hφ]. apply path_sigma_hprop. apply path_forall; intro x.
    exact (ealg_power_lift_unique n (ealg_power_restrict n φ) φ (fun v => idpath) x)^.
  Qed.

  (** The universal property: alternating [n]-linear maps [Mⁿ -> N] are
      homomorphisms [Λⁿ(M) -> N]. *)
  Definition equiv_ealg_power_rec : Alt <~> Hom
    := equiv_adjointify ealg_power_lift_alt ealg_power_restrict_hom ealg_power_lift_restrict
         ealg_power_restrict_lift.

  Theorem equiv_ealg_power_rec_wedge (ga : Alt) (v : Fin n -> M)
    : (equiv_ealg_power_rec ga).1 (ealg_power_wedge_elem n v) = ga.1 v.
  Proof. exact (ealg_power_lift_wedge n ga.1 (IsMultilinear0 := fst ga.2) (IsAlternating0 := snd ga.2) v). Qed.
End Universal.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}.

  (** The element [ι v₀ ⋯ ι vₙ₋₁] of [Λⁿ(M)] lies over the product. *)
  Example ealg_power_wedge_elem_pr1 (n : nat) (v : Fin n -> M)
    : (ealg_power_wedge_elem (R := R) n v).1 = ealg_wedge n v := idpath.

  (** The cover sends a generator to its product. *)
  Example ealg_power_cover_at (n : nat) (m : fm_carrier (R := R) (Fin n -> M))
    : (ealg_power_cover n m).1 = ealg_power_map n m := idpath.

  (** Restricting a homomorphism is evaluating it on products. *)
  Example ealg_power_restrict_at (n : nat)
    (φ : submodule_carrier (ealg_power (R := R) (M := M) n) -> R) (v : Fin n -> M)
    : ealg_power_restrict n φ v = φ (ealg_power_wedge_elem n v) := idpath.

  (** On [Λ¹(M)], the lift of an alternating map [g] takes [ι u] to [g (u)]. *)
  Example ealg_power_lift_one (g : (Fin 1 -> M) -> R) `{!IsMultilinear (R := R) (M := fun _ => M) g}
    `{!IsAlternating g} (v : Fin 1 -> M)
    : ealg_power_lift 1 g (ealg_power_wedge_elem 1 v) = g v
    := ealg_power_lift_wedge 1 g v.
End Examples.
