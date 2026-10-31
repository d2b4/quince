(** Families in a complete Heyting algebra, and subsets, as triposes.

    Over sets, the family hyperdoctrine of a complete Heyting algebra
    [H] that is a set ([Logic/FamilyHyperdoctrine]) has power objects
    [P X = (X -> H)], with membership [(p, x) ↦ p x] and comprehension
    [{R} γ = (x ↦ R (γ, x))] ([fam_power_objects]), so it is a tripos
    and satisfies Pitts's axiom (CA) ([fam_tripos_weak]); the identity
    on [H] is a generic predicate ([fam_generic]). Under univalence
    [HProp] is a set, and the powerset hyperdoctrine
    ([Logic/PowersetHyperdoctrine]) is a tripos in the same way
    ([pow_power_objects]), with the identity on [HProp] as a generic
    predicate ([pow_generic]).

    Original, following Hyland, Johnstone and Pitts, "Tripos theory",
    Math. Proc. Camb. Phil. Soc. 88 (1980), 205-232, Example 1.6 (i),
    pp. 210-211: the canonical tripos of a locale [A], [A^I] with the
    pointwise order, whose generic predicate is [id_A]. Here [H] is a
    Heyting algebra with joins over every type, as in
    [Logic/FamilyHyperdoctrine], and must be a set to be an object of
    the base. Subsets are the case [A = HProp] read through
    [Logic/PowersetHyperdoctrine], whose order is inclusion.

    Contents:
    1. Families
    2. Subsets
    3. Examples

    Layer: Logic.
    Dependencies: Tripos, GenericPredicate, FamilyHyperdoctrine,
    PowersetHyperdoctrine, Hyperdoctrine; Categories Category, Terminal,
    BinProduct, Exponential; Hierarchy Operations, Notations, Orders,
    LatticeOrder, Heyting, CompleteLattice, Subsets; HoTT Basics, Types,
    Universes.TruncType.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Universes.TruncType.
From Quince.Hierarchy Require Import Operations Notations Orders LatticeOrder Heyting
  CompleteLattice Subsets.
From Quince.Categories Require Import Category Terminal BinProduct Exponential.
From Quince.Logic Require Import HeytingPreorder Hyperdoctrine PowersetHyperdoctrine
  FamilyHyperdoctrine Tripos GenericPredicate.

Local Open Scope hierarchy_scope.

(** * 1. Families *)

Section Family.

  Context `{fe : Funext} {H : Type} `{Meet H, Join H, Top H, Bot H, Sup H}
    `{!IsHeytingAlgebra H, !IsCompleteLattice H, !IsHSet H}.

  Local Instance fam_le' (X : Type) : Le (X -> H) | 0 := fam_le X.

  Local Notation fam_rx := (fun (X Y : HSet) (f : X -> Y) (U : Y -> H) => U o f).

  Definition fam_sigma : HSet := Build_HSet H.

  (** Hyland, Johnstone and Pitts's generic predicate [id_A] of
      Example 1.6 (i): a family is its own code. *)
  Definition fam_generic
    : @GenericPredicate hset_precategory (fun X : HSet => X -> H) _ fam_rx fam_sigma idmap.
  Proof.
    snapply Build_GenericPredicate.
    - exact (fun Γ φ => φ).
    - exact (fun Γ φ => fam_le_refl φ).
    - exact (fun Γ φ => fam_le_refl φ).
  Defined. (* data: its codes and comprehensions are computed with *)

  Definition fam_pow (X : HSet) : HSet := Build_HSet (X -> H).

  Definition fam_mem (X : HSet) : fam_pow X * X -> H := fun w => fst w (snd w).

  Definition fam_compr {Γ X : HSet} (R : Γ * X -> H) : Γ -> fam_pow X
    := fun γ x => R (γ, x).

  Lemma fam_compr_path {Γ X : HSet} (R : Γ * X -> H) (w : Γ * X)
    : fam_mem X (hd_times binproducts_hset X (fam_compr R : hom Γ (fam_pow X)) w) = R w.
  Proof. exact (ap (fam_mem X) (hset_times_apply X _ w)). Qed.

  Definition fam_power_objects
    : @PowerObjects hset_precategory binproducts_hset (fun X : HSet => X -> H) _ fam_rx.
  Proof.
    snapply Build_PowerObjects.
    - exact fam_pow.
    - exact fam_mem.
    - exact @fam_compr.
    - exact (fun Γ X R w => fam_le_path idmap (fam_compr_path R w)^).
    - exact (fun Γ X R w => fam_le_path idmap (fam_compr_path R w)).
  Defined. (* data: its codes and comprehensions are computed with *)

  (** Pitts's axiom (CA) for families. *)
  Theorem fam_tripos_weak (X : HSet)
    : @IsWeakPowerObject hset_precategory binproducts_hset (fun X : HSet => X -> H)
        (fun X => fam_le X) (fun X => fam_meet X) (fun X => fam_top X)
        (fun X Y f U => U o f) (fun X => fam_imp) (@fam_ex H _) (@fam_all H _ _)
        X (fam_pow X) (fam_mem X).
  Proof. exact (tripos_weak fam_hyperdoctrine fam_power_objects X). Qed.

End Family.

(** * 2. Subsets *)

Section Powerset.

  Context `{Univalence}.

  Local Notation pow_rx := (fun (X Y : HSet) (f : X -> Y) => preimage f).

  Definition pow_sigma : HSet := Build_HSet HProp.

  (** The generic subset: a subset is its own code. *)
  Definition pow_generic
    : @GenericPredicate hset_precategory (fun X : HSet => X -> HProp) (fun X => subset_le X)
        pow_rx pow_sigma idmap.
  Proof.
    snapply Build_GenericPredicate.
    - exact (fun Γ φ => φ).
    - exact (fun Γ φ => subset_refl φ).
    - exact (fun Γ φ => subset_refl φ).
  Defined. (* data: its codes and comprehensions are computed with *)

  Definition pow_pow (X : HSet) : HSet := Build_HSet (X -> HProp).

  Definition pow_mem (X : HSet) : pow_pow X * X -> HProp := fun w => fst w (snd w).

  Definition pow_compr {Γ X : HSet} (R : Γ * X -> HProp) : Γ -> pow_pow X
    := fun γ x => R (γ, x).

  Lemma pow_compr_path {Γ X : HSet} (R : Γ * X -> HProp) (w : Γ * X)
    : pow_mem X (hd_times binproducts_hset X (pow_compr R : hom Γ (pow_pow X)) w) = R w.
  Proof. exact (ap (pow_mem X) (hset_times_apply X _ w)). Qed.

  Definition pow_power_objects
    : @PowerObjects hset_precategory binproducts_hset (fun X : HSet => X -> HProp)
        (fun X => subset_le X) pow_rx.
  Proof.
    snapply Build_PowerObjects.
    - exact pow_pow.
    - exact pow_mem.
    - exact @pow_compr.
    - exact (fun Γ X R w => transport idmap (ap trunctype_type (pow_compr_path R w))^).
    - exact (fun Γ X R w => transport idmap (ap trunctype_type (pow_compr_path R w))).
  Defined. (* data: its codes and comprehensions are computed with *)

End Powerset.

(** * 3. Examples *)

Section Examples.

  Context `{fe : Funext} {H : Type} `{Meet H, Join H, Top H, Bot H, Sup H}
    `{!IsHeytingAlgebra H, !IsCompleteLattice H, !IsHSet H}.

  Example fam_compr_apply {Γ X : HSet} (R : Γ * X -> H) (γ : Γ) (x : X)
    : tp_compr fam_power_objects R γ x = R (γ, x) := idpath.

  Example fam_generic_code {Γ : HSet} (φ : Γ -> H)
    : gp_code fam_generic φ = φ := idpath.

  (** The generic predicate on [P1 = (1 -> H)] of [tripos_generic]
      reads a family off at the point. *)
  Example fam_tripos_generic_code {Γ : HSet} (φ : Γ -> H) (γ : Γ)
    : gp_code (tripos_generic fam_hyperdoctrine fam_power_objects isterminal_unit) φ γ tt
      = φ γ := idpath.

End Examples.

Example pow_generic_code `{Univalence} {Γ : HSet} (φ : Γ -> HProp)
  : gp_code pow_generic φ = φ := idpath.

Example pow_compr_apply `{Univalence} {Γ X : HSet} (R : Γ * X -> HProp) (γ : Γ) (x : X)
  : tp_compr pow_power_objects R γ x = R (γ, x) := idpath.
