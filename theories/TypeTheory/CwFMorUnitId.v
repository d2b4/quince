(** Strict morphisms of categories with families preserving a base
    type, the unit type and extensional identity types. A strict
    morphism [F] from [M] to [N] preserves base types [o] and [o'] in
    the empty contexts when [F o] is [o'] along [F]'s path [F 1 = 1]
    ([PreservesBase]); unit structures when [F] sends [N₁] to [N₁]
    ([PreservesUnit]); and identity structures when it sends [Id_A(a, a')]
    to [Id_{F A}(F a, F a')] ([PreservesId]). Then [F] sends [tt] to
    [tt] and [r_{A,a}] to [r_{F A, F a}], terms of a contractible type
    and of a proposition.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, section 5 (pages 35-36), where a strict cwf-morphism
    preserves an [Iext]-structure when it maps the components of the
    source to those of the target on the nose, and Theorem 10 (page 43),
    where the base type [o] is preserved on the nose.

    Contents:
    1. Base types
    2. Unit types
    3. Identity types

    Layer: TypeTheory.
    Dependencies: CwF, CwFUnit, CwFIdentity, CwFMorphism; Categories
    Category, Functor, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUnit CwFIdentity CwFMorphism.

Section Preserves.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (F : CwFMor M N).

  (** * 1. Base types *)

  Definition PreservesBase (ob : cwf_ty M (cwf_empty M)) (ob' : cwf_ty N (cwf_empty N)) : Type
    := transport (fun Γ : D => cwf_ty N Γ) (cm_empty F) (cm_ty F ob) = ob'.

  (** * 2. Unit types *)

  Definition PreservesUnit (U : UnitStr M) (U' : UnitStr N) : Type
    := forall Γ : C, cm_ty F (unit_ty U Γ) = unit_ty U' (cm_fun F Γ).

  (** [F tt = tt], [tt] being the only term of [N₁]. *)
  Lemma preserves_unit_tt {U : UnitStr M} {U' : UnitStr N} (h : PreservesUnit U U') (Γ : C)
    : transport (fun B : cwf_ty N (cm_fun F Γ) => cwf_tm N (cm_fun F Γ; B)) (h Γ)
        (cm_tm F (unit_tt U Γ))
      = unit_tt U' (cm_fun F Γ).
  Proof. exact (@path_contr _ (unit_tm_contr U' _) _ _). Qed.

  (** * 3. Identity types *)

  Definition PreservesId (J : IdStr M) (J' : IdStr N) : Type
    := forall (Γ : C) (A : cwf_ty M Γ) (a a' : cwf_tm M (Γ; A)),
       cm_ty F (id_ty J A a a') = id_ty J' (cm_ty F A) (cm_tm F a) (cm_tm F a').

  (** [F r_{A,a} = r_{F A, F a}], the terms of an identity type forming
      a proposition. *)
  Lemma preserves_id_refl {J : IdStr M} {J' : IdStr N} (h : PreservesId J J') (Γ : C)
    (A : cwf_ty M Γ) (a : cwf_tm M (Γ; A))
    : transport (fun B : cwf_ty N (cm_fun F Γ) => cwf_tm N (cm_fun F Γ; B)) (h Γ A a a)
        (cm_tm F (id_refl J a))
      = id_refl J' (cm_tm F a).
  Proof. apply path_ishprop. Qed.

End Preserves.

(** The identity morphism preserves each structure. *)
Example cwfmor_id_preserves_unit `{Funext} {C : PreCategory} (M : CwF C) (U : UnitStr M)
  : PreservesUnit (cwfmor_id M) U U
  := fun Γ => idpath.

Example cwfmor_id_preserves_id `{Funext} {C : PreCategory} (M : CwF C) (J : IdStr M)
  : PreservesId (cwfmor_id M) J J
  := fun Γ A a a' => idpath.

Example cwfmor_id_preserves_base `{Funext} {C : PreCategory} (M : CwF C) (ob : cwf_ty M (cwf_empty M))
  : PreservesBase (cwfmor_id M) ob ob
  := idpath.
