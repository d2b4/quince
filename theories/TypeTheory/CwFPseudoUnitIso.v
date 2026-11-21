(** Every pseudo cwf-morphism preserves the unit type. In a category
    with families with a unit type, the projection [p : Γ · N₁ -> Γ] is
    an isomorphism, with inverse [⟨id, tt⟩] ([unit_p_isiso]). Two types
    over [Γ] whose projections are isomorphisms are isomorphic as types
    ([ty_iso_of_p_isiso]): the morphism is [p_A · p_B⁻¹], and a
    morphism over [Γ] from such a type to itself is the identity. A
    pseudo cwf-morphism [F] carries a type whose projection is an
    isomorphism to another, since [p_{FA} = ρ⁻¹ · F p_A]
    ([pm_p_isiso]). So [F N₁ ≅ N₁] at every context
    ([pseudo_preserves_unit_iso]), for any unit structures on the two
    cwfs: preserving [N₁] is a property of every pseudo morphism.

    Original. Used for the last statement of Theorem 10 of Castellan,
    Clairambault and Dybjer, "Categories with families: unityped,
    simply typed, dependently typed", arXiv 1904.00827v2 (page 43),
    whose 2-category [Cwf^{2,Iext,Σ,Π,o}_dem] of democratic cwfs drops
    [N₁] from the structures its morphisms preserve.

    Contents:
    1. The projection of the unit type
    2. Types with invertible projections
    3. Pseudo morphisms preserve the unit type

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso FullyFaithful.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFTypeCat CwFUnit
  CwFPseudoMor CwFPseudoPreserves CwFDemocratic.

Section Proj.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).

  (** * 1. The projection of the unit type *)

  (** [p · ⟨id, tt⟩ = id] on [Γ · N₁], as both have the unique term of [N₁]. *)
  Lemma unit_p_sect (U : UnitStr M) (Γ : C)
    : cat_comp (cwf_p M Γ (unit_ty U Γ)) (cwf_inst M (unit_tt U Γ))
      = cat_id (cwf_ext M Γ (unit_ty U Γ)).
  Proof.
    apply path_cwf_ext.
    - exact (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_inst M _) @ id_right _ @ (id_left _)^).
    - apply (unit_total_unique M U); exact (unit_ty_subst U _).
  Qed.

  (** [p : Γ · N₁ ≅ Γ], with inverse [⟨id, tt⟩]; [unit_rep_iso] of
      [CwFDemocratic] is its inverse at the empty context. *)
  Definition unit_p_isiso (U : UnitStr M) (Γ : C) : IsIso (cwf_p M Γ (unit_ty U Γ))
    := Build_IsIso C _ _ _ (cwf_inst M (unit_tt U Γ)) (unit_p_sect U Γ) (cwf_p_inst M _).

  Example unit_p_isiso_inv (U : UnitStr M) (Γ : C)
    : iso_inv (unit_p_isiso U Γ) = cwf_inst M (unit_tt U Γ)
    := idpath.

  (** * 2. Types with invertible projections *)

  (** A map over [Γ] from [Γ · A] to itself is the identity when [p_A] is invertible. *)
  Lemma over_isiso_id {Γ : C} {A : Ty Γ} (hA : IsIso (cwf_p M Γ A))
    (h : hom (cwf_ext M Γ A) (cwf_ext M Γ A)) (e : cat_comp h (cwf_p M Γ A) = cwf_p M Γ A)
    : h = cat_id _.
  Proof.
    refine ((id_right h)^ @ ap (cat_comp h) (iso_sect hA)^ @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) e @ iso_sect hA).
  Qed.

  (** Two types whose projections are invertible are isomorphic, by [p_A · p_B⁻¹]. *)
  Definition ty_iso_of_p_isiso {Γ : C} {A B : Ty Γ} (hA : IsIso (cwf_p M Γ A))
    (hB : IsIso (cwf_p M Γ B))
    : Iso (C := ty_precategory M Γ) A B.
  Proof.
    pose (f := (cat_comp (cwf_p M Γ A) (iso_inv hB);
                assoc' _ _ _ @ ap (cat_comp _) (iso_retr hB) @ id_right _) : ty_hom M Γ A B).
    pose (g := (cat_comp (cwf_p M Γ B) (iso_inv hA);
                assoc' _ _ _ @ ap (cat_comp _) (iso_retr hA) @ id_right _) : ty_hom M Γ B A).
    refine (Build_Iso (ty_precategory M Γ) A B f (Build_IsIso (ty_precategory M Γ) A B f g _ _)).
    - apply path_ext_over. exact (over_isiso_id hA _ (ty_comp M Γ f g).2).
    - apply path_ext_over. exact (over_isiso_id hB _ (ty_comp M Γ g f).2).
  Defined. (* data: its morphism is [p_A · p_B⁻¹] *)

  Example ty_iso_of_p_isiso_mor {Γ : C} {A B : Ty Γ} (hA : IsIso (cwf_p M Γ A))
    (hB : IsIso (cwf_p M Γ B))
    : (iso_mor (ty_iso_of_p_isiso hA hB)).1 = cat_comp (cwf_p M Γ A) (iso_inv hB)
    := idpath.

  (** Any two unit types over [Γ] are isomorphic. *)
  Definition unit_ty_iso (U U' : UnitStr M) (Γ : C)
    : Iso (C := ty_precategory M Γ) (unit_ty U Γ) (unit_ty U' Γ)
    := ty_iso_of_p_isiso (unit_p_isiso U Γ) (unit_p_isiso U' Γ).

  Example unit_ty_iso_mor (U U' : UnitStr M) (Γ : C)
    : (iso_mor (unit_ty_iso U U' Γ)).1
      = cat_comp (cwf_p M Γ (unit_ty U Γ)) (cwf_inst M (unit_tt U' Γ))
    := idpath.

End Proj.

(** * 3. Pseudo morphisms preserve the unit type *)

Section Pseudo.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N).

  Local Notation F := (pm_fun P).

  (** [p_{FA} = ρ⁻¹ · F p_A] is invertible when [p_A] is. *)
  Definition pm_p_isiso {Γ : C} {A : cwf_ty M Γ} (hA : IsIso (cwf_p M Γ A))
    : IsIso (cwf_p N (F Γ) (pm_ty P A)).
  Proof.
    refine (transport IsIso (pm_rho_inv_p P Γ A) _).
    exact (iso_is_iso (iso_comp (iso_inverse (pm_rho P Γ A))
                                (functor_on_iso F (Build_Iso C _ _ _ hA)))).
  Defined. (* data: its inverse is computed from [ρ] and [F] *)

  (** [F N₁ ≅ N₁], for any unit structures on [M] and [N]. *)
  Definition pseudo_preserves_unit_iso (U : UnitStr M) (U' : UnitStr N)
    : PseudoPreservesUnit P U U'
    := fun Γ => ty_iso_of_p_isiso N (pm_p_isiso (unit_p_isiso M U Γ)) (unit_p_isiso N U' (F Γ)).

  Example pseudo_preserves_unit_iso_mor (U : UnitStr M) (U' : UnitStr N) (Γ : C)
    : (iso_mor (pseudo_preserves_unit_iso U U' Γ)).1
      = cat_comp (cwf_p N (F Γ) (pm_ty P (unit_ty U Γ))) (cwf_inst N (unit_tt U' (F Γ)))
    := idpath.

End Pseudo.
