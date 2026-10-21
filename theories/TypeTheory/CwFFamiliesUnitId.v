(** The families model has unit and extensional identity types when
    its universe does. Over a universe [(U, El)] of sets with a code
    [1] whose decoding is contractible, the constant family [1] is an
    [N₁]-structure; with codes [Id_u(x, y)] decoding to the paths
    [x = y], the family [γ ↦ Id_{A γ}(a γ, a' γ)] is an
    [Iₑₓₜ]-structure, its terms the pointwise paths.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definitions 24 and 25 (pages 35-36), for the
    families model of section 2.2 (pages 6-7) over a universe.

    Contents:
    1. The unit type
    2. Identity types

    Layer: TypeTheory.
    Dependencies: CwF, CwFFamilies, CwFUnit, CwFIdentity; Categories
    Category; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category.
From Quince.TypeTheory Require Import CwF CwFFamilies CwFUnit CwFIdentity.

Section FamiliesUnitId.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation M := (fam_cwf U El).

  (** * 1. The unit type *)

  Definition fam_unit_str (u₁ : U) (c : Contr (El u₁)) : UnitStr M.
  Proof.
    snapply (@Build_UnitStr _ _ M (fun Γ _ => u₁)).
    - intros Γ Δ s. reflexivity.
    - intro Γ. exact (@contr_forall _ _ _ (fun _ => c)).
  Defined. (* data: the unit type is the constant family *)

  Example fam_unit_tt (u₁ : U) (c : Contr (El u₁)) (Γ : HSet) (γ : Γ)
    : unit_tt (fam_unit_str u₁ c) Γ γ = @center _ c := idpath.

  (** * 2. Identity types *)

  Context (idc : forall u : U, El u -> El u -> U)
    (El_idc : forall (u : U) (x y : El u), El (idc u x y) <~> x = y).

  Definition fam_id_ty (Γ : HSet) (A : Γ -> U) (a a' : forall γ, El (A γ)) : Γ -> U
    := fun γ => idc (A γ) (a γ) (a' γ).

  (** The pairs [(a', c)] are the pointwise based paths. *)
  Lemma contr_fam_id (Γ : HSet) (A : Γ -> U) (a : forall γ, El (A γ))
    : Contr {a' : forall γ, El (A γ) & forall γ, El (fam_id_ty Γ A a a' γ)}.
  Proof.
    refine (istrunc_equiv_istrunc _
              (equiv_sig_coind (fun γ => El (A γ)) (fun γ y => El (idc (A γ) (a γ) y)))^-1).
    snapply contr_forall. intro γ. cbn.
    refine (istrunc_equiv_istrunc {y : El (A γ) & a γ = y} _).
    exact (equiv_functor_sigma_id (fun y => equiv_inverse (El_idc (A γ) (a γ) y))).
  Qed.

  Definition fam_id_str : IdStr M.
  Proof.
    snapply (@Build_IdStr _ _ M fam_id_ty).
    - intros Γ A a γ. exact ((El_idc (A γ) (a γ) (a γ))^-1 idpath).
    - exact contr_fam_id.
    - intros Γ Δ s A a a'. reflexivity.
  Defined. (* data: identity types are the pointwise codes *)

  Example fam_id_ty_compute (Γ : HSet) (A : Γ -> U) (a a' : forall γ, El (A γ)) (γ : Γ)
    : id_ty fam_id_str A a a' γ = idc (A γ) (a γ) (a' γ) := idpath.

End FamiliesUnitId.
