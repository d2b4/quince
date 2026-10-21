(** The unit type in a category with families. An [N₁]-structure is a
    type [1] in every context, stable under substitution, whose terms
    in each context form a contractible set: a natural transformation
    from the terminal presheaf to [Ty] and an isomorphism of the
    terminal presheaf with its terms. Its unique term is stable under
    substitution.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 25 (page 36), with Definition 11's (page 20)
    [N₁]-structure on simply typed cwfs; the isomorphism with the
    terminal presheaf is the contractibility of the terms.

    Contents:
    1. [N₁]-structures
    2. The unique term, stable under substitution

    Layer: TypeTheory.
    Dependencies: CwF; Categories Category, Functor, Elements;
    Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF.

Section Unit.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** * 1. [N₁]-structures *)

  Record UnitStr := {
    unit_ty : forall Γ : C, Ty Γ ;
    unit_ty_subst : forall (Γ Δ : C) (s : hom Δ Γ), ty_subst Ty s (unit_ty Γ) = unit_ty Δ ;
    unit_tm_contr : forall Γ : C, Contr (Tm (Γ; unit_ty Γ)) }.

  (** * 2. The unique term, stable under substitution *)

  Context (N : UnitStr).

  Definition unit_tt (Γ : C) : Tm (Γ; unit_ty N Γ) := @center _ (unit_tm_contr N Γ).

  Example unit_tt_center (Γ : C) : unit_tt Γ = @center _ (unit_tm_contr N Γ) := idpath.

  Lemma unit_tm_unique {Γ : C} (t : Tm (Γ; unit_ty N Γ)) : t = unit_tt Γ.
  Proof. exact (@contr _ (unit_tm_contr N Γ) t)^. Qed.

  (** [tt[s] = tt], along [1[s] = 1]. *)
  Lemma unit_tt_subst {Γ Δ : C} (s : hom Δ Γ)
    : transport (fun B => Tm (Δ; B)) (unit_ty_subst N Γ Δ s) (tm_subst Ty Tm s (unit_tt Γ))
      = unit_tt Δ.
  Proof. apply unit_tm_unique. Qed.

End Unit.

Arguments unit_ty {_ C M} N Γ : rename.
Arguments unit_ty_subst {_ C M} N {Γ Δ} s : rename.
Arguments unit_tm_contr {_ C M} N Γ : rename.
Arguments unit_tt {_ C M} N Γ : rename.
