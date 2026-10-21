(** Simply typed categories with families and closed types. A type [A]
    of the empty context is a closed type; along the empty substitution
    [⟨⟩ : Γ -> 1] it is a type [A[⟨⟩]] in every context [Γ], and
    substituting it again along [s : Δ -> Γ] gives [A[⟨⟩]] in [Δ], since
    [s · ⟨⟩ = ⟨⟩]. A category with families is simply typed when every
    type is closed in exactly one way: [A ↦ A[⟨⟩]] is an equivalence
    from the closed types to the types of each context. Then the types
    form one set, [Ty(1)], invariant under substitution. A unityped
    category with families is simply typed.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, section 4.1 and Definition 9 (page 17): a simply
    typed cwf is a cwf whose presheaf of types is constant; here the
    constant set is the closed types, and constancy the equivalence
    along the empty substitution.

    Contents:
    1. Closed types and their terms
    2. Simply typed categories with families

    Layer: TypeTheory.
    Dependencies: CwF, CwFRenaming; Categories Category, Functor,
    Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFRenaming.

(** * 1. Closed types and their terms *)

Section Closed.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** The closed type [A], as the type [A[⟨⟩]] of [Γ]. *)
  Definition closed_ty (Γ : C) (A : Ty (cwf_empty M)) : Ty Γ := ty_subst Ty (cwf_bang M Γ) A.

  (** [A[⟨⟩][s] = A[⟨⟩]]. *)
  Definition closed_ty_subst {Γ Δ : C} (s : hom Δ Γ) (A : Ty (cwf_empty M))
    : ty_subst Ty s (closed_ty Γ A) = closed_ty Δ A
    := (ty_subst_comp Ty s (cwf_bang M Γ) A)^
       @ ap (fun t => ty_subst Ty t A) (cwf_bang_unique M (cat_comp s (cwf_bang M Γ))).

  Lemma closed_ty_empty (A : Ty (cwf_empty M)) : closed_ty (cwf_empty M) A = A.
  Proof.
    unfold closed_ty. refine (ap (fun t => ty_subst Ty t A) (cwf_bang_unique M (cat_id _))^ @ _).
    exact (ty_subst_id Ty A).
  Qed.

  (** A term of a closed type substituted along [s : Δ -> Γ]. *)
  Definition closed_tm_subst {Γ Δ : C} (s : hom Δ Γ) {A : Ty (cwf_empty M)}
    (a : Tm (Γ; closed_ty Γ A)) : Tm (Δ; closed_ty Δ A)
    := transport (fun B => Tm (Δ; B)) (closed_ty_subst s A) (tm_subst Ty Tm s a).

End Closed.

Arguments closed_ty {_ C} M Γ A.

(** * 2. Simply typed categories with families *)

Definition IsSimplyTyped `{Funext} {C : PreCategory} (M : CwF C) : Type
  := forall Γ : C, IsEquiv (closed_ty M Γ).

(** A unityped category with families is simply typed: a map between
    contractible types is an equivalence. *)
Lemma issimplytyped_unityped `{Funext} {C : PreCategory} (M : CwF C) {hM : IsUnityped M}
  : IsSimplyTyped M.
Proof. intro Γ. exact _. Qed.

Example issimplytyped_renaming `{Funext} : IsSimplyTyped renaming_cwf
  := issimplytyped_unityped renaming_cwf.
