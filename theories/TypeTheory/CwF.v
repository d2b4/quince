(** Categories with families. A category with families on a
    precategory [C] of contexts and substitutions has a presheaf [Ty] of
    types on [C], a set-valued functor [Tm] of terms on the category of
    elements of [Ty] (a term of [A] in [Γ] is an element of
    [Tm (Γ, A)], and a substitution [s : Δ -> Γ] sends it to a term of
    [A[s]] in [Δ]), an empty context that is terminal, and a context
    comprehension: for each type [A] in [Γ] a context [Γ.A] with
    [p : Γ.A -> Γ] and a term [q] of [A[p]], such that sending
    [u : Δ -> Γ.A] to [(u · p, q[u])] is an equivalence onto pairs of a
    substitution [s : Δ -> Γ] and a term of [A[s]]. Its inverse is
    substitution extension [⟨s, a⟩], with [⟨s, a⟩ · p = s],
    [q[⟨s, a⟩] = a] and [⟨u · p, q[u]⟩ = u].

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 1 (pages 6-7), after Dybjer, "Internal
    type theory" (1996): the [Fam]-valued presheaf there is here a
    presheaf of types with terms a functor on its category of elements,
    and the unique existence of [⟨s, a⟩] an equivalence. UniMath
    CategoryTheory.CategoriesWithFamilies.CatsWithFams, which follows
    the [Fam] form, was read for comparison.

    Contents:
    1. Substitution in types and terms
    2. Categories with families
    3. Substitution extension

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, Terminal, Elements;
    Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Terminal Elements.

(** * 1. Substitution in types and terms *)

Section Subst.

  Context `{Funext} {C : PreCategory} (Ty : Functor (opposite C) hset_precategory)
    (Tm : Functor (elements Ty) hset_precategory).

  (** [A[s]]. *)
  Definition ty_subst {Γ Δ : C} (s : hom Δ Γ) (A : Ty Γ) : Ty Δ := @fmor _ _ Ty Γ Δ s A.

  Lemma ty_subst_id {Γ : C} (A : Ty Γ) : ty_subst (cat_id Γ) A = A.
  Proof. exact (ap10 (fmor_id Ty Γ) A). Defined. (* computes: CwFWeaken's [⟨id, a⟩] transports along it *)

  Definition ty_subst_comp {Γ Δ Θ : C} (u : hom Θ Δ) (s : hom Δ Γ) (A : Ty Γ)
    : ty_subst (cat_comp u s) A = ty_subst u (ty_subst s A)
    := ap10 (@fmor_comp _ _ Ty Γ Δ Θ s u) A.

  (** [a[s]], a term of [A[s]]. *)
  Definition tm_subst {Γ Δ : C} (s : hom Δ Γ) {A : Ty Γ} (a : Tm (Γ; A)) : Tm (Δ; ty_subst s A)
    := @fmor _ _ Tm (Γ; A) (Δ; ty_subst s A) (s; idpath) a.

  (** [u ↦ (u · p, q[u])], for a comprehension [(p, q)] of [A]. *)
  Definition cwf_ext_map {Γ E : C} {A : Ty Γ} (p : hom E Γ) (q : Tm (E; ty_subst p A)) (Δ : C)
    (u : hom Δ E) : {s : hom Δ Γ & Tm (Δ; ty_subst s A)}
    := (cat_comp u p; transport (fun B => Tm (Δ; B)) (ty_subst_comp u p A)^ (tm_subst u q)).

End Subst.

(** * 2. Categories with families *)

Record CwF `{Funext} (C : PreCategory) := {
  cwf_ty : Functor (opposite C) hset_precategory ;
  cwf_tm : Functor (elements cwf_ty) hset_precategory ;
  cwf_empty : C ;
  cwf_empty_terminal : IsTerminal cwf_empty ;
  cwf_ext : forall Γ : C, cwf_ty Γ -> C ;
  cwf_p : forall (Γ : C) (A : cwf_ty Γ), hom (cwf_ext Γ A) Γ ;
  cwf_q : forall (Γ : C) (A : cwf_ty Γ), cwf_tm (cwf_ext Γ A; ty_subst cwf_ty (cwf_p Γ A) A) ;
  cwf_ext_equiv : forall (Γ : C) (A : cwf_ty Γ) (Δ : C),
    IsEquiv (cwf_ext_map cwf_ty cwf_tm (cwf_p Γ A) (cwf_q Γ A) Δ) }.

Arguments cwf_ty {_ C} M : rename.
Arguments cwf_tm {_ C} M : rename.
Arguments cwf_empty {_ C} M : rename.
Arguments cwf_empty_terminal {_ C} M _ : rename.
Arguments cwf_ext {_ C} M Γ A : rename.
Arguments cwf_p {_ C} M Γ A : rename.
Arguments cwf_q {_ C} M Γ A : rename.
Arguments cwf_ext_equiv {_ C} M Γ A Δ : rename.

(** * 3. Substitution extension *)

Section Extension.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** The empty substitution [⟨⟩ : Γ -> 1]. *)
  Definition cwf_bang (Γ : C) : hom Γ (cwf_empty M) := @center _ (cwf_empty_terminal M Γ).

  Lemma cwf_bang_unique {Γ : C} (s : hom Γ (cwf_empty M)) : s = cwf_bang Γ.
  Proof. exact (contr s)^. Qed.

  Definition cwf_ext_mor {Γ Δ : C} {A : Ty Γ} (u : hom Δ (cwf_ext M Γ A))
    : {s : hom Δ Γ & Tm (Δ; ty_subst Ty s A)}
    := cwf_ext_map Ty Tm (cwf_p M Γ A) (cwf_q M Γ A) Δ u.

  (** [⟨s, a⟩ : Δ -> Γ.A]. *)
  Definition cwf_pair {Γ Δ : C} {A : Ty Γ} (s : hom Δ Γ) (a : Tm (Δ; ty_subst Ty s A))
    : hom Δ (cwf_ext M Γ A)
    := @equiv_inv _ _ _ (cwf_ext_equiv M Γ A Δ) (s; a).

  Lemma cwf_ext_mor_pair {Γ Δ : C} {A : Ty Γ} (s : hom Δ Γ) (a : Tm (Δ; ty_subst Ty s A))
    : cwf_ext_mor (cwf_pair s a) = (s; a).
  Proof. exact (eisretr _ (s; a)). Qed.

  (** [⟨s, a⟩ · p = s]. *)
  Lemma cwf_p_pair {Γ Δ : C} {A : Ty Γ} (s : hom Δ Γ) (a : Tm (Δ; ty_subst Ty s A))
    : cat_comp (cwf_pair s a) (cwf_p M Γ A) = s.
  Proof. exact (cwf_ext_mor_pair s a)..1. Defined. (* computes: cwf_q_pair transports along it *)

  (** [q[⟨s, a⟩] = a], along [⟨s, a⟩ · p = s]. *)
  Lemma cwf_q_pair {Γ Δ : C} {A : Ty Γ} (s : hom Δ Γ) (a : Tm (Δ; ty_subst Ty s A))
    : transport (fun s' => Tm (Δ; ty_subst Ty s' A)) (cwf_p_pair s a) (cwf_ext_mor (cwf_pair s a)).2
      = a.
  Proof. exact (cwf_ext_mor_pair s a)..2. Qed.

  (** [⟨u · p, q[u]⟩ = u]. *)
  Lemma cwf_pair_ext_mor {Γ Δ : C} {A : Ty Γ} (u : hom Δ (cwf_ext M Γ A))
    : cwf_pair (cwf_ext_mor u).1 (cwf_ext_mor u).2 = u.
  Proof. exact (eissect _ u). Qed.

  (** A substitution into [Γ.A] is [⟨s, a⟩] when its projections are. *)
  Lemma cwf_pair_unique {Γ Δ : C} {A : Ty Γ} (u : hom Δ (cwf_ext M Γ A)) (s : hom Δ Γ)
    (a : Tm (Δ; ty_subst Ty s A)) (e : cwf_ext_mor u = (s; a))
    : u = cwf_pair s a.
  Proof. exact ((eissect _ u)^ @ ap (@equiv_inv _ _ _ (cwf_ext_equiv M Γ A Δ)) e). Qed.

End Extension.
