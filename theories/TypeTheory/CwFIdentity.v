(** Extensional identity types in a category with families. An
    [Iₑₓₜ]-structure gives, for terms [a, a'] of [A] in [Γ], a type
    [I_A(a, a')] stable under substitution and a term [r_{A,a}] of
    [I_A(a, a)], such that a term [c] of [I_A(a, a')] forces [a = a']
    and [c = r_{A,a}]: the pairs [(a', c)] form a contractible type.
    Then the terms of [I_A(a, a')] are the paths [a = a'] (equality
    reflection, and at most one such term), and the reflexivity term is
    stable under substitution.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 24 (page 35); "[a = a'] and [c = r_{A,a}]"
    is the contractibility of the pairs, and the stability of [r] is
    the remark after the definition.

    Contents:
    1. [Iₑₓₜ]-structures
    2. Terms of the identity type are paths
    3. Reflexivity stable under substitution

    Layer: TypeTheory.
    Dependencies: CwF; Categories Category, Functor, Elements;
    Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF.

Section Identity.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** * 1. [Iₑₓₜ]-structures *)

  Record IdStr := {
    id_ty : forall (Γ : C) (A : Ty Γ), Tm (Γ; A) -> Tm (Γ; A) -> Ty Γ ;
    id_refl : forall (Γ : C) (A : Ty Γ) (a : Tm (Γ; A)), Tm (Γ; id_ty Γ A a a) ;
    id_contr : forall (Γ : C) (A : Ty Γ) (a : Tm (Γ; A)),
      Contr {a' : Tm (Γ; A) & Tm (Γ; id_ty Γ A a a')} ;
    id_ty_subst : forall (Γ Δ : C) (s : hom Δ Γ) (A : Ty Γ) (a a' : Tm (Γ; A)),
      ty_subst Ty s (id_ty Γ A a a')
      = id_ty Δ (ty_subst Ty s A) (tm_subst Ty Tm s a) (tm_subst Ty Tm s a') }.

  Context (I : IdStr).

  Local Notation Id := (id_ty I _ _).

  (** [(a', c) = (a, r_{A,a})]. *)
  Lemma id_unique {Γ : C} {A : Ty Γ} {a a' : Tm (Γ; A)} (c : Tm (Γ; Id a a'))
    : ((a'; c) : {x : Tm (Γ; A) & Tm (Γ; Id a x)}) = (a; id_refl I Γ A a).
  Proof. exact (@path_contr _ (id_contr I Γ A a) _ _). Qed.

  (** * 2. Terms of the identity type are paths *)

  (** A path gives a term, by transporting reflexivity. *)
  Definition id_of_path {Γ : C} {A : Ty Γ} {a a' : Tm (Γ; A)} (e : a = a') : Tm (Γ; Id a a')
    := transport (fun x => Tm (Γ; Id a x)) e (id_refl I Γ A a).

  Example id_of_path_idpath {Γ : C} {A : Ty Γ} (a : Tm (Γ; A))
    : id_of_path (idpath a) = id_refl I Γ A a := idpath.

  Global Instance isequiv_id_of_path {Γ : C} {A : Ty Γ} (a a' : Tm (Γ; A))
    : IsEquiv (@id_of_path Γ A a a').
  Proof.
    revert a'. snapply isequiv_from_functor_sigma.
    exact (@isequiv_contr_contr _ _ _ (id_contr I Γ A a) _).
  Qed.

  Definition equiv_id_path {Γ : C} {A : Ty Γ} (a a' : Tm (Γ; A)) : Tm (Γ; Id a a') <~> a = a'
    := (Build_Equiv _ _ (@id_of_path Γ A a a') _)^-1.

  (** Equality reflection. *)
  Definition id_reflect {Γ : C} {A : Ty Γ} {a a' : Tm (Γ; A)} (c : Tm (Γ; Id a a')) : a = a'
    := equiv_id_path a a' c.

  (** At most one term inhabits [I_A(a, a')], the terms forming a set. *)
  Global Instance ishprop_id_tm {Γ : C} {A : Ty Γ} (a a' : Tm (Γ; A))
    : IsHProp (Tm (Γ; Id a a')).
  Proof. exact (istrunc_equiv_istrunc _ (equiv_id_path a a')^-1). Qed.

  (** * 3. Reflexivity stable under substitution *)

  (** [r_{A,a}[s] = r_{A[s],a[s]}], along [I_A(a, a)[s] = I_{A[s]}(a[s], a[s])]. *)
  Lemma id_refl_subst {Γ Δ : C} (s : hom Δ Γ) {A : Ty Γ} (a : Tm (Γ; A))
    : transport (fun B => Tm (Δ; B)) (id_ty_subst I Γ Δ s A a a) (tm_subst Ty Tm s (id_refl I Γ A a))
      = id_refl I Δ (ty_subst Ty s A) (tm_subst Ty Tm s a).
  Proof. apply path_ishprop. Qed.

End Identity.

Arguments id_ty {_ C M} I {Γ} A a a' : rename.
Arguments id_refl {_ C M} I {Γ A} a : rename.
Arguments id_contr {_ C M} I {Γ A} a : rename.
Arguments id_ty_subst {_ C M} I {Γ Δ} s A a a' : rename.
