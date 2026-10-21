(** The families model of dependent type theory over a universe of
    sets. Given a set [U] of codes and their decoding [El : U -> Set],
    contexts are sets and substitutions functions; a type in [Γ] is a
    family [A : Γ -> U], substituted by precomposition; a term of [A] is
    a dependent function [a : forall γ, El (A γ)]; the empty context is
    the unit set; and [Γ.A] is the dependent sum [{γ : Γ & El (A γ)}],
    with [p] the first projection and [q] the second. Substitution
    extension is pairing, [⟨s, a⟩ δ = (s δ, a δ)]. The universe is
    needed because the families [Γ -> Set] do not form a set.

    Original, following Castellan, Clairambault and Dybjer,
    "Categories with families: unityped, simply typed, dependently
    typed", arXiv 1904.00827v2, section 2.2 (pages 6-7), the standard
    model in sets, here relative to a universe [(U, El)] in sets.

    Contents:
    1. Types and terms
    2. The category with families
    3. Computations

    Layer: TypeTheory.
    Dependencies: CwF; Categories Category, Functor, Terminal,
    Elements; Hierarchy Operations, Notations; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Terminal Elements.
From Quince.TypeTheory Require Import CwF.

Section Families.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  (** * 1. Types and terms *)

  Definition fam_ty : Functor (opposite hset_precategory) hset_precategory.
  Proof.
    srefine (Build_Functor (opposite hset_precategory) hset_precategory
               (fun Γ : HSet => Build_HSet (Γ -> U)) (fun Γ Δ (s : Δ -> Γ) A => A o s) _ _).
    - intro Γ. reflexivity.
    - intros Γ Δ Θ s u. reflexivity.
  Defined. (* data: types are substituted by precomposition *)

  Definition fam_tm_fmor {a b : elements fam_ty} (f : hom a b)
    : (forall γ : a.1, El (a.2 γ)) -> forall δ : b.1, El (b.2 δ)
    := fun x δ => transport (fun B : b.1 -> U => El (B δ)) f.2 (x (f.1 δ)).

  Definition fam_tm : Functor (elements fam_ty) hset_precategory.
  Proof.
    srefine (Build_Functor (elements fam_ty) hset_precategory
               (fun a => Build_HSet (forall γ : a.1, El (a.2 γ))) (@fam_tm_fmor) _ _).
    - intros [Γ A]. reflexivity.
    - intros [Γ A] [Δ B] [Θ K] [s e] [u e']. cbn in s, u, e, e'.
      destruct e, e'. reflexivity.
  Defined. (* data: terms are substituted by precomposition *)

  (** * 2. The category with families *)

  Definition fam_ext (Γ : HSet) (A : Γ -> U) : HSet := Build_HSet {γ : Γ & El (A γ)}.

  Definition fam_pair_inv {Γ Δ : HSet} {A : Γ -> U}
    (sa : {s : Δ -> Γ & forall δ, El (A (s δ))}) : Δ -> fam_ext Γ A
    := fun δ => (sa.1 δ; sa.2 δ).

  Lemma isequiv_fam_ext_map (Γ : HSet) (A : Γ -> U) (Δ : HSet)
    : IsEquiv (cwf_ext_map fam_ty fam_tm (A := A) (pr1 : fam_ext Γ A -> Γ) (fun x => x.2) Δ).
  Proof.
    snapply (isequiv_adjointify _ fam_pair_inv).
    - intros [s a]. reflexivity.
    - intro u. reflexivity.
  Defined. (* computes: substitution extension is its inverse, fam_pair *)

  Definition fam_cwf : CwF hset_precategory
    := Build_CwF _ hset_precategory fam_ty fam_tm unit_hset isterminal_unit fam_ext
         (fun Γ A => pr1) (fun Γ A x => x.2) isequiv_fam_ext_map.

  (** * 3. Computations *)

  Example fam_ty_subst {Γ Δ : HSet} (s : Δ -> Γ) (A : Γ -> U)
    : ty_subst (cwf_ty fam_cwf) s A = A o s := idpath.

  Example fam_tm_subst {Γ Δ : HSet} (s : Δ -> Γ) (A : Γ -> U) (a : forall γ, El (A γ)) (δ : Δ)
    : tm_subst (cwf_ty fam_cwf) (cwf_tm fam_cwf) s (A := A) a δ = a (s δ) := idpath.

  Example fam_ext_mor {Γ Δ : HSet} (A : Γ -> U) (u : Δ -> fam_ext Γ A)
    : cwf_ext_mor fam_cwf u = (fun δ => (u δ).1; fun δ => (u δ).2) := idpath.

  (** Substitution extension is pairing. *)
  Example fam_pair {Γ Δ : HSet} (A : Γ -> U) (s : Δ -> Γ) (a : forall δ, El (A (s δ))) (δ : Δ)
    : cwf_pair fam_cwf (A := A) s a δ = (s δ; a δ) := idpath.

  Example fam_bang (Γ : HSet) (γ : Γ) : cwf_bang fam_cwf Γ γ = tt := idpath.

End Families.

(** Over the codes [Bool] for [nat] and [Unit], extending the empty
    context by the family constantly [nat] and pairing with [3]. *)
Example fam_pair_nat `{Funext}
  : (cwf_pair (fam_cwf (Build_HSet Bool) (fun b => if b then Build_HSet nat else unit_hset))
       (Γ := unit_hset) (Δ := unit_hset) (A := fun _ => true) idmap (fun _ => 3%nat) tt).2 = 3%nat
  := idpath.
