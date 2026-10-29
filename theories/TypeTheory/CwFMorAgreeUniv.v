(** Agreement of two strict morphisms at a universe. For [G1 G2 :
    CwFMor M0 M] into a cwf whose objects form a set, both preserving
    universes [(U₀, El₀)] and [(U, El)] ([CwFMorUniv]), the universe
    [U₀] agrees in every context, and [El₀ a] agrees when the code [a]
    does, in the sense of [CwFMorAgree].

    Original, toward the uniqueness half of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 10 (page 43), with
    the universe of Hofmann, "Syntax and semantics of dependent types"
    (1997), section 2.1.6, which that theorem does not cover; as
    [CwFMorAgreeUnitId] does for the unit and identity types.

    Contents:
    1. Along paths of contexts
    2. Two morphisms

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFTransport, CwFUniverse,
    CwFMorphism, CwFMorSigma, CwFMorAgree, CwFMorUniv; Categories
    Category, Functor, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFTransport CwFUniverse CwFMorphism
  CwFMorSigma CwFMorAgree CwFMorUniv.

(** * 1. Along paths of contexts *)

Section Transport.

  Context `{Funext} {C : PreCategory} (M : CwF C) (V : UnivStr M).

  Lemma transport_univ_ty {Z Z' : C} (e : Z = Z')
    : transport (fun W => cwf_ty M W) e (univ_ty V Z) = univ_ty V Z'.
  Proof. destruct e. reflexivity. Qed.

  (** [El] of a code moves with the code. *)
  Lemma transport_univ_el {Z Z' : C} (e : Z = Z') (a : cwf_tm M (Z; univ_ty V Z))
    (a' : cwf_tm M (Z'; univ_ty V Z'))
    (ha : transport (fun W => total_tm_ob M W) e (univ_ty V Z; a) = (univ_ty V Z'; a'))
    : transport (fun W => cwf_ty M W) e (univ_el V a) = univ_el V a'.
  Proof.
    destruct e. cbn in ha |- *. apply (ap (univ_el V)).
    exact (ap (fun r => transport (fun B => cwf_tm M (Z; B)) r a) (path_ishprop idpath ha..1)
           @ ha..2).
  Qed.

End Transport.

(** * 2. Two morphisms *)

Section Agree.

  Context `{Funext} {C0 C : PreCategory} {M0 : CwF C0} {M : CwF C} `{IsHSet (cat_ob C)}
    (G1 G2 : CwFMor M0 M) {V0 : UnivStr M0} {V : UnivStr M}
    (hv1 : PreservesUniv G1 V0 V) (hv2 : PreservesUniv G2 V0 V).

  Lemma agree_univ_ty (X : C0) : AgreeTy G1 G2 (univ_ty V0 X).
  Proof.
    intro e.
    exact (ap _ (pres_univ_ty _ _ _ hv1 X) @ transport_univ_ty M V e
           @ (pres_univ_ty _ _ _ hv2 X)^).
  Qed.

  Lemma agree_univ_el {X : C0} {a : cwf_tm M0 (X; univ_ty V0 X)}
    (ha : AgreeTot G1 G2 ((univ_ty V0 X; a) : total_tm_ob M0 X))
    : AgreeTy G1 G2 (univ_el V0 a).
  Proof.
    intro e. refine (ap _ (pres_univ_el _ _ _ hv1 X a) @ _ @ (pres_univ_el _ _ _ hv2 X a)^).
    apply transport_univ_el.
    exact (ap _ (total_transport_fwd M _ _) @ ha e @ (total_transport_fwd M _ _)^).
  Qed.

End Agree.
