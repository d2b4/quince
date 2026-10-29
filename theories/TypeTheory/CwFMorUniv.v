(** Strict morphisms preserving a Tarski universe. A strict morphism
    [F] of categories with families preserves universes [(U, El)] and
    [(U', El')] when [F U = U'] in every context and [F (El a)] is
    [El'] of [F a], the code carried along the first path
    ([PreservesUniv]). Preservation is a proposition, and the identity
    morphism preserves every universe.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), section 2.1.6, pages 12-13, for the universe, rules
    U-F and El-F, and Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, pages 35-36, where a strict cwf-morphism preserves a
    structure when it maps the source's components to the target's on
    the nose. Neither source states this preservation for universes.

    Contents:
    1. Preserving a universe

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverse, CwFMorphism; Categories Category,
    Functor, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUniverse CwFMorphism.

(** * 1. Preserving a universe *)

Section Preserves.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (F : CwFMor M N).

  Record PreservesUniv (V : UnivStr M) (V' : UnivStr N) := {
    pres_univ_ty : forall Γ : C, cm_ty F (univ_ty V Γ) = univ_ty V' (cm_fun F Γ) ;
    pres_univ_el : forall (Γ : C) (a : cwf_tm M (Γ; univ_ty V Γ)),
      cm_ty F (univ_el V a)
      = univ_el V' (transport (fun B => cwf_tm N (cm_fun F Γ; B)) (pres_univ_ty Γ) (cm_tm F a)) }.

  Definition issig_preserves_univ (V : UnivStr M) (V' : UnivStr N)
    : _ <~> PreservesUniv V V'
    := ltac:(issig).

  Example issig_preserves_univ_eta (V : UnivStr M) (V' : UnivStr N) (h : PreservesUniv V V')
    : issig_preserves_univ V V' (pres_univ_ty _ _ h; pres_univ_el _ _ h) = h := idpath.

  Global Instance ishprop_preserves_univ (V : UnivStr M) (V' : UnivStr N)
    : IsHProp (PreservesUniv V V').
  Proof. exact (istrunc_equiv_istrunc _ (issig_preserves_univ V V')). Qed.

End Preserves.

Example cwfmor_id_preserves_univ `{Funext} {C : PreCategory} (M : CwF C) (V : UnivStr M)
  : PreservesUniv (cwfmor_id M) V V
  := Build_PreservesUniv (cwfmor_id M) V V (fun Γ => idpath) (fun Γ a => idpath).
