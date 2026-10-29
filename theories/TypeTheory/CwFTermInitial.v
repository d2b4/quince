(** Initiality of the term model, up to agreement. Over a category with
    families [M] whose objects form a set, with a unit type, extensional
    identity types, Π- and Σ-types and a closed base type [o], every
    strict morphism [term_cwf -> M] that preserves these structures
    agrees with [term_cwf_mor] of [CwFTermMor] at every class of
    contexts, types, substitutions and terms: [term_cwf_mor] preserves
    them ([CwFTermMorUnitId], [CwFTermMorPi], [CwFTermMorSigma]), and
    two such morphisms agree by [CwFTermUnique].

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43): the term model is initial among
    small cwfs with the structures. Here a morphism is unique up to
    agreement on every class; [CwFTermContr] makes the agreement a path
    of strict morphisms.

    Contents:
    1. Initiality up to agreement

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFUnit, CwFIdentity, CwFPi,
    CwFSigma, CwFMorphism, CwFMorUnitId, CwFMorPi, CwFMorSigma,
    CwFTermCategory, CwFTermTypes, CwFTermTerms, CwFTermModel,
    CwFTermUnitId, CwFTermLam, CwFTermProj, CwFTermMor,
    CwFTermMorUnitId, CwFTermMorPi, CwFTermMorSigma, CwFMorAgree,
    CwFTermUnique, CwFTermAgreeUniv; Categories Category, Functor; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFUnit CwFIdentity CwFPi CwFSigma
  CwFMorphism CwFMorUnitId CwFMorPi CwFMorSigma CwFTermCategory CwFTermTypes CwFTermTerms
  CwFTermModel CwFTermUnitId CwFTermLam CwFTermProj CwFTermMor CwFTermMorUnitId CwFTermMorPi
  CwFTermMorSigma CwFMorAgree CwFTermUnique CwFTermAgreeUniv.

Section Initial.

  Context `{Univalence} {C : PreCategory} {M : CwF C} `{IsHSet (cat_ob C)}
    (U : UnitStr M) (J : IdStr M) (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (G : CwFMor term_cwf M) (hb : PreservesBase G term_cwf_base ob)
    (hu : PreservesUnit G term_unit_str U) (hi : PreservesId G term_id_str J)
    (hp : PreservesPi G term_pi_str P) (hs : PreservesSigma G term_sigma_str S).

  Local Notation F := (term_cwf_mor M U J P S ob).

  (** * 1. Initiality up to agreement *)

  (** A strict morphism from the term model that preserves the
      structures agrees with [term_cwf_mor] at every class. *)
  Theorem term_cwf_mor_unique
    : (forall X : TCtx, cm_fun G X = cm_fun F X)
      * (forall (X : TCtx) (A : TTy X), AgreeTy G F A)
      * (forall (Y X : TCtx) (s : TSub Y X), AgreeSub G F s)
      * (forall (X : TCtx) (A : TTy X) (t : TTm X A),
           AgreeTot G F ((A; t) : total_tm_ob term_cwf X)).
  Proof.
    exact (term_cwf_mor_agree U J P S ob G F hb (term_cwf_mor_base M U J P S ob) hu
             (term_cwf_mor_unit M U J P S ob) hi (term_cwf_mor_id M U J P S ob) hp
             (term_cwf_mor_pi M U J P S ob) hs (term_cwf_mor_sigma M U J P S ob)
             (agree_univ_at_false G F)).
  Qed.

End Initial.
