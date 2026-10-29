(** Initiality of the term model. Over a category with families [M]
    whose objects form a set, with a unit type, extensional identity
    types, Π- and Σ-types and a closed base type [o], the strict
    morphisms [term_cwf -> M] that preserve these structures form a
    contractible type, centred at [term_cwf_mor] of [CwFTermMor]: each
    agrees with [term_cwf_mor] at every class ([CwFTermInitial]), so
    equals it ([CwFMorPath]), and preserving the structures is a
    proposition.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43): the term model is initial among
    small cwfs with the structures and strict cwf-morphisms preserving
    them.

    Contents:
    1. The structures preserved
    2. Initiality

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFUnit, CwFIdentity, CwFPi,
    CwFSigma, CwFMorphism, CwFMorUnitId, CwFMorPi, CwFMorSigma,
    CwFTermCategory, CwFTermTypes, CwFTermTerms, CwFTermModel,
    CwFTermUnitId, CwFTermLam, CwFTermProj, CwFTermMor,
    CwFTermMorUnitId, CwFTermMorPi, CwFTermMorSigma, CwFTermInitial,
    CwFMorPath; Categories Category, Functor; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFUnit CwFIdentity CwFPi CwFSigma
  CwFMorphism CwFMorUnitId CwFMorPi CwFMorSigma CwFTermCategory CwFTermTypes CwFTermTerms
  CwFTermModel CwFTermUnitId CwFTermLam CwFTermProj CwFTermMor CwFTermMorUnitId CwFTermMorPi
  CwFTermMorSigma CwFTermInitial CwFMorPath.

Section Contr.

  Context `{Univalence} {C : PreCategory} {M : CwF C} `{IsHSet (cat_ob C)}
    (U : UnitStr M) (J : IdStr M) (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M)).

  Local Notation F := (term_cwf_mor M U J P S ob).

  (** * 1. The structures preserved *)

  (** A strict morphism from the term model preserving the base type,
      the unit, identity, Π- and Σ-types. *)
  Definition PreservesTermStr (G : CwFMor term_cwf M) : Type
    := PreservesBase G term_cwf_base ob * PreservesUnit G term_unit_str U
       * PreservesId G term_id_str J * PreservesPi G term_pi_str P
       * PreservesSigma G term_sigma_str S.

  Definition term_cwf_mor_preserves : PreservesTermStr F
    := (term_cwf_mor_base M U J P S ob, term_cwf_mor_unit M U J P S ob,
        term_cwf_mor_id M U J P S ob, term_cwf_mor_pi M U J P S ob,
        term_cwf_mor_sigma M U J P S ob).

  Example term_cwf_mor_preserves_base
    : fst (fst (fst (fst term_cwf_mor_preserves))) = term_cwf_mor_base M U J P S ob
    := idpath.

  (** * 2. Initiality *)

  (** Every strict morphism preserving the structures is [term_cwf_mor]. *)
  Theorem term_cwf_mor_path (G : CwFMor term_cwf M) (h : PreservesTermStr G) : G = F.
  Proof.
    destruct h as [[[[hb hu] hi] hp] hs].
    destruct (term_cwf_mor_unique U J P S ob G hb hu hi hp hs) as [[[hX hA] hsub] hz].
    exact (path_cwfmor G F hX hA hsub (fun X z => hz X z.1 z.2)).
  Qed.

  (** The syntax is initial. *)
  Theorem term_cwf_initial : Contr {G : CwFMor term_cwf M & PreservesTermStr G}.
  Proof.
    apply (Build_Contr _ (F; term_cwf_mor_preserves)). intros [G h].
    apply path_sigma_hprop. exact (term_cwf_mor_path G h)^.
  Qed.

End Contr.
