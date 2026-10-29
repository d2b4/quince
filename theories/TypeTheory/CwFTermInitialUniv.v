(** Initiality of the term model with a universe. Let [M] be a
    category with families whose objects form a set, with a unit type,
    extensional identity types, Π- and Σ-types, a closed base type [o]
    and a universe [Uc] with codes for the unit, Π and Σ
    ([CwFUniverseStr]). The strict morphism [term_cwf_mor_univ] of
    [CwFTermMor] preserves the base, unit, identity, Π- and Σ-types
    ([CwFTermMorUnitId], [CwFTermMorPi], [CwFTermMorSigma] at [true]),
    the universe ([CwFTermMorUniv]) and its codes
    ([CwFTermMorUnivCodes]). Every strict morphism [term_cwf_u true -> M]
    preserving them agrees with it at every class
    ([term_cwf_mor_agree_univ] of [CwFTermUniqueUniv]), so equals it
    ([CwFMorPath]); preserving them is a proposition, so the pairs of a
    morphism and its preservation form a contractible type.

    Original, after Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43), with the universe of Hofmann,
    "Syntax and semantics of dependent types" (1997), section 2.1.6;
    neither states initiality with a universe.

    Contents:
    1. The structures preserved
    2. Initiality

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFUnit, CwFIdentity, CwFPi,
    CwFSigma, CwFUniverse, CwFUniverseCodes, CwFUniverseSigma,
    CwFUniverseStr, CwFTelescope, CwFInterp, CwFMorphism, CwFMorUnitId,
    CwFMorPi, CwFMorSigma, CwFMorUniv, CwFMorUnivCodes, CwFMorPath,
    CwFMorAgree, CwFTermCategory, CwFTermTypes, CwFTermTerms,
    CwFTermModel, CwFTermUnitId, CwFTermLam, CwFTermProj, CwFTermUniv,
    CwFTermUnivCodes, CwFTermMor, CwFTermMorUnitId, CwFTermMorPi,
    CwFTermMorSigma, CwFTermMorUniv, CwFTermMorUnivCodes,
    CwFTermUniqueUniv; Categories Category, Functor; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFUnit CwFIdentity CwFPi CwFSigma
  CwFUniverse CwFUniverseCodes CwFUniverseSigma CwFUniverseStr CwFTelescope CwFInterp CwFMorphism
  CwFMorUnitId CwFMorPi CwFMorSigma CwFMorUniv CwFMorUnivCodes CwFMorPath CwFMorAgree CwFTermCategory
  CwFTermTypes CwFTermTerms CwFTermModel CwFTermUnitId CwFTermLam CwFTermProj CwFTermUniv
  CwFTermUnivCodes CwFTermMor CwFTermMorUnitId CwFTermMorPi CwFTermMorSigma CwFTermMorUniv
  CwFTermMorUnivCodes CwFTermUniqueUniv.

Section InitialUniv.

  Context `{Univalence} {C : PreCategory} {M : CwF C} `{IsHSet (cat_ob C)}
    (U : UnitStr M) (J : IdStr M) (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (Uc : UnivCodesStr U P S).

  Local Notation wU := (fun _ : true = true => (Uc; pdef_pret Uc)).
  Local Notation F := (term_cwf_mor_univ M U J P S ob Uc).
  Local Notation hF := (term_cwf_mor_pres_univ M U J P S ob Uc).

  (** * 1. The structures preserved *)

  (** A strict morphism from the term model with a universe preserving
      the universe and its codes. *)
  Definition PreservesTermUniv (G : CwFMor (term_cwf_u true) M) : Type
    := {hv : PreservesUniv G term_univ_str (ucs_univ Uc)
        & PreservesUnivUnit G hv term_univ_unit (ucs_unit Uc)
          * PreservesUnivPi G hv term_univ_pi (ucs_pi Uc)
          * PreservesUnivSigma G hv term_univ_sigma (ucs_sigma Uc)}.

  (** And the base type, the unit, identity, Π- and Σ-types. *)
  Definition PreservesTermUnivStr (G : CwFMor (term_cwf_u true) M) : Type
    := PreservesBase G (term_cwf_base_u true) ob * PreservesUnit G (term_unit_str_u true) U
       * PreservesId G (term_id_str_u true) J * PreservesPi G (term_pi_str_u true) P
       * PreservesSigma G (term_sigma_str_u true) S * PreservesTermUniv G.

  Definition term_cwf_mor_univ_preserves : PreservesTermUnivStr F
    := (term_cwf_mor_base_u M U J P S ob (pret Uc) true wU,
        term_cwf_mor_unit_u M U J P S ob (pret Uc) true wU,
        term_cwf_mor_id_u M U J P S ob (pret Uc) true wU,
        term_cwf_mor_pi_u M U J P S ob (pret Uc) true wU,
        term_cwf_mor_sigma_u M U J P S ob (pret Uc) true wU,
        (hF; (term_cwf_mor_univ_unit M U J P S ob Uc, term_cwf_mor_univ_pi M U J P S ob Uc,
              term_cwf_mor_univ_sigma M U J P S ob Uc))).

  Example term_cwf_mor_univ_preserves_univ : (snd term_cwf_mor_univ_preserves).1 = hF := idpath.

  (** * 2. Initiality *)

  (** A strict morphism preserving the structures, the universe and its
      codes agrees with [term_cwf_mor_univ] at every class. *)
  Theorem term_cwf_mor_unique_univ (G : CwFMor (term_cwf_u true) M) (h : PreservesTermUnivStr G)
    : (forall X : TCtxU true, cm_fun G X = cm_fun F X)
      * (forall (X : TCtxU true) (A : TTy X), AgreeTy G F A)
      * (forall (Y X : TCtxU true) (s : TSub Y X), AgreeSub G F s)
      * (forall (X : TCtxU true) (A : TTy X) (t : TTm X A),
           AgreeTot G F ((A; t) : total_tm_ob (term_cwf_u true) X)).
  Proof.
    destruct h as [[[[[hb hu] hi] hp] hs] [hv [[hcu hcp] hcs]]].
    destruct term_cwf_mor_univ_preserves as [[[[[fb fu] fi] fp] fs] [fv [[fcu fcp] fcs]]].
    exact (term_cwf_mor_agree_univ U J P S ob Uc G F hb fb hu fu hi fi hp fp hs fs hv fv hcu fcu
             hcp fcp hcs fcs).
  Qed.

  (** It is [term_cwf_mor_univ]. *)
  Theorem term_cwf_mor_univ_path (G : CwFMor (term_cwf_u true) M) (h : PreservesTermUnivStr G)
    : G = F.
  Proof.
    destruct (term_cwf_mor_unique_univ G h) as [[[hX hA] hsub] hz].
    exact (path_cwfmor G F hX hA hsub (fun X z => hz X z.1 z.2)).
  Qed.

  (** The syntax with a universe is initial. *)
  Theorem term_cwf_univ_initial
    : Contr {G : CwFMor (term_cwf_u true) M & PreservesTermUnivStr G}.
  Proof.
    apply (Build_Contr _ (F; term_cwf_mor_univ_preserves)). intros [G h].
    apply path_sigma_hprop. exact (term_cwf_mor_univ_path G h)^.
  Qed.

End InitialUniv.
