(** Uniqueness of the morphism out of the term model with a universe.
    Let [M] be a category with families whose objects form a set, with
    a unit type, extensional identity types, Π- and Σ-types, a closed
    base type [o] and a universe [Uc] with codes for the unit, Π and Σ
    ([CwFUniverseStr]). Two strict morphisms [term_cwf_u true -> M]
    that preserve the structures, the universe and its codes agree at
    every class of contexts, types, substitutions and terms, in the
    sense of [CwFMorAgree]: [term_cwf_mor_agree] of [CwFTermUnique] at
    [true], with the closure [agree_univ_at] of [CwFTermAgreeUniv].

    Original, after Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43), with the universe of Hofmann,
    "Syntax and semantics of dependent types" (1997), section 2.1.6;
    neither states initiality with a universe.

    Contents:
    1. Uniqueness at true

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFUnit, CwFIdentity, CwFPi,
    CwFSigma, CwFUniverse, CwFUniverseCodes, CwFUniverseSigma,
    CwFUniverseStr, CwFMorphism, CwFMorUnitId, CwFMorPi, CwFMorSigma,
    CwFMorUniv, CwFMorUnivCodes, CwFCalculus, CwFTermCategory,
    CwFTermTypes, CwFTermTerms, CwFTermModel, CwFTermUnitId, CwFTermLam,
    CwFTermProj, CwFTermUniv, CwFTermUnivCodes, CwFMorAgree,
    CwFTermAgreeUniv, CwFTermUnique; Categories Category, Functor; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFUnit CwFIdentity CwFPi CwFSigma
  CwFUniverse CwFUniverseCodes CwFUniverseSigma CwFUniverseStr CwFMorphism CwFMorUnitId CwFMorPi
  CwFMorSigma CwFMorUniv CwFMorUnivCodes CwFCalculus CwFTermCategory CwFTermTypes CwFTermTerms
  CwFTermModel CwFTermUnitId CwFTermLam CwFTermProj CwFTermUniv CwFTermUnivCodes CwFMorAgree
  CwFTermAgreeUniv CwFTermUnique.

(** * 1. Uniqueness at true *)

Section UniqueUniv.

  Context `{Univalence} {C : PreCategory} {M : CwF C} `{IsHSet (cat_ob C)}
    (U : UnitStr M) (J : IdStr M) (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (Uc : UnivCodesStr U P S) (G1 G2 : CwFMor (term_cwf_u true) M)
    (hb1 : PreservesBase G1 (term_cwf_base_u true) ob)
    (hb2 : PreservesBase G2 (term_cwf_base_u true) ob)
    (hu1 : PreservesUnit G1 (term_unit_str_u true) U)
    (hu2 : PreservesUnit G2 (term_unit_str_u true) U)
    (hi1 : PreservesId G1 (term_id_str_u true) J) (hi2 : PreservesId G2 (term_id_str_u true) J)
    (hp1 : PreservesPi G1 (term_pi_str_u true) P) (hp2 : PreservesPi G2 (term_pi_str_u true) P)
    (hs1 : PreservesSigma G1 (term_sigma_str_u true) S)
    (hs2 : PreservesSigma G2 (term_sigma_str_u true) S)
    (hv1 : PreservesUniv G1 term_univ_str (ucs_univ Uc))
    (hv2 : PreservesUniv G2 term_univ_str (ucs_univ Uc))
    (hcu1 : PreservesUnivUnit G1 hv1 term_univ_unit (ucs_unit Uc))
    (hcu2 : PreservesUnivUnit G2 hv2 term_univ_unit (ucs_unit Uc))
    (hcp1 : PreservesUnivPi G1 hv1 term_univ_pi (ucs_pi Uc))
    (hcp2 : PreservesUnivPi G2 hv2 term_univ_pi (ucs_pi Uc))
    (hcs1 : PreservesUnivSigma G1 hv1 term_univ_sigma (ucs_sigma Uc))
    (hcs2 : PreservesUnivSigma G2 hv2 term_univ_sigma (ucs_sigma Uc)).

  (** The two morphisms agree at every class of the term model with a
      universe. *)
  Theorem term_cwf_mor_agree_univ
    : (forall X : TCtxU true, cm_fun G1 X = cm_fun G2 X)
      * (forall (X : TCtxU true) (A : TTy X), AgreeTy G1 G2 A)
      * (forall (Y X : TCtxU true) (s : TSub Y X), AgreeSub G1 G2 s)
      * (forall (X : TCtxU true) (A : TTy X) (t : TTm X A),
           AgreeTot G1 G2 ((A; t) : total_tm_ob (term_cwf_u true) X)).
  Proof.
    exact (term_cwf_mor_agree U J P S ob G1 G2 hb1 hb2 hu1 hu2 hi1 hi2 hp1 hp2 hs1 hs2
             (fun _ => agree_univ_at G1 G2 hv1 hv2 hcu1 hcu2 hcp1 hcp2 hcs1 hcs2)).
  Qed.

  (** The morphisms agree at the class of [1 · U]. *)
  Example term_cwf_mor_agree_univ_one_univ
    : cm_fun G1 (tctx_cl (rc_ext rc_one rt_univ) (ce_ext ce_one (te_univ idpath ce_one)))
      = cm_fun G2 (tctx_cl (rc_ext rc_one rt_univ) (ce_ext ce_one (te_univ idpath ce_one)))
    := fst (fst (fst term_cwf_mor_agree_univ)) _.

End UniqueUniv.
