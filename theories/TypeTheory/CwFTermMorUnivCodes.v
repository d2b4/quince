(** The interpretation of the term model with a universe preserves the
    codes of Π and Σ. Over a category with families [M] with a unit
    type, extensional identity types, Π- and Σ-types, a closed base type
    and a universe with codes [U], the strict morphism
    [term_cwf_mor_univ U] of [CwFTermMor], with its preservation of the
    universe [term_cwf_mor_pres_univ] of [CwFTermMorUniv], sends the
    term model's codes [tcpi] and [tcsig] of [CwFTermUnivCodes] to [U]'s
    ([term_cwf_mor_univ_pi], [term_cwf_mor_univ_sigma]), in the sense of
    [CwFMorUnivCodes]. The code [b] over [Γ.El t] is the value at the
    telescope of [Γ.El t], which [int_tctx_ext_u] and
    [term_cwf_mor_univ_el] carry to the telescope extended by [El] of
    the code of [t]; along objects, that path is [cm_code_ext_path]
    ([ap_sobj_code_ext]).

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43), as [CwFTermMorPi] does for Π,
    with the codes of Hofmann, "Syntax and semantics of dependent types"
    (1997), section 2.1.6, page 13.

    Contents:
    1. Codes along a path of telescopes
    2. The codes of Π and Σ

    Layer: TypeTheory.
    Dependencies: CwF, CwFUnit, CwFIdentity, CwFPi, CwFSigma,
    CwFUniverse, CwFUniverseCodes, CwFUniverseSigma, CwFUniverseStr,
    CwFCalculus, CwFTelescope, CwFInterp, CwFValueUniv, CwFMorphism,
    CwFMorUniv, CwFMorUnivCodes, CwFTermClasses, CwFTermCategory,
    CwFTermTypes, CwFTermTerms, CwFTermModel, CwFTermUniv,
    CwFTermUnivCodes, CwFTermInterp, CwFTermInterpLaws, CwFTermMor,
    CwFTermMorUniv; Categories Category, Functor, Elements; HoTT Basics,
    Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUnit CwFIdentity CwFPi CwFSigma CwFUniverse
  CwFUniverseCodes CwFUniverseSigma CwFUniverseStr CwFCalculus CwFTelescope CwFInterp
  CwFValueUniv CwFMorphism CwFMorUniv CwFMorUnivCodes CwFTermClasses CwFTermCategory
  CwFTermTypes CwFTermTerms CwFTermModel CwFTermUniv CwFTermUnivCodes CwFTermInterp
  CwFTermInterpLaws CwFTermMor CwFTermMorUniv.

Section TermMorUnivCodes.

  Context `{Univalence} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M)) (U : UnivCodesStr N1 P S).

  Local Notation Tm := (cwf_tm M).
  Local Notation wU := (fun _ : true = true => (U; pdef_pret U)).
  Local Notation iM := (int_tm_u M N1 I P S ob (pret U)).
  Local Notation int_tctx := (int_tctx_u M N1 I P S ob (pret U) true wU).
  Local Notation int_tctx_ext := (int_tctx_ext_u M N1 I P S ob (pret U) true wU).
  Local Notation F := (term_cwf_mor_univ M N1 I P S ob U).
  Local Notation h := (term_cwf_mor_pres_univ M N1 I P S ob U).
  Local Notation code := (int_tcode M N1 I P S ob U).
  Local Notation pdef_code := (pdef_int_tcode M N1 I P S ob U).
  Local Notation El := (univ_el (ucs_univ U)).
  Local Notation UTm Δ := (Tm (Δ; univ_ty (ucs_univ U) Δ)).

  (** * 1. Codes along a path of telescopes *)

  (** A value of a code moves along a path of telescopes, by
      [transport] along the path of objects. *)
  Lemma transport_pdef_code {t t' : SCtx M} (p : t = t') {a : RTm} {y : UTm (sobj t)}
    (d : PDef (iM a t) (univ_ty (ucs_univ U) (sobj t); y))
    : PDef (iM a t') (univ_ty (ucs_univ U) (sobj t'); transport (fun Δ => UTm Δ) (ap sobj p) y).
  Proof. destruct p. exact d. Qed.

  (** The telescope of [Γ.El t] is that of [Γ] extended by [El] of the
      code of [t]. *)
  Definition int_tctx_el {X : TCtxU true} (t : TTm X (tuniv X))
    : int_tctx (text X (tel t)) = sext (int_tctx X) (El (code t))
    := int_tctx_ext X (tel t) @ ap (sext (int_tctx X)) (term_cwf_mor_univ_el M N1 I P S ob U t).

  (** At the unit code. *)
  Example int_tctx_el_cunit (X : TCtxU true)
    : int_tctx_el (tcunit X)
      = int_tctx_ext X (tel (tcunit X))
        @ ap (sext (int_tctx X)) (term_cwf_mor_univ_el M N1 I P S ob U (tcunit X))
    := idpath.

  (** Along objects, it is the path of [cm_code_ext]. *)
  Lemma ap_sobj_code_ext {X : TCtxU true} (t : TTm X (tuniv X))
    : ap sobj (int_tctx_el t) = cm_code_ext_path F h X t.
  Proof.
    unfold int_tctx_el, cm_code_ext_path. refine (ap_pp _ _ _ @ ap _ _).
    exact (ap_compose (sext (int_tctx X)) sobj _)^.
  Qed.

  (** The code of [b] over [Γ.El t], moved there, is its value. *)
  Lemma pdef_code_ext {X : TCtxU true} {t : TTm X (tuniv X)} {b : TTm (text X (tel t)) (tuniv _)}
    {Γ : RCtx} {a b0 : RTm} (m : CIn X Γ) (ma : PIn t a) (mb : PIn b b0)
    : PDef (iM b0 (sext (int_tctx X) (El (code t))))
        (univ_ty (ucs_univ U) (sobj (sext (int_tctx X) (El (code t)))); cm_code_ext F h b).
  Proof.
    refine (transport (fun y => PDef (iM b0 _) (_; y)) _
              (transport_pdef_code (int_tctx_el t) (pdef_code (cin_text m (pin_tel ma)) mb))).
    exact (ap (fun e => transport (fun Δ => UTm Δ) e (code b)) (ap_sobj_code_ext t)).
  Qed.

  (** * 2. The codes of Π and Σ *)

  (** The class of [Π̂(t, b)] goes to the Π code, by the value of
      [rm_cpi]. *)
  Lemma term_cwf_mor_univ_pi
    : PreservesUnivPi F h (term_univ_pi) (ucs_pi U).
  Proof.
    intros X t b. pose proof (pin_exists _ X) as w. pose proof (pin_exists _ t) as wt.
    pose proof (pin_exists _ b) as wb. strip_truncations.
    destruct w as [Γ m], wt as [a ma], wb as [b0 mb].
    exact (path_pair_hset (pdef_unique (pdef_code m (pin_tcpi ma mb))
             (pdef_tm_cpi M N1 I P S ob (pret U) U (pdef_pret U) a b0 (pdef_code m ma)
                (pdef_code_ext m ma mb)))).
  Qed.

  (** The class of [Σ̂(t, b)] goes to the Σ code, by the value of
      [rm_csig]. *)
  Lemma term_cwf_mor_univ_sigma
    : PreservesUnivSigma F h (term_univ_sigma) (ucs_sigma U).
  Proof.
    intros X t b. pose proof (pin_exists _ X) as w. pose proof (pin_exists _ t) as wt.
    pose proof (pin_exists _ b) as wb. strip_truncations.
    destruct w as [Γ m], wt as [a ma], wb as [b0 mb].
    exact (path_pair_hset (pdef_unique (pdef_code m (pin_tcsig ma mb))
             (pdef_tm_csig M N1 I P S ob (pret U) U (pdef_pret U) a b0 (pdef_code m ma)
                (pdef_code_ext m ma mb)))).
  Qed.

End TermMorUnivCodes.
