(** The interpretation of the term model with a universe preserves the
    universe and the code of the unit type. Over a category with
    families [M] with a unit type, extensional identity types, Π- and
    Σ-types, a closed base type and a universe with codes [U], the strict
    morphism [term_cwf_mor_univ U] of [CwFTermMor] sends the term
    model's universe [term_univ_str] of [CwFTermUniv] to that of [U]
    ([term_cwf_mor_pres_univ], in the sense of [CwFMorUniv]) and the
    code of the unit type to [U]'s ([term_cwf_mor_univ_unit], in the
    sense of [CwFMorUnivCodes]). Each is the value of the partial
    interpretation at a member of the class, compared with the values of
    [CwFValueUniv].

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43), as [CwFTermMorUnitId] does for
    the unit type, with the universe of Hofmann, "Syntax and semantics
    of dependent types" (1997), section 2.1.6, pages 12-13.

    Contents:
    1. The universe
    2. Decoding
    3. The code of the unit type

    Layer: TypeTheory.
    Dependencies: CwF, CwFUnit, CwFIdentity, CwFPi, CwFSigma,
    CwFUniverse, CwFUniverseStr, CwFCalculus, CwFTelescope, CwFInterp,
    CwFValueUniv, CwFMorphism, CwFMorUniv, CwFMorUnivCodes,
    CwFTermClasses, CwFTermCategory, CwFTermTypes, CwFTermTerms, CwFTermModel,
    CwFTermUniv, CwFTermInterp, CwFTermInterpSub, CwFTermMor;
    Categories Category, Functor, Elements; HoTT Basics, Types,
    Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUnit CwFIdentity CwFPi CwFSigma CwFUniverse
  CwFUniverseStr CwFCalculus CwFTelescope CwFInterp CwFValueUniv CwFMorphism CwFMorUniv
  CwFMorUnivCodes CwFTermClasses CwFTermCategory CwFTermTypes CwFTermTerms CwFTermModel CwFTermUniv
  CwFTermInterp CwFTermInterpSub CwFTermMor.

Section TermMorUniv.

  Context `{Univalence} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M)) (U : UnivCodesStr N1 P S).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation wU := (fun _ : true = true => (U; pdef_pret U)).
  Local Notation iM := (int_tm_u M N1 I P S ob (pret U)).
  Local Notation int_tctx := (int_tctx_u M N1 I P S ob (pret U) true wU).
  Local Notation int_tty := (int_tty_u M N1 I P S ob (pret U) true wU).
  Local Notation pdef_int_tty := (pdef_int_tty_u M N1 I P S ob (pret U) true wU).
  Local Notation int_ttm := (int_ttm_u M N1 I P S ob (pret U) true wU).
  Local Notation pdef_int_ttm := (pdef_int_ttm_u M N1 I P S ob (pret U) true wU).
  Local Notation F := (term_cwf_mor_univ M N1 I P S ob U).
  Local Notation UTy X := (univ_ty (ucs_univ U) (sobj (int_tctx X))).

  (** * 1. The universe *)

  (** The class of [U] goes to [U], by the value of [rt_univ]. *)
  Lemma term_cwf_mor_univ_ty (X : TCtxU true) : int_tty (tuniv X) = UTy X.
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    exact (pdef_unique (pdef_int_tty m (pin_tuniv X))
             (pdef_ty_univ M N1 I P S ob (pret U) U (pdef_pret U) _)).
  Qed.

  (** A code [t] goes to the code of [U] it is moved to along that path. *)
  Definition int_tcode {X : TCtxU true} (t : TTm X (tuniv X)) : Tm (sobj (int_tctx X); UTy X)
    := transport (fun B => Tm (sobj (int_tctx X); B)) (term_cwf_mor_univ_ty X) (int_ttm t).

  (** That code is the value at every member of [t]. *)
  Lemma pdef_int_tcode {X : TCtxU true} {t : TTm X (tuniv X)} {Γ : RCtx} {a : RTm}
    (m : CIn X Γ) (mt : PIn t a)
    : PDef (iM a (int_tctx X)) (UTy X; int_tcode t).
  Proof.
    exact (transport (fun z => PDef (iM a (int_tctx X)) z)
             (path_sigma' _ (term_cwf_mor_univ_ty X) idpath) (pdef_int_ttm m (pin_tuniv X) mt)).
  Qed.

  (** * 2. Decoding *)

  (** The class of [El t] goes to [El] of the code of [t], by the value
      of [rt_el]. *)
  Lemma term_cwf_mor_univ_el {X : TCtxU true} (t : TTm X (tuniv X))
    : int_tty (tel t) = univ_el (ucs_univ U) (int_tcode t).
  Proof.
    pose proof (ttm_rep t) as w. strip_truncations. destruct w as [Γ [B [a [[[m _] mt] _]]]].
    exact (pdef_unique (pdef_int_tty m (pin_tel mt))
             (pdef_ty_el M N1 I P S ob (pret U) U (pdef_pret U) a (pdef_int_tcode m mt))).
  Qed.

  Definition term_cwf_mor_pres_univ : PreservesUniv F term_univ_str (ucs_univ U)
    := Build_PreservesUniv F term_univ_str (ucs_univ U) term_cwf_mor_univ_ty
         (fun X t => term_cwf_mor_univ_el t).

  (** Its code of [t] is [int_tcode t]. *)
  Example cm_code_term_cwf_mor {X : TCtxU true} (t : TTm X (tuniv X))
    : cm_code F term_cwf_mor_pres_univ t = int_tcode t := idpath.

  (** * 3. The code of the unit type *)

  (** The class of [N̂₁] goes to the unit code, by the value of
      [rm_cunit]. *)
  Lemma term_cwf_mor_univ_unit
    : PreservesUnivUnit F term_cwf_mor_pres_univ term_univ_unit (ucs_unit U).
  Proof.
    intro X. pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    exact (path_pair_hset (pdef_unique (pdef_int_tcode m (pin_tcunit X))
             (pdef_tm_cunit M N1 I P S ob (pret U) U (pdef_pret U) _))).
  Qed.

End TermMorUniv.
