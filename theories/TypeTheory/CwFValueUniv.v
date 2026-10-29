(** The values of the interpretation of [CwFInterp] at the universe
    and its codes, where the partial universe [V] has the value [U]:
    [U] is the universe of [U]; [El a] its decoding of the value of
    [a], where [a] has type [U]; the code [N̂₁] the code of the unit
    type; and [Π̂(a, b)] and [Σ̂(a, b)] the codes of [U] at the values
    of [a] and [b], where [a] has type [U] at [t] and [b] at [t · El a].
    Each value is a definition from the values of the parts, and each
    comes with an example at the unit code. [El a] has an inversion,
    and the judgments [⊢ U = U] and [⊢ El N̂₁ = El N̂₁] are sound.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), Theorem 3.35, as [CwFSound] does, with the universe
    of section 2.1.6.

    Contents:
    1. The universe and its decoding
    2. The codes

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverse, CwFUniverseCodes, CwFUniverseSigma,
    CwFUniverseStr, CwFUnit, CwFIdentity, CwFPi, CwFSigma, CwFCalculus,
    CwFTelescope, CwFInterp, CwFSound, CwFSoundUnitId; Categories Category, Functor,
    Elements; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUniverse CwFUniverseCodes CwFUniverseSigma
  CwFUniverseStr CwFUnit CwFIdentity CwFPi CwFSigma CwFCalculus CwFTelescope CwFInterp CwFSound
  CwFSoundUnitId.

Section ValueUniv.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (V : Partial (UnivCodesStr N1 P S)) (U : UnivCodesStr N1 P S) (hV : PDef V U).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation iC := (int_ctx_u M N1 I P S ob V).
  Local Notation iT := (int_ty_u M N1 I P S ob V).
  Local Notation iM := (int_tm_u M N1 I P S ob V).
  Local Notation UTy t := (univ_ty (ucs_univ U) (sobj t)).
  Local Notation El := (univ_el (ucs_univ U)).

  (** * 1. The universe and its decoding *)

  (** [U] at [t] is the universe of [U]. *)
  Definition pdef_ty_univ (t : SCtx M) : PDef (iT rt_univ t) (UTy t)
    := pdef_pbind hV (pdef_pret (UTy t)).

  (** [El a] is [El x] where [a] is [x] of type [U]. *)
  Definition pdef_ty_el (a : RTm) {t : SCtx M} {x : Tm (sobj t; UTy t)}
    (ha : PDef (iM a t) (UTy t; x)) : PDef (iT (rt_el a) t) (El x)
    := pdef_pbind hV (pdef_pbind ha
         (pdef_pbind (pdef_pcheck_along M (UTy t; x) (UTy t) idpath) (pdef_pret (El x)))).

  Lemma pdef_ty_el_inv {a : RTm} {t : SCtx M} {Z : Ty (sobj t)} (h : PDef (iT (rt_el a) t) Z)
    : {x : Tm (sobj t; UTy t) & PDef (iM a t) (UTy t; x) * (El x = Z)}.
  Proof.
    destruct (pdef_pbind_inv h) as [U' [hU k]]. destruct (pdef_unique hV hU).
    destruct (pdef_pbind_inv k) as [z [hz k']]. destruct (pdef_pbind_inv k') as [x [hx k'']].
    destruct (pdef_pcheck_inv M (z := z) hx)^. exact (x; (hz, k''.2)).
  Qed.

  (** * 2. The codes *)

  (** [N̂₁] at [t] is the code of the unit type. *)
  Definition pdef_tm_cunit (t : SCtx M)
    : PDef (iM rm_cunit t) (UTy t; univ_unit_code (ucs_unit U) (sobj t))
    := pdef_pbind hV (pdef_pret (UTy t; univ_unit_code (ucs_unit U) (sobj t))).

  (** [El N̂₁] at [t] is the decoding of the unit code. *)
  Example pdef_ty_el_cunit (t : SCtx M)
    : PDef (iT (rt_el rm_cunit) t) (El (univ_unit_code (ucs_unit U) (sobj t)))
    := pdef_ty_el rm_cunit (pdef_tm_cunit t).

  (** [Π̂(a, b)] is the Π code of [x] and [y], where [a] is [x] and [b] is [y] at [t · El x]. *)
  Definition pdef_tm_cpi (a b : RTm) {t : SCtx M} {x : Tm (sobj t; UTy t)}
    {y : Tm (sobj (sext t (El x)); UTy (sext t (El x)))}
    (ha : PDef (iM a t) (UTy t; x)) (hb : PDef (iM b (sext t (El x))) (UTy (sext t (El x)); y))
    : PDef (iM (rm_cpi a b) t) (UTy t; univ_pi (ucs_pi U) x y)
    := pdef_pbind hV (pdef_pbind ha
         (pdef_pbind (pdef_pcheck_along M (UTy t; x) (UTy t) idpath) (pdef_pbind hb
         (pdef_pbind (pdef_pcheck_along M (UTy (sext t (El x)); y) (UTy (sext t (El x))) idpath)
         (pdef_pret (UTy t; univ_pi (ucs_pi U) x y)))))).

  (** [Π̂(N̂₁, N̂₁)] at [t]. *)
  Example pdef_tm_cpi_cunit (t : SCtx M)
    : PDef (iM (rm_cpi rm_cunit rm_cunit) t)
        (UTy t; univ_pi (ucs_pi U) (univ_unit_code (ucs_unit U) (sobj t))
          (univ_unit_code (ucs_unit U) _))
    := pdef_tm_cpi rm_cunit rm_cunit (pdef_tm_cunit t) (pdef_tm_cunit _).

  (** [Σ̂(a, b)] is the Σ code of [x] and [y], where [a] is [x] and [b] is [y] at [t · El x]. *)
  Definition pdef_tm_csig (a b : RTm) {t : SCtx M} {x : Tm (sobj t; UTy t)}
    {y : Tm (sobj (sext t (El x)); UTy (sext t (El x)))}
    (ha : PDef (iM a t) (UTy t; x)) (hb : PDef (iM b (sext t (El x))) (UTy (sext t (El x)); y))
    : PDef (iM (rm_csig a b) t) (UTy t; univ_sig (ucs_sigma U) x y)
    := pdef_pbind hV (pdef_pbind ha
         (pdef_pbind (pdef_pcheck_along M (UTy t; x) (UTy t) idpath) (pdef_pbind hb
         (pdef_pbind (pdef_pcheck_along M (UTy (sext t (El x)); y) (UTy (sext t (El x))) idpath)
         (pdef_pret (UTy t; univ_sig (ucs_sigma U) x y)))))).

  (** [Σ̂(N̂₁, N̂₁)] at [t]. *)
  Example pdef_tm_csig_cunit (t : SCtx M)
    : PDef (iM (rm_csig rm_cunit rm_cunit) t)
        (UTy t; univ_sig (ucs_sigma U) (univ_unit_code (ucs_unit U) (sobj t))
          (univ_unit_code (ucs_unit U) _))
    := pdef_tm_csig rm_cunit rm_cunit (pdef_tm_cunit t) (pdef_tm_cunit _).

  (** [⊢ U = U] is sound. *)
  Example sty_eq_univ : STyEq M N1 I P S ob V rc_one rt_univ rt_univ
    := (sempty M; (pdef_pret _, (UTy (sempty M); (pdef_ty_univ _, pdef_ty_univ _)))).

  (** [⊢ El N̂₁ = El N̂₁] is sound. *)
  Example sty_eq_el_cunit : STyEq M N1 I P S ob V rc_one (rt_el rm_cunit) (rt_el rm_cunit)
    := (sempty M; (pdef_pret _, (_; (pdef_ty_el_cunit _, pdef_ty_el_cunit _)))).

End ValueUniv.
