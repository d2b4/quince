(** A Tarski universe with codes for the unit type, Π and Σ, in one
    record: the universe of [CwFUniverse] with a code of the unit type,
    closed under the Π of [CwFUniverseCodes] and the Σ of
    [CwFUniverseSigma]. It is the structure the interpretation of
    [CwFInterp] reads for the universe rules of [CwFCalculus].

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), section 2.1.6, pages 12-13: the rules U-F, El-F and
    U-Π, and their analogues for the unit type and Σ, together.

    Contents:
    1. A universe with codes

    Layer: TypeTheory.
    Dependencies: CwF, CwFUnit, CwFPi, CwFSigma, CwFUniverse,
    CwFUniverseCodes, CwFUniverseSigma; Categories Category; HoTT
    Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category.
From Quince.TypeTheory Require Import CwF CwFUnit CwFPi CwFSigma CwFUniverse CwFUniverseCodes
  CwFUniverseSigma.

Section UniverseStr.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (P : PiStr M)
    (S : SigmaStr M).

  (** * 1. A universe with codes *)

  Record UnivCodesStr := {
    ucs_univ : UnivStr M ;
    ucs_unit : UnivUnit ucs_univ N1 ;
    ucs_pi : UnivPi ucs_univ P ;
    ucs_sigma : UnivSigma ucs_univ S }.

  Example ucs_univ_build (V : UnivStr M) (c : UnivUnit V N1) (W : UnivPi V P) (Y : UnivSigma V S)
    : ucs_univ (Build_UnivCodesStr V c W Y) = V
    := idpath.

End UniverseStr.

Arguments UnivCodesStr {_ C M} N1 P S : rename.
Arguments Build_UnivCodesStr {_ C M N1 P S} V c W Y : rename.
Arguments ucs_univ {_ C M N1 P S} U : rename.
Arguments ucs_unit {_ C M N1 P S} U : rename.
Arguments ucs_pi {_ C M N1 P S} U : rename.
Arguments ucs_sigma {_ C M N1 P S} U : rename.
