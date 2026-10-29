(** Strict morphisms preserving the codes of a universe. Let [F] be a
    strict morphism of categories with families preserving universes
    [(U, El)] and [(U', El')] ([CwFMorUniv]). It sends a code [a] over
    [Γ] to a code [F a] over [F Γ] ([cm_code]), and a code [b] over
    [Γ.El a] to a code over [F Γ . El'(F a)] ([cm_code_ext]). It
    preserves the codes of the unit type, of Π and of Σ when it sends
    each code to the corresponding code ([PreservesUnivUnit],
    [PreservesUnivPi], [PreservesUnivSigma]). Each preservation is a
    proposition, and the identity morphism preserves every code.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), section 2.1.6, page 13, for the rule U-Π and its
    analogue for Σ, and Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, pages 35-36, where a strict cwf-morphism preserves a
    structure when it maps the source's components to the target's on
    the nose. Neither source states this preservation for codes.

    Contents:
    1. Codes along a morphism
    2. Preserving the codes

    Layer: TypeTheory.
    Dependencies: CwF, CwFUnit, CwFPi, CwFSigma, CwFUniverse, CwFUniverseCodes,
    CwFUniverseSigma, CwFMorphism, CwFMorUniv; Categories Category,
    Functor, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUnit CwFPi CwFSigma CwFUniverse CwFUniverseCodes
  CwFUniverseSigma CwFMorphism CwFMorUniv.

Section Preserves.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (F : CwFMor M N)
    {V : UnivStr M} {V' : UnivStr N} (h : PreservesUniv F V V').

  Local Notation UTm Γ := (cwf_tm M (Γ; univ_ty V Γ)).
  Local Notation UTm' Δ := (cwf_tm N (Δ; univ_ty V' Δ)).

  (** * 1. Codes along a morphism *)

  (** [F a], a code over [F Γ]. *)
  Definition cm_code {Γ : C} (a : UTm Γ) : UTm' (cm_fun F Γ)
    := transport (fun B => cwf_tm N (cm_fun F Γ; B)) (pres_univ_ty _ _ _ h Γ) (cm_tm F a).

  (** [F (Γ.El a) = F Γ . El'(F a)]. *)
  Definition cm_code_ext_path (Γ : C) (a : UTm Γ)
    : cm_fun F (cwf_ext M Γ (univ_el V a)) = cwf_ext N (cm_fun F Γ) (univ_el V' (cm_code a))
    := cm_ext F Γ (univ_el V a) @ ap (cwf_ext N (cm_fun F Γ)) (pres_univ_el _ _ _ h Γ a).

  (** [F b], a code over [F Γ . El'(F a)]. *)
  Definition cm_code_ext {Γ : C} {a : UTm Γ} (b : UTm (cwf_ext M Γ (univ_el V a)))
    : UTm' (cwf_ext N (cm_fun F Γ) (univ_el V' (cm_code a)))
    := transport (fun Δ => UTm' Δ) (cm_code_ext_path Γ a) (cm_code b).

  Example cm_code_ext_unfold {Γ : C} {a : UTm Γ} (b : UTm (cwf_ext M Γ (univ_el V a)))
    : cm_code_ext b
      = transport (fun Δ => UTm' Δ) (cm_code_ext_path Γ a)
          (transport (fun B => cwf_tm N (_; B)) (pres_univ_ty _ _ _ h _) (cm_tm F b))
    := idpath.

  (** * 2. Preserving the codes *)

  Definition PreservesUnivUnit {NU : UnitStr M} {NU' : UnitStr N} (c : UnivUnit V NU)
    (c' : UnivUnit V' NU') : Type
    := forall Γ : C, cm_code (univ_unit_code c Γ) = univ_unit_code c' (cm_fun F Γ).

  Definition PreservesUnivPi {P : PiStr M} {P' : PiStr N} (W : UnivPi V P) (W' : UnivPi V' P')
    : Type
    := forall (Γ : C) (a : UTm Γ) (b : UTm (cwf_ext M Γ (univ_el V a))),
      cm_code (univ_pi W a b) = univ_pi W' (cm_code a) (cm_code_ext b).

  Definition PreservesUnivSigma {S : SigmaStr M} {S' : SigmaStr N} (Y : UnivSigma V S)
    (Y' : UnivSigma V' S') : Type
    := forall (Γ : C) (a : UTm Γ) (b : UTm (cwf_ext M Γ (univ_el V a))),
      cm_code (univ_sig Y a b) = univ_sig Y' (cm_code a) (cm_code_ext b).

  Global Instance ishprop_preserves_univ_unit {NU : UnitStr M} {NU' : UnitStr N}
    (c : UnivUnit V NU) (c' : UnivUnit V' NU') : IsHProp (PreservesUnivUnit c c').
  Proof. unfold PreservesUnivUnit. exact _. Qed.

  Global Instance ishprop_preserves_univ_pi {P : PiStr M} {P' : PiStr N} (W : UnivPi V P)
    (W' : UnivPi V' P') : IsHProp (PreservesUnivPi W W').
  Proof. unfold PreservesUnivPi. exact _. Qed.

  Global Instance ishprop_preserves_univ_sigma {S : SigmaStr M} {S' : SigmaStr N}
    (Y : UnivSigma V S) (Y' : UnivSigma V' S') : IsHProp (PreservesUnivSigma Y Y').
  Proof. unfold PreservesUnivSigma. exact _. Qed.

End Preserves.

(** The identity morphism preserves each code. *)
Example cwfmor_id_preserves_univ_unit `{Funext} {C : PreCategory} (M : CwF C) (V : UnivStr M)
  {NU : UnitStr M} (c : UnivUnit V NU)
  : PreservesUnivUnit (cwfmor_id M) (cwfmor_id_preserves_univ M V) c c
  := fun Γ => idpath.

Example cwfmor_id_preserves_univ_pi `{Funext} {C : PreCategory} (M : CwF C) (V : UnivStr M)
  {P : PiStr M} (W : UnivPi V P)
  : PreservesUnivPi (cwfmor_id M) (cwfmor_id_preserves_univ M V) W W
  := fun Γ a b => idpath.

Example cwfmor_id_preserves_univ_sigma `{Funext} {C : PreCategory} (M : CwF C) (V : UnivStr M)
  {S : SigmaStr M} (Y : UnivSigma V S)
  : PreservesUnivSigma (cwfmor_id M) (cwfmor_id_preserves_univ M V) Y Y
  := fun Γ a b => idpath.

(** Along the identity morphism, a code is itself. *)
Example cm_code_id `{Funext} {C : PreCategory} (M : CwF C) (V : UnivStr M) {Γ : C}
  (a : cwf_tm M (Γ; univ_ty V Γ))
  : cm_code (cwfmor_id M) (cwfmor_id_preserves_univ M V) a = a
  := idpath.

Example cm_code_ext_path_id `{Funext} {C : PreCategory} (M : CwF C) (V : UnivStr M) {Γ : C}
  (a : cwf_tm M (Γ; univ_ty V Γ))
  : cm_code_ext_path (cwfmor_id M) (cwfmor_id_preserves_univ M V) Γ a = idpath
  := idpath.

Example cm_code_ext_id `{Funext} {C : PreCategory} (M : CwF C) (V : UnivStr M) {Γ : C}
  {a : cwf_tm M (Γ; univ_ty V Γ)} (b : cwf_tm M (cwf_ext M Γ (univ_el V a); univ_ty V _))
  : cm_code_ext (cwfmor_id M) (cwfmor_id_preserves_univ M V) b = b
  := idpath.
