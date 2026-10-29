(** The term model's interpretation preserves Π-types. The strict
    morphism [term_cwf_mor] from the term model into a cwf [M] with the
    structures sends the class of [Π(A, B)] to [Π] of the classes of
    [A] and [B], and the class of [λ(b)] to [λ] of the class of [b],
    each by the value of its rule's term ([rt_pi], [rm_lam]). Then it
    sends [λ⁻¹(c)] to [λ⁻¹] too.

    The section takes a partial universe with codes [V] and a flag [u]
    of the calculus, with a value of [V] when [u] is [true] ([wu]), as
    [CwFTermMor] does; its names end in [_u], and the old names are
    notations at [false] and [pnone]. At [true], [CwFTermInitialUniv]
    uses them.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, section 5.3.1 (page 40), strict preservation of a
    Π-structure, and Theorem 10 (page 43).

    Contents:
    1. Values along a path of telescopes
    2. Π-types and λ

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverseStr, CwFPi, CwFSigma, CwFUnit,
    CwFIdentity, CwFCalculus, CwFTelescope, CwFInterp, CwFSoundness,
    CwFMorphism, CwFMorPi, CwFTermCategory, CwFTermTypes, CwFTermTerms,
    CwFTermModel, CwFTermPi, CwFTermLam, CwFTermInterp,
    CwFTermInterpSub, CwFTermInterpLaws, CwFTermMor; Categories
    Category, Functor, Elements; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUniverseStr CwFUnit CwFIdentity CwFPi CwFSigma
  CwFCalculus CwFTelescope CwFInterp CwFSoundness CwFMorphism CwFMorPi CwFTermCategory CwFTermTypes
  CwFTermTerms CwFTermModel CwFTermPi CwFTermLam CwFTermInterp CwFTermInterpSub CwFTermInterpLaws
  CwFTermMor.

Section TermMorPi.

  Context `{Univalence} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (V : Partial (UnivCodesStr N1 P S)) (u : Bool)
    (wu : u = true -> {U : UnivCodesStr N1 P S & PDef V U}).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation iT := (int_ty_u M N1 I P S ob V).
  Local Notation iM := (int_tm_u M N1 I P S ob V).
  Local Notation int_tctx := (int_tctx_u M N1 I P S ob V u wu).
  Local Notation int_tty := (int_tty_u M N1 I P S ob V u wu).
  Local Notation pdef_int_tty := (pdef_int_tty_u M N1 I P S ob V u wu).
  Local Notation int_ttm := (int_ttm_u M N1 I P S ob V u wu).
  Local Notation pdef_int_ttm := (pdef_int_ttm_u M N1 I P S ob V u wu).
  Local Notation F := (term_cwf_mor_u M N1 I P S ob V u wu).
  Local Notation ext_path := (int_tctx_ext_u M N1 I P S ob V u wu).
  Local Notation move_ty := (transport_pdef_ty_u M N1 I P S ob V).

  (** * 1. Values along a path of telescopes *)

  (** A value of a term moves along a path of telescopes, its type
      by [transport] and its term by [transportD] along the path of
      objects. *)
  Lemma transport_pdef_tm_u {t t' : SCtx M} (p : t = t') {a : RTm} {T : Ty (sobj t)}
    {y : Tm (sobj t; T)} (d : PDef (iM a t) (T; y))
    : PDef (iM a t')
        ((transport (fun Δ : C => Ty Δ) (ap sobj p) T;
          transportD (fun Δ : C => Ty Δ) (fun Δ B => Tm (Δ; B)) (ap sobj p) T y) : TmOf M t').
  Proof. destruct p. exact d. Qed.

  (** * 2. Π-types and λ *)

  (** The class of [Π(A, B)] goes to [Π], by the value of [rt_pi]. *)
  Lemma term_cwf_mor_pi_ty_u (X : TCtxU u) (A : TTy X) (B : TTy (text X A))
    : int_tty (tpi A B) = pi_ty P (int_tty A) (cm_ty_ext F B).
  Proof.
    pose proof (tty_rep A) as w. pose proof (tty_rep B) as wB. strip_truncations.
    destruct w as [Γ [A0 [[m mA] _]]], wB as [Γ' [B0 [[m' mB] _]]].
    refine (pdef_unique (pdef_int_tty m (pin_tpi mA mB)) _).
    refine (pdef_pbind (pdef_int_tty m mA) _).
    change (PDef (pbind (iT B0 (sext (int_tctx X) (int_tty A)))
                    (fun B' => pret (pi_ty P (int_tty A) B')))
              (pi_ty P (int_tty A) (cm_ty_ext F B))).
    refine (pdef_pbind (k := fun B' => pret (pi_ty P (int_tty A) B')) (x := cm_ty_ext F B) _
              (pdef_pret _)).
    exact (transport (fun y => PDef _ y)
             (transport_compose (fun Δ : C => Ty Δ) sobj (ext_path X A) (int_tty B))
             (move_ty (ext_path X A) (pdef_int_tty m' mB))).
  Qed.

  (** The class of [λ(b)] goes to [λ], by the value of [rm_lam]. *)
  Lemma term_cwf_mor_lam_u (X : TCtxU u) (A : TTy X) (B : TTy (text X A)) (b : TTm (text X A) B)
    : transport (fun B' => Tm (sobj (int_tctx X); B')) (term_cwf_mor_pi_ty_u X A B) (int_ttm (tlam b))
      = pi_lam P (cm_tm_ext F b).
  Proof.
    pose proof (tty_rep A) as w. pose proof (ttm_rep b) as wb. strip_truncations.
    destruct w as [Γ [A0 [[m mA] _]]], wb as [Γ' [B0 [b0 [[[m' mB] mb] _]]]].
    refine (transport_sig_hset (P := fun B' : Ty (sobj (int_tctx X)) => Tm (sobj (int_tctx X); B'))
              _ _).
    refine (pdef_unique (pdef_int_ttm m (pin_tpi mA mB) (pin_tlam mA mb)) _).
    refine (pdef_pbind (pdef_int_tty m mA) _).
    change (PDef (pbind (iM b0 (sext (int_tctx X) (int_tty A)))
                    (fun y => pret ((pi_ty P (int_tty A) y.1; pi_lam P y.2) : TmOf M (int_tctx X))))
              ((pi_ty P (int_tty A) (cm_ty_ext F B); pi_lam P (cm_tm_ext F b)) : TmOf M (int_tctx X))).
    refine (pdef_pbind
              (k := fun y => pret ((pi_ty P (int_tty A) y.1; pi_lam P y.2) : TmOf M (int_tctx X)))
              (x := ((cm_ty_ext F B; cm_tm_ext F b) : TmOf M (sext (int_tctx X) (int_tty A))))
              _ (pdef_pret _)).
    exact (transport_pdef_tm_u (ext_path X A) (pdef_int_ttm m' mB mb)).
  Qed.

  Definition term_cwf_mor_pi_u : PreservesPi F (term_pi_str_u u) P
    := @Build_PreservesPi _ _ _ _ _ F (term_pi_str_u u) P term_cwf_mor_pi_ty_u term_cwf_mor_lam_u.

  (** Then the class of [λ⁻¹(c)] goes to [λ⁻¹]. *)
  Example term_cwf_mor_unlam {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tpi A B))
    : cm_tm_ext F (tunlam c)
      = pi_unlam M P
          (transport (fun B' => Tm (sobj (int_tctx X); B')) (term_cwf_mor_pi_ty_u X A B) (int_ttm c))
    := preserves_pi_unlam F term_cwf_mor_pi_u c.

End TermMorPi.

(** The preservation without a universe. *)
Notation transport_pdef_tm M N1 I P S ob := (transport_pdef_tm_u M N1 I P S ob pnone).
Notation term_cwf_mor_pi_ty M N1 I P S ob
  := (term_cwf_mor_pi_ty_u M N1 I P S ob pnone false (univ_at_false pnone)).
Notation term_cwf_mor_lam M N1 I P S ob
  := (term_cwf_mor_lam_u M N1 I P S ob pnone false (univ_at_false pnone)).
Notation term_cwf_mor_pi M N1 I P S ob
  := (term_cwf_mor_pi_u M N1 I P S ob pnone false (univ_at_false pnone)).
