(** The term model's interpretation preserves Σ-types. The strict
    morphism [term_cwf_mor] from the term model into a cwf [M] with the
    structures sends the class of [Σ(A, B)] to [Σ] of the classes of
    [A] and [B], and the class of [⟨a, b⟩] to the pair of the classes
    of [a] and [b], each by the value of its rule's term ([rt_sig],
    [rm_pair]). Then it sends [fst c] to [fst] too.

    The section takes a partial universe with codes [V] and a flag [u]
    of the calculus, with a value of [V] when [u] is [true] ([wu]), as
    [CwFTermMor] does; its names end in [_u], and the old names are
    notations at [false] and [pnone]. At [true], [CwFTermInitialUniv]
    uses them.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, section 5 (page 36), after Definition 26, strict
    preservation of a
    Σ-structure, and Theorem 10 (page 43).

    Contents:
    1. Σ-types and pairing

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverseStr, CwFWeaken, CwFPi, CwFSigma,
    CwFUnit, CwFIdentity, CwFCalculus, CwFTelescope, CwFInterp,
    CwFSoundness, CwFMorphism, CwFMorPi, CwFMorSigma, CwFTermCategory,
    CwFTermTypes, CwFTermTerms, CwFTermModel, CwFTermSigma, CwFTermProj,
    CwFTermInterp, CwFTermInterpSub, CwFTermInterpLaws, CwFTermMor;
    Categories Category, Functor, Elements; HoTT Basics, Types,
    Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUniverseStr CwFUnit CwFIdentity CwFPi CwFSigma
  CwFCalculus CwFWeaken CwFTelescope CwFInterp CwFSoundness CwFMorphism CwFMorPi CwFMorSigma
  CwFTermCategory CwFTermTypes CwFTermTerms CwFTermModel CwFTermSigma CwFTermProj CwFTermInterp
  CwFTermInterpSub CwFTermInterpLaws CwFTermMor.

Section TermMorSigma.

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

  (** * 1. Σ-types and pairing *)

  (** The class of [Σ(A, B)] goes to [Σ], by the value of [rt_sig]. *)
  Lemma term_cwf_mor_sig_ty_u (X : TCtxU u) (A : TTy X) (B : TTy (text X A))
    : int_tty (tsig A B) = sig_ty S (int_tty A) (cm_ty_ext F B).
  Proof.
    pose proof (tty_rep A) as w. pose proof (tty_rep B) as wB. strip_truncations.
    destruct w as [Γ [A0 [[m mA] _]]], wB as [Γ' [B0 [[m' mB] _]]].
    refine (pdef_unique (pdef_int_tty m (pin_tsig mA mB)) _).
    refine (pdef_pbind (pdef_int_tty m mA) _).
    change (PDef (pbind (iT B0 (sext (int_tctx X) (int_tty A)))
                    (fun B' => pret (sig_ty S (int_tty A) B')))
              (sig_ty S (int_tty A) (cm_ty_ext F B))).
    refine (pdef_pbind (k := fun B' => pret (sig_ty S (int_tty A) B')) (x := cm_ty_ext F B) _
              (pdef_pret _)).
    exact (transport (fun y => PDef _ y)
             (transport_compose (fun Δ : C => Ty Δ) sobj (ext_path X A) (int_tty B))
             (move_ty (ext_path X A) (pdef_int_tty m' mB))).
  Qed.

  (** The class of [⟨a, b⟩] goes to the pair, by the value of [rm_pair]. *)
  Lemma term_cwf_mor_pair_u (X : TCtxU u) (A : TTy X) (B : TTy (text X A))
    (x : sig_tm_pairs (term_cwf_u u) A B)
    : transport (fun B' => Tm (sobj (int_tctx X); B')) (term_cwf_mor_sig_ty_u X A B)
        (int_ttm (tsig_pair x))
      = sig_pair S (cm_pairs F x).
  Proof.
    destruct x as [a b].
    pose proof (tty_rep A) as w. pose proof (tty_rep B) as wB. pose proof (ttm_rep a) as wa.
    pose proof (ttm_rep b) as wb. strip_truncations.
    destruct w as [Γ [A0 [[m mA] _]]], wB as [Γ' [B0 [[m' mB] _]]],
      wa as [Γa [Aa [a0 [[[ma0 mAa] ma] _]]]], wb as [Γb [Tb [b0 [[[mb0 mTb] mb] _]]]].
    refine (transport_sig_hset (P := fun B' : Ty (sobj (int_tctx X)) => Tm (sobj (int_tctx X); B'))
              _ _).
    refine (pdef_unique (pdef_int_ttm m (pin_tsig mA mB) (pin_tsig_pair (x := (a; b)) mB ma mb)) _).
    refine (pdef_pbind (pdef_int_ttm m mA ma) _).
    pose (k := fun B' => pbind (iM b0 (int_tctx X)) (fun z =>
      pbind (pcheck M z (ty_subst Ty (cwf_inst M (int_ttm a)) B')) (fun b' =>
      pret ((sig_ty S (int_tty A) B'; sig_pair S ((int_ttm a; b') : sig_tm_pairs M (int_tty A) B'))
            : TmOf M (int_tctx X))))).
    change (PDef (pbind (iT B0 (sext (int_tctx X) (int_tty A))) k)
              ((sig_ty S (int_tty A) (cm_ty_ext F B);
                sig_pair S (cm_pairs F ((a; b) : sig_tm_pairs (term_cwf_u u) A B))) : TmOf M (int_tctx X))).
    refine (pdef_pbind (k := k) (x := cm_ty_ext F B) _ _).
    - exact (transport (fun y => PDef _ y)
               (transport_compose (fun Δ : C => Ty Δ) sobj (ext_path X A) (int_tty B))
               (move_ty (ext_path X A) (pdef_int_tty m' mB))).
    - refine (pdef_pbind (x := ((ty_subst Ty (cwf_inst M (int_ttm a)) (cm_ty_ext F B);
                                 (cm_pairs F ((a; b) : sig_tm_pairs (term_cwf_u u) A B)).2)
                                : TmOf M (int_tctx X))) _ _).
      + exact (transport (fun w => PDef (iM b0 (int_tctx X)) w)
                 (path_sigma' _ (cm_inst_ty F a B) idpath) (pdef_int_ttm mb0 mTb mb)).
      + refine (pdef_pbind (pdef_pcheck M _ _) _). exact (pdef_pret _).
  Qed.

  Definition term_cwf_mor_sigma_u : PreservesSigma F (term_sigma_str_u u) S
    := @Build_PreservesSigma _ _ _ _ _ F (term_sigma_str_u u) S term_cwf_mor_sig_ty_u term_cwf_mor_pair_u.

  (** Then the class of [fst c] goes to [fst]. *)
  Example term_cwf_mor_fst {X : TCtxU u} {A : TTy X} {B : TTy (text X A)} (c : TTm X (tsig A B))
    : int_ttm (tsig_fst c)
      = sig_fst S
          (transport (fun B' => Tm (sobj (int_tctx X); B')) (term_cwf_mor_sig_ty_u X A B) (int_ttm c))
    := preserves_sig_fst F term_cwf_mor_sigma_u c.

End TermMorSigma.

(** The preservation without a universe. *)
Notation term_cwf_mor_sig_ty M N1 I P S ob
  := (term_cwf_mor_sig_ty_u M N1 I P S ob pnone false (univ_at_false pnone)).
Notation term_cwf_mor_pair M N1 I P S ob
  := (term_cwf_mor_pair_u M N1 I P S ob pnone false (univ_at_false pnone)).
Notation term_cwf_mor_sigma M N1 I P S ob
  := (term_cwf_mor_sigma_u M N1 I P S ob pnone false (univ_at_false pnone)).
