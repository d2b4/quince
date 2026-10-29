(** The laws of the interpretation of the term model's classes. Over a
    category with families [M] with a unit type, extensional identity
    types, Π- and Σ-types and a closed base type, the maps of
    [CwFTermInterp] and [CwFTermInterpSub] commute with composition
    ([int_tsub_comp]), with substitution in types ([int_tty_sub]) and
    in terms ([int_ttm_sub]), and with comprehension: the telescope of
    the class of [Γ.A] is that of [Γ] extended by the type of [A]
    ([int_tctx_ext]). Each holds because both sides are values of the
    partial interpretation at one member: of [γ ∘ δ], [A[γ]], [a[γ]]
    and [Γ.A], whose values [CwFInterp] builds from those of the parts.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43), as [CwFTermInterp] does: these
    are the equations that make the maps a strict morphism
    (Definition 4, pages 9-10), assembled in [CwFTermMor].

    Contents:
    1. Composition
    2. Substitution in types and terms
    3. Comprehension

    Layer: TypeTheory.
    Dependencies: CwF, CwFUnit, CwFIdentity, CwFPi, CwFSigma,
    CwFCalculus, CwFTelescope, CwFInterp, CwFTermCategory, CwFTermTypes,
    CwFTermTerms, CwFTermModel, CwFTermInterp, CwFTermInterpSub;
    Categories Category, Functor; HoTT Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF CwFUnit CwFIdentity CwFPi CwFSigma CwFCalculus
  CwFTelescope CwFInterp CwFTermCategory CwFTermTypes CwFTermTerms CwFTermModel CwFTermInterp
  CwFTermInterpSub.

Section Laws.

  Context `{Univalence} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation int_tctx := (int_tctx M N1 I P S ob).
  Local Notation pdef_int_tctx := (pdef_int_tctx M N1 I P S ob).
  Local Notation int_tty := (int_tty M N1 I P S ob).
  Local Notation pdef_int_tty := (pdef_int_tty M N1 I P S ob).
  Local Notation int_tsub := (int_tsub M N1 I P S ob).
  Local Notation pdef_int_tsub := (pdef_int_tsub M N1 I P S ob).
  Local Notation int_ttm := (int_ttm M N1 I P S ob).
  Local Notation pdef_int_ttm := (pdef_int_ttm M N1 I P S ob).

  (** * 1. Composition *)

  (** The class of [δ ∘ γ] goes to the composite, by the value of
      [rs_comp]. *)
  Lemma int_tsub_comp {X Y Z : TCtx} (s : TSub X Y) (t : TSub Y Z)
    : int_tsub (tsub_comp s t) = cat_comp (int_tsub s) (int_tsub t).
  Proof.
    pose proof (tsub_rep s) as ws. pose proof (tsub_rep t) as wt. strip_truncations.
    destruct ws as [Δ [Γ [γ [[[m n] ms] _]]]], wt as [Γ' [Θ [δ [[[n' k] mt] _]]]].
    exact (path_pair_hset (pdef_unique (pdef_int_tsub m k (pin_tsub_comp ms mt))
             (pdef_pbind (pdef_int_tsub m n ms) (pdef_pbind (pdef_int_tsub n' k mt)
                (pdef_pret ((int_tctx Z; cat_comp (int_tsub s) (int_tsub t)) : SubOf M (int_tctx X))))))).
  Qed.

  Example int_tsub_comp_id (X : TCtx)
    : int_tsub (tsub_comp (tsub_id X) (tsub_id X)) = cat_comp (cat_id _) (cat_id _)
    := int_tsub_comp _ _ @ ap011 cat_comp (int_tsub_id M N1 I P S ob X) (int_tsub_id M N1 I P S ob X).

  (** * 2. Substitution in types and terms *)

  Lemma int_tty_sub {X Y : TCtx} (A : TTy X) (s : TSub Y X)
    : int_tty (tty_sub A s) = ty_subst Ty (int_tsub s) (int_tty A).
  Proof.
    pose proof (tty_rep A) as w. pose proof (tsub_rep s) as ws. strip_truncations.
    destruct w as [Γ [B [[m mA] _]]], ws as [Δ [Γ' [γ [[[n m'] ms] _]]]].
    exact (pdef_unique (pdef_int_tty n (pin_tty_sub mA ms))
             (pdef_pbind (pdef_int_tsub n m' ms) (pdef_pbind (pdef_int_tty m mA)
                (pdef_pret (ty_subst Ty (int_tsub s) (int_tty A)))))).
  Qed.

  (** The base type substituted along the class of [id]. *)
  Example int_tty_sub_base
    : int_tty (tty_sub tty_base (tsub_id tctx_one))
      = ty_subst Ty (int_tsub (tsub_id tctx_one)) (int_tty tty_base)
    := int_tty_sub _ _.

  (** [a[γ]] goes to [a[γ]], along the path of their types. *)
  Lemma int_ttm_sub {X Y : TCtx} (s : TSub Y X) {A : TTy X} (t : TTm X A)
    : transport (fun B : Ty (sobj (int_tctx Y)) => Tm (sobj (int_tctx Y); B)) (int_tty_sub A s)
        (int_ttm (ttm_sub s t))
      = tm_subst Ty Tm (int_tsub s) (int_ttm t).
  Proof.
    pose proof (ttm_rep t) as w. pose proof (tsub_rep s) as ws. strip_truncations.
    destruct w as [Γ [B [a [[[m mA] mt] _]]]], ws as [Δ [Γ' [γ [[[n m'] ms] _]]]].
    pose proof (pdef_unique (pdef_int_ttm n (pin_tty_sub mA ms) (pin_ttm_sub ms mt))
                  (pdef_pbind (pdef_int_tsub n m' ms) (pdef_pbind (pdef_int_ttm m mA mt)
                     (pdef_pret ((ty_subst Ty (int_tsub s) (int_tty A);
                                  tm_subst Ty Tm (int_tsub s) (int_ttm t)) : TmOf M (int_tctx Y))))))
      as e.
    refine (_ @ pr2_path e).
    apply (ap (fun p => transport (fun B : Ty (sobj (int_tctx Y)) => Tm (sobj (int_tctx Y); B)) p
                          (int_ttm (ttm_sub s t)))).
    apply path_ishprop.
  Qed.

  (** * 3. Comprehension *)

  (** The class of [Γ.A] goes to the telescope of [Γ] extended by the
      type of [A], by the value of [rc_ext]. *)
  Lemma int_tctx_ext (X : TCtx) (A : TTy X) : int_tctx (text X A) = sext (int_tctx X) (int_tty A).
  Proof.
    pose proof (tty_rep A) as w. strip_truncations. destruct w as [Γ [B [[m mA] _]]].
    exact (pdef_unique (pdef_int_tctx (cin_text m mA))
             (pdef_pbind (pdef_int_tctx m) (pdef_pbind (pdef_int_tty m mA)
                (pdef_pret (sext (int_tctx X) (int_tty A)))))).
  Qed.

  (** Its object is the comprehension of [M]. *)
  Example sobj_int_tctx_ext (X : TCtx) (A : TTy X)
    : sobj (int_tctx (text X A)) = cwf_ext M (sobj (int_tctx X)) (int_tty A)
    := ap sobj (int_tctx_ext X A).

End Laws.
