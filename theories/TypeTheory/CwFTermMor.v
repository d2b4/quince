(** The interpretation of the term model as a strict morphism. Over a
    category with families [M] with a unit type, extensional identity
    types, Π- and Σ-types and a closed base type, the maps of
    [CwFTermInterp] and [CwFTermInterpSub] form a strict morphism of
    cwfs [term_cwf_mor] from the term model [term_cwf] of
    [CwFTermModel] to [M]: on objects the class of [Γ] goes to the
    object of its telescope, on morphisms the class of [γ] to its
    morphism ([term_int_functor]), and on types and terms to their
    values. The laws are those of [CwFTermInterpLaws]; the empty context
    goes to [1] by [int_tctx_one], and [Γ.A] to the comprehension along
    [int_tctx_ext], along which the classes of [p] and [q] go to [p]
    and [q] ([int_tpq]), by the values of [rs_p] and [rm_q] at an
    extended telescope. At [true] and a universe [U] with codes in [M],
    it is [term_cwf_mor_univ].
    The section takes a partial universe with codes [V] and a flag [u]
    of the calculus, with a value of [V] when [u] is [true] ([wu]), as
    [CwFTermInterp] does; its names end in [_u], and the old names are
    notations at [false] and [pnone].

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43), the morphism its proof of
    initiality builds, as the strict morphism of Definition 4 (pages
    9-10) that [CwFMorphism] states.

    Contents:
    1. Comprehension
    2. The morphism
    3. At a universe

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverseStr, CwFUnit, CwFIdentity, CwFPi, CwFSigma,
    CwFCalculus, CwFTelescope, CwFInterp, CwFSoundness, CwFMorphism, CwFTermCategory,
    CwFTermTypes, CwFTermTerms, CwFTermModel, CwFTermInterp,
    CwFTermInterpSub, CwFTermInterpLaws; Categories Category, Functor,
    Elements; HoTT Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUniverseStr CwFUnit CwFIdentity CwFPi CwFSigma CwFCalculus
  CwFTelescope CwFInterp CwFSoundness CwFMorphism CwFTermCategory CwFTermTypes CwFTermTerms CwFTermModel
  CwFTermInterp CwFTermInterpSub CwFTermInterpLaws.

Section Mor.

  Context `{Univalence} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (V : Partial (UnivCodesStr N1 P S)) (u : Bool)
    (wu : u = true -> {U : UnivCodesStr N1 P S & PDef V U}).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation iS := (int_sub_u M N1 I P S ob V).
  Local Notation iM := (int_tm_u M N1 I P S ob V).
  Local Notation int_tctx := (int_tctx_u M N1 I P S ob V u wu).
  Local Notation int_tty := (int_tty_u M N1 I P S ob V u wu).
  Local Notation int_tsub := (int_tsub_u M N1 I P S ob V u wu).
  Local Notation pdef_int_tsub := (pdef_int_tsub_u M N1 I P S ob V u wu).
  Local Notation int_ttm := (int_ttm_u M N1 I P S ob V u wu).
  Local Notation pdef_int_ttm := (pdef_int_ttm_u M N1 I P S ob V u wu).

  (** * 1. Comprehension *)

  (** At a telescope equal to [t] extended by [x], values of [p] and [q]
      are [p] and [q] of [M] along that path. *)
  Lemma pq_at {t0 t : SCtx M} {x : Ty (sobj t)} (e : t0 = sext t x) {B : RTy}
    {f : hom (sobj t0) (sobj t)} {y : Tm (sobj t0; ty_subst Ty f x)}
    (dp : PDef (iS (rs_p B) t0) (t; f)) (dq : PDef (iM (rm_q B) t0) ((ty_subst Ty f x; y) : TmOf M t0))
    : transport (cwf_ext_data M (sobj t) x) (ap sobj e) (f; y)
      = (cwf_p M (sobj t) x; cwf_q M (sobj t) x).
  Proof.
    revert f y dp dq. revert t0 e. snapply paths_ind_r. intros f y dp dq.
    destruct (path_pair_hset dp.2). cbn. apply ap. exact (path_pair_hset dq.2)^.
  Qed.

  (** The classes of [p] and [q] go to [p] and [q], along
      [int_tctx_ext]. *)
  Lemma int_tpq_u (X : TCtxU u) (A : TTy X)
    : transport (cwf_ext_data M (sobj (int_tctx X)) (int_tty A))
        (ap sobj (int_tctx_ext_u M N1 I P S ob V u wu X A))
        (int_tsub (tp X A);
         transport (fun B : Ty (sobj (int_tctx (text X A))) => Tm (sobj (int_tctx (text X A)); B))
           (int_tty_sub_u M N1 I P S ob V u wu A (tp X A)) (int_ttm (tq X A)))
      = (cwf_p M (sobj (int_tctx X)) (int_tty A); cwf_q M (sobj (int_tctx X)) (int_tty A)).
  Proof.
    pose proof (tty_rep A) as w. strip_truncations. destruct w as [Γ [B [[m mA] _]]].
    pose proof (cin_text m mA) as m'.
    refine (pq_at _ (pdef_int_tsub m' m (pin_tp m mA)) _).
    exact (transport (fun w => PDef (iM (rm_q B) (int_tctx (text X A))) w)
             (path_sigma' _ (int_tty_sub_u M N1 I P S ob V u wu A (tp X A)) idpath)
             (pdef_int_ttm m' (pin_tty_sub mA (pin_tp m mA)) (pin_tq m mA))).
  Qed.

  (** * 2. The morphism *)

  (** The class of [Γ] to the object of its telescope, the class of [γ]
      to its morphism. *)
  Definition term_int_functor_u : Functor (tctx_precategory_u u) C
    := Build_Functor (tctx_precategory_u u) C (fun X => sobj (int_tctx X)) (fun X Y s => int_tsub s)
         (int_tsub_id_u M N1 I P S ob V u wu) (fun X Y Z s t => int_tsub_comp_u M N1 I P S ob V u wu s t).

  Example term_int_functor_one : term_int_functor_u (tctx_one_u u) = sobj (int_tctx (tctx_one_u u)) := idpath.

  Definition term_cwf_mor_u : CwFMor (term_cwf_u u) M
    := @Build_CwFMor _ _ _ (term_cwf_u u) M term_int_functor_u (fun X A => int_tty A)
         (fun X Y s A => int_tty_sub_u M N1 I P S ob V u wu A s) (fun X A t => int_ttm t)
         (fun X Y s A t => int_ttm_sub_u M N1 I P S ob V u wu s t)
         (ap sobj (int_tctx_one_u M N1 I P S ob V u wu))
         (fun X A => ap sobj (int_tctx_ext_u M N1 I P S ob V u wu X A)) int_tpq_u.

  Example term_cwf_mor_ty {X : TCtxU u} (A : TTy X) : cm_ty term_cwf_mor_u A = int_tty A := idpath.

  Example term_cwf_mor_tm {X : TCtxU u} {A : TTy X} (t : TTm X A) : cm_tm term_cwf_mor_u t = int_ttm t
    := idpath.

End Mor.

(** The interpretation of the term model without a universe. *)
Notation int_tpq M N1 I P S ob := (int_tpq_u M N1 I P S ob pnone false (univ_at_false pnone)).
Notation term_int_functor M N1 I P S ob
  := (term_int_functor_u M N1 I P S ob pnone false (univ_at_false pnone)).
Notation term_cwf_mor M N1 I P S ob
  := (term_cwf_mor_u M N1 I P S ob pnone false (univ_at_false pnone)).

(** * 3. At a universe *)

Section MorUniv.

  Context `{Univalence} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M)) (U : UnivCodesStr N1 P S).

  Local Notation wU := (fun _ : true = true => (U; pdef_pret U)).

  (** The term model with a universe into [M] with the universe [U]
      and its codes. *)
  Definition term_cwf_mor_univ : CwFMor (term_cwf_u true) M
    := term_cwf_mor_u M N1 I P S ob (pret U) true wU.

  (** The class of [1] goes to [1]. *)
  Example term_cwf_mor_univ_one
    : term_int_functor_u M N1 I P S ob (pret U) true wU (tctx_one_u true) = cwf_empty M
    := ap sobj (int_tctx_one_u M N1 I P S ob (pret U) true wU).

End MorUniv.
