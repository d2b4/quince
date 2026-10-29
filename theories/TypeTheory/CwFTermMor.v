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
    extended telescope.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43), the morphism its proof of
    initiality builds, as the strict morphism of Definition 4 (pages
    9-10) that [CwFMorphism] states.

    Contents:
    1. Comprehension
    2. The morphism

    Layer: TypeTheory.
    Dependencies: CwF, CwFUnit, CwFIdentity, CwFPi, CwFSigma,
    CwFCalculus, CwFTelescope, CwFInterp, CwFMorphism, CwFTermCategory,
    CwFTermTypes, CwFTermTerms, CwFTermModel, CwFTermInterp,
    CwFTermInterpSub, CwFTermInterpLaws; Categories Category, Functor,
    Elements; HoTT Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUnit CwFIdentity CwFPi CwFSigma CwFCalculus
  CwFTelescope CwFInterp CwFMorphism CwFTermCategory CwFTermTypes CwFTermTerms CwFTermModel
  CwFTermInterp CwFTermInterpSub CwFTermInterpLaws.

Section Mor.

  Context `{Univalence} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation iS := (int_sub M N1 I P S ob).
  Local Notation iM := (int_tm M N1 I P S ob).
  Local Notation int_tctx := (int_tctx M N1 I P S ob).
  Local Notation int_tty := (int_tty M N1 I P S ob).
  Local Notation int_tsub := (int_tsub M N1 I P S ob).
  Local Notation pdef_int_tsub := (pdef_int_tsub M N1 I P S ob).
  Local Notation int_ttm := (int_ttm M N1 I P S ob).
  Local Notation pdef_int_ttm := (pdef_int_ttm M N1 I P S ob).

  (** * 1. Comprehension *)

  (** At a telescope equal to [t] extended by [x], values of [p] and [q]
      are [p] and [q] of [M] along that path. *)
  Lemma pq_at {u t : SCtx M} {x : Ty (sobj t)} (e : u = sext t x) {B : RTy}
    {f : hom (sobj u) (sobj t)} {y : Tm (sobj u; ty_subst Ty f x)}
    (dp : PDef (iS (rs_p B) u) (t; f)) (dq : PDef (iM (rm_q B) u) ((ty_subst Ty f x; y) : TmOf M u))
    : transport (cwf_ext_data M (sobj t) x) (ap sobj e) (f; y)
      = (cwf_p M (sobj t) x; cwf_q M (sobj t) x).
  Proof.
    revert f y dp dq. revert u e. snapply paths_ind_r. intros f y dp dq.
    destruct (path_pair_hset dp.2). cbn. apply ap. exact (path_pair_hset dq.2)^.
  Qed.

  (** The classes of [p] and [q] go to [p] and [q], along
      [int_tctx_ext]. *)
  Lemma int_tpq (X : TCtx) (A : TTy X)
    : transport (cwf_ext_data M (sobj (int_tctx X)) (int_tty A))
        (ap sobj (int_tctx_ext M N1 I P S ob X A))
        (int_tsub (tp X A);
         transport (fun B : Ty (sobj (int_tctx (text X A))) => Tm (sobj (int_tctx (text X A)); B))
           (int_tty_sub M N1 I P S ob A (tp X A)) (int_ttm (tq X A)))
      = (cwf_p M (sobj (int_tctx X)) (int_tty A); cwf_q M (sobj (int_tctx X)) (int_tty A)).
  Proof.
    pose proof (tty_rep A) as w. strip_truncations. destruct w as [Γ [B [[m mA] _]]].
    pose proof (cin_text m mA) as m'.
    refine (pq_at _ (pdef_int_tsub m' m (pin_tp m mA)) _).
    exact (transport (fun w => PDef (iM (rm_q B) (int_tctx (text X A))) w)
             (path_sigma' _ (int_tty_sub M N1 I P S ob A (tp X A)) idpath)
             (pdef_int_ttm m' (pin_tty_sub mA (pin_tp m mA)) (pin_tq m mA))).
  Qed.

  (** * 2. The morphism *)

  (** The class of [Γ] to the object of its telescope, the class of [γ]
      to its morphism. *)
  Definition term_int_functor : Functor tctx_precategory C
    := Build_Functor tctx_precategory C (fun X => sobj (int_tctx X)) (fun X Y s => int_tsub s)
         (int_tsub_id M N1 I P S ob) (fun X Y Z s t => int_tsub_comp M N1 I P S ob s t).

  Example term_int_functor_one : term_int_functor tctx_one = sobj (int_tctx tctx_one) := idpath.

  Definition term_cwf_mor : CwFMor term_cwf M
    := @Build_CwFMor _ _ _ term_cwf M term_int_functor (fun X A => int_tty A)
         (fun X Y s A => int_tty_sub M N1 I P S ob A s) (fun X A t => int_ttm t)
         (fun X Y s A t => int_ttm_sub M N1 I P S ob s t)
         (ap sobj (int_tctx_one M N1 I P S ob))
         (fun X A => ap sobj (int_tctx_ext M N1 I P S ob X A)) int_tpq.

  Example term_cwf_mor_ty {X : TCtx} (A : TTy X) : cm_ty term_cwf_mor A = int_tty A := idpath.

  Example term_cwf_mor_tm {X : TCtx} {A : TTy X} (t : TTm X A) : cm_tm term_cwf_mor t = int_ttm t
    := idpath.

End Mor.
