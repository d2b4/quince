(** Glue's Kan structure along a substitution. For [σ : Δ → Γ], the
    incoherent Kan structure [GlueKan.glue_kan w K E] on
    [Glue(φ, T, A, w)], restricted along [σ] and carried along
    [glue_ty_subst], is [glue_kan] of [w[σ]], [K] restricted along [σ]
    and [glue_eqv_subst σ w E] ([glue_kan_subst]). Both composites are
    [GlueIcom.icom], whose value is weak glueing at the end of the line
    ([icom_value]); the composite in [A] and the join of tube and cap
    that it glues have the same values on both sides, so
    [GlueWeakSubst.weak_glue_ge_subst] applies.

    Original over GlueKan, GlueIcom and GlueWeakSubst, following Cohen,
    Coquand, Huber and Mörtberg, "Cubical type theory: a constructive
    interpretation of the univalence axiom", TYPES 2015, arXiv
    1611.02108v1, section 8.2, equations (3), p. 20: Glue's composition
    structure is stable under substitution. This is that statement for
    the composite before the aligning step of Angiuli et al.

    Contents:
    1. [unglue_map] across the substitution
    2. The Kan structure along the substitution

    Layer: TypeTheory.
    Dependencies: GlueWeakSubst, GlueValueSubst, KanAdjustSubst, GlueKan, GlueIcom,
    GlueIcomProblem, GlueWeak, GlueEquivLaws, GlueEquivFam,
    GlueDataSubst, PresheafGlueSubst, PresheafPartialMapSubst,
    GlueEquivStr, GlueUnglueNat, PresheafGlueAction, PresheafPartialMap,
    PresheafCofType, KanCapRead, KanFill, KanJoin, KanCwF, KanPiApp,
    KanSubst, KanStructure, KanFamily, CubeCofibration, CubeSieve,
    CartesianCube, PresheafPiData, PresheafCwF, PresheafTypes, CwF;
    Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData CartesianCube
  CubeSieve CubeCofibration KanFamily KanStructure KanSubst KanPiApp KanCwF KanJoin KanFill
  KanCapRead PresheafCofType PresheafPartialMap PresheafGlueAction GlueUnglueNat GlueEquivStr
  PresheafPartialMapSubst PresheafGlueSubst GlueDataSubst GlueEquivFam GlueEquivLaws GlueWeak
  GlueIcomProblem GlueIcom GlueKan KanAdjustSubst GlueWeakSubst
  GlueValueSubst.

Section GlueKanSubst.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U El cart_cube (yoneda_obj cart_cube I) -> U)
    (El_pshpic : forall (I : cart_cube) (W : PiData U El cart_cube (yoneda_obj cart_cube I)),
        El (pshpic I W) <~> PiTm U El cart_cube W)
    (sigc : forall u : U, (El u -> U) -> U)
    (El_sigc : forall (u : U) (b : El u -> U), El (sigc u b) <~> {x : El u & El (b x)})
    (idc : forall u : U, El u -> El u -> U)
    (El_idc : forall (u : U) (x y : El u), El (idc u x y) <~> x = y).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation M := (psh_cwf U El cart_cube).
  Local Notation Ty := (cwf_ty M).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation partial_map_subst := (partial_map_subst U El cofc El_cofc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation glue_ty_subst :=
    (glue_ty_subst U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation ungl := (unglue_map (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).

  (** * 1. [unglue_map] across the substitution *)

  (** [GlueValueSubst.elv_unglue_subst], read through [unglue_map]. *)
  Lemma elv_ungl_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (a : elements Δ)
    (u : El (cpsh_ob (glue_ty (partial_map_subst σ w)) a))
    (u' : El (cpsh_ob (glue_ty w) (elements_on_nattrans σ a))) (q : elv u = elv u')
    : elv ((ungl (partial_map_subst σ w)).1 a u) = elv ((ungl w).1 (elements_on_nattrans σ a) u').
  Proof. exact (elv_unglue_subst σ w a u u' q). Qed.

  (** * 2. The Kan structure along the substitution *)

  Theorem glue_kan_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    : transport KanStr (glue_ty_subst σ w) (kan_subst σ (glue_ty w) (glue_kan w K E))
      = glue_kan (partial_map_subst σ w) (kan_subst σ A K) (glue_eqv_subst σ w E).
  Proof.
    apply path_kanstr. intros n x xn r r' β t b a m f h. apply elv_inj.
    pose (e := glue_ty_subst σ w).
    refine (elv_kan_transport U El e _ x xn r r' β t b a (pagree_transport U El e a) m f h @ _).
    cbn [kan_comp kan_subst glue_kan].
    refine (icom_value U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc w K E _ r r' β
              _ _ _ f h @ _
            @ (icom_value U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                 (partial_map_subst σ w) (kan_subst σ A K) (glue_eqv_subst σ w E) xn r r' β t b a
                 f h)^).
    unfold ic_wg. symmetry.
    unshelve refine (weak_glue_ge_subst σ w K E _ _ _ _ _ idpath _ _ _ _ _ _ m
                       (cat_comp f (cube_wk n)) idpath idpath).
    all: intros m0 f0 p p'.
    - (* the composites in [A]: [K]'s, of [unglue] of the same tube and cap *)
      cbn [ic_b pfam_mono pfam_restrict pr1]. unfold ic_comp. cbn [kan_comp kan_subst].
      unshelve refine (kan_comp_elv K _ _ (fun _ _ => idpath) idpath idpath idpath
                         _ _ _ _ _ _ _ _ m0 _ _ _).
      + intros m1 f1 h1 h1'. cbn [pfam_push pfam_map pr1].
        assert (q : elv (El := El) (t.1 m1 f1 h1')
                    = elv (El := El) ((transport (fun B => Tube B x β) e^ t).1 m1 f1 h1)).
        { refine (ap (fun z => elv (El := El) (t.1 m1 f1 z)) (path_ishprop h1' h1) @ _).
          refine (_ @ (ap (elv (El := El)) (tube_transport_value U El e^ t m1 f1 h1))^).
          exact (elv_transport (fun B => cpsh_ob B _) e^ (t.1 m1 f1 h1))^. }
        exact (elv_ungl_subst σ w _ _ _ q).
      + intros m1 f1 h1 h1'. cbn [pfam_push pfam_map pr1].
        assert (q : elv (El := El) (b.1 m1 f1 h1')
                    = elv (El := El) ((transport (fun B => Cap B x r) e^ b).1 m1 f1 h1)).
        { refine (ap (fun z => elv (El := El) (b.1 m1 f1 z)) (path_ishprop h1' h1) @ _).
          refine (_ @ (ap (elv (El := El)) (cap_transport_value U El e^ b m1 f1 h1))^).
          exact (elv_transport (fun B => cpsh_ob B _) e^ (b.1 m1 f1 h1))^. }
        exact (elv_ungl_subst σ w _ _ _ q).
    - (* the joins of tube and cap, case by case *)
      unfold ic_g. destruct (fst (ds_holds_or β (ds_eq r r') f0) p) as [q|q].
      + refine ((ap (elv (El := El))
                   (pagree_join_l (A := glue_ty (partial_map_subst σ w))
                      (ic_u (partial_map_subst σ w) r' β t) (ic_v (partial_map_subst σ w) r r' b)
                      _ m0 f0 q p))^
                @ _ @ ap (elv (El := El))
                        (pagree_join_l (A := glue_ty w) (ic_u w r' β _) (ic_v w r r' _) _
                           m0 f0 q p')).
        cbn [ic_u pfam_mono pfam_restrict pfam_push pr1].
        refine (_ @ (ap (elv (El := El)) (tube_transport_value U El e^ t m0 _ _)
                     @ elv_transport (fun B => cpsh_ob B _) e^ _)^).
        exact (ap (fun z => elv (El := El) (t.1 m0 _ z)) (path_ishprop _ _)).
      + refine ((ap (elv (El := El))
                   (pagree_join_r (A := glue_ty (partial_map_subst σ w))
                      (ic_u (partial_map_subst σ w) r' β t) (ic_v (partial_map_subst σ w) r r' b)
                      _ m0 f0 q p))^
                @ _ @ ap (elv (El := El))
                        (pagree_join_r (A := glue_ty w) (ic_u w r' β _) (ic_v w r r' _) _
                           m0 f0 q p')).
        cbn [ic_v pfam_mono pfam_restrict pfam_push pr1].
        refine (_ @ (ap (elv (El := El)) (cap_transport_value U El e^ b m0 _ _)
                     @ elv_transport (fun B => cpsh_ob B _) e^ _)^).
        exact (ap (fun z => elv (El := El) (b.1 m0 _ z)) (path_ishprop _ _)).
  Qed.

End GlueKanSubst.

Arguments elv_ungl_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w a u u' q.
Arguments glue_kan_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w K E.
