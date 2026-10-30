(** Theorem 9's equivalence structure, along a substitution. For
    [σ : Δ → Γ], [UnglueEquiv.unglue_eqv w K E] restricted along [σ],
    with the restricted Glue type read as the Glue type of [w[σ]]
    ([PresheafGlueSubst.glue_ty_subst]) and the restricted [unglue] as
    [unglue] of [w[σ]] ([UnglueSubst.unglue_subst]), is [unglue_eqv] of
    [w[σ]], [kan_subst σ A K] and [glue_eqv_subst σ w E]. Both structures
    are compared by their extensions and paths at each input
    ([GlueAlignedPath.path_equivstr]), which are those of
    [UnglueEquivFillSubst].

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.2, Theorem 9 and its proof, page 16: the equivalence [unglue] is
    built from judgements in [Γ], so it is stable under substitution.

    Contents:
    1. The substituted structure

    Layer: TypeTheory.
    Dependencies: UnglueEquivFillSubst, UnglueEquiv, UnglueSubst,
    GlueAlignedPath, EquivStrTransport, GlueEquivSubst, GlueDataSubst,
    PresheafGlueSubst, PresheafPartialMapSubst, KanSubst, KanPiApp,
    GlueEquivStr, PresheafCofType, PresheafPartialMap, KanFamily,
    KanStructure, CubeSieve, CartesianCube, PresheafPiData, PresheafCwF,
    PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData CartesianCube
  CubeSieve KanFamily KanStructure KanSubst KanPiApp PresheafCofType PresheafPartialMap
  GlueEquivStr GlueEquivSubst EquivStrTransport GlueAlignedPath PresheafPartialMapSubst
  PresheafGlueSubst GlueDataSubst UnglueEquiv UnglueSubst UnglueEquivFillSubst.

Section UnglueEquivSubst.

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
  Local Notation glue_ty_subst :=
    (glue_ty_subst U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The substituted structure *)

  (** [(unglue_eqv(φ, w, K, E))σ = unglue_eqv(φσ, wσ, Kσ, Eσ)]. *)
  Theorem unglue_eqv_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    : transport EquivStr (unglue_subst σ w)
        (equivstr_transport U El (glue_ty_subst σ w) idpath
           (eqv_subst σ (unglue_eqv w K E)))
      = unglue_eqv (partial_map_subst σ w) (kan_subst σ A K) (glue_eqv_subst σ w E).
  Proof.
    apply (path_equivstr U El); intros n x xn ψ b a ω e m f h; apply elv_inj.
    - (* the extensions: [ug_glue] *)
      refine (ap (fun t => elv (t.1 m f h))
                (fst (eqv_el_map_path U El (unglue_subst σ w) _ x xn ψ b a ω e)) @ _).
      refine (elv_eqv_el_transport U El (glue_ty_subst σ w) idpath _ x xn ψ b a ω _ m f h @ _).
      cbn [eqv_el eqv_subst unglue_eqv pfam_pull pr1]. symmetry.
      unshelve refine (ug_glue_subst σ w K E xn b ψ a ω e idpath _ _ _ _ _ _ _ _ m f h h).
      all: intros m0 f0 p p'; cbn [pfam_push pr1].
      + exact (ap elv (ap (b.1 m0 f0) (path_ishprop p p'))).
      + exact (elv_pfam a idpath p p' @ (elv_pfam_ty U El (glue_ty_subst σ w)^ a m0 f0 p')^).
      + exact (ap elv (ap (ω.1 m0 f0) (path_ishprop p p'))).
    - (* the paths: [uf_path] *)
      refine (ap (fun t => elv (t.1 m f h))
                (snd (eqv_el_map_path U El (unglue_subst σ w) _ x xn ψ b a ω e)) @ _).
      refine (elv_eqv_path_transport U El (glue_ty_subst σ w) idpath _ x xn ψ b a ω _ m f h
              @ _).
      cbn [eqv_path eqv_subst unglue_eqv pfam_pull pr1]. symmetry.
      unshelve refine (uf_path_subst σ w K E xn b ψ a ω e idpath _ _ _ _ _ _ _ _ m f h h).
      all: intros m0 f0 p p'; cbn [pfam_push pr1].
      + exact (ap elv (ap (b.1 m0 f0) (path_ishprop p p'))).
      + exact (elv_pfam a idpath p p' @ (elv_pfam_ty U El (glue_ty_subst σ w)^ a m0 f0 p')^).
      + exact (ap elv (ap (ω.1 m0 f0) (path_ishprop p p'))).
  Qed.

End UnglueEquivSubst.

Arguments unglue_eqv_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w K E.
