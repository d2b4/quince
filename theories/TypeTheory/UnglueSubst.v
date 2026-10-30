(** [unglue] along a substitution. For [σ : Δ → Γ], the Glue type
    [Glue(φ, T, A, w)] restricted along [σ] is [Glue(φσ, Tσ, Aσ, w[σ])]
    ([PresheafGlueSubst.glue_ty_subst]); carried along that path, the
    restricted [unglue] map is [unglue] of [w[σ]]. At a point of [Δ]
    both read the same element: where [φ] holds they are [w] of it, and
    elsewhere the glued pair's element of [A]
    ([GlueValueSubst.elv_unglue_subst]).

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    8.2, page 20: equation (3), [(Glue_Γ(φ, T, A, w))σ = Glue_Δ(φσ, Tσ,
    Aσ, wσ)], and the definition of [unglue(φ, w)] below it, a term of
    the model and so stable under substitution. The source's equation is
    strict; here it is a path of maps over the path of types.

    Contents:
    1. The substituted map

    Layer: TypeTheory.
    Dependencies: GlueValueSubst, KanAdjustSubst, PresheafGlueSubst, GlueUnglueNat,
    PresheafPartialMapSubst, CpshMapJoin, PresheafGlueAction,
    PresheafGlueFibre, PresheafPartialMap, PresheafCofType, KanPiApp,
    CubeSieve, CartesianCube, PresheafPiData, PresheafCwF,
    PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve KanPiApp PresheafCofType PresheafPartialMap PresheafGlueFibre
  PresheafGlueAction GlueUnglueNat CpshMapJoin PresheafPartialMapSubst PresheafGlueSubst
  KanAdjustSubst GlueValueSubst.

Section UnglueSubst.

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
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation partial_map_subst := (partial_map_subst U El cofc El_cofc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation glue_ty_subst :=
    (glue_ty_subst U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation ungl := (unglue_map (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).

  (* [σ] and [w] are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The substituted map *)

  (** [unglue] restricted along [σ], with the restricted Glue type read
      as the Glue type of the substituted data. *)
  Definition unglue_subst_map {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A)
    : CpshMap U El (glue_ty (partial_map_subst σ w)) (psh_ty_mor U El cart_cube σ A)
    := cpshmap_transport U El (glue_ty_subst σ w) idpath
         (cpshmap_pre U El (elements_on_nattrans σ) (ungl w)).

  (** At a point of [Δ] it is [unglue] at the point's image in [Γ], of
      the element read back as an element of the original Glue type. *)
  Example unglue_subst_map_value {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (a : elements Δ)
    (u : El (cpsh_ob (glue_ty (partial_map_subst σ w)) a))
    : elv ((unglue_subst_map σ w).1 a u)
      = elv ((ungl w).1 (elements_on_nattrans σ a)
               (transport (fun B => El (cpsh_ob B a)) (glue_ty_subst σ w)^ u))
    := elv_cpshmap_transport U El _ _ _ _ u _ (elv_transport (fun B => cpsh_ob B a) _ u)^.

  (** [(unglue(φ, w))σ = unglue(φσ, wσ)]. *)
  Theorem unglue_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A)
    : unglue_subst_map σ w = ungl (partial_map_subst σ w).
  Proof.
    apply path_sigma_hprop. apply path_forall; intro a. apply path_forall; intro u.
    apply elv_inj.
    refine (unglue_subst_map_value σ w a u @ _).
    symmetry. apply elv_unglue_subst.
    exact (elv_transport (fun B => cpsh_ob B a) (glue_ty_subst σ w)^ u)^.
  Qed.

End UnglueSubst.

Arguments unglue_subst_map
  {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ {φ T A} w.
Arguments unglue_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w.
