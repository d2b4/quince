(** [unglue] extends the partial map. Restricted to [Γ, φ] along
    [incl], the Glue type [Glue [φ ↦ (T, w)] A] is [T]
    ([GlueRestrict.glue_restrict]); carried along that path, the
    restricted [unglue] map is [w] itself. At a point of [Γ, φ] the
    Glue code is [T]'s, and [unglue] there is [w] at the element read in
    [T] ([GlueInMor.unglue_at_true]).

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.2, page 16 ("Given [B = Glue [φ ↦ (T, f)] A] the map
    [unglue : B → A] extends [f], in the sense that [Γ, φ ⊢ unglue b =
    f b : A] if [Γ ⊢ b : B]"). The source's equation is strict; here
    it is a path of maps over the path of types.

    Contents:
    1. The restricted map

    Layer: TypeTheory.
    Dependencies: GlueRestrict, GlueInMor, GlueUnglueNat, CpshMapJoin,
    PresheafGlueAction, PresheafGlueFibre, PresheafPartialMap,
    PresheafCofType, KanPiApp, CubeSieve, CartesianCube, PresheafPiData,
    PresheafCwF, PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve KanPiApp PresheafCofType PresheafPartialMap PresheafGlueFibre
  PresheafGlueAction GlueInMor GlueUnglueNat GlueRestrict CpshMapJoin.

Section UnglueRestrict.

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
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation ungl := (unglue_map (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).
  Local Notation glue_restrict := (glue_restrict (U := U) (El := El) (cofc := cofc)
    (El_cofc := El_cofc) (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).

  (* [w] is a binder of each declaration, not a section [Context]
     (pitfalls, "Universes"). *)

  (** * 1. The restricted map *)

  (** [unglue] restricted to [Γ, φ], with [Glue]'s fibres there read as
      [T]'s. *)
  Definition unglue_restr {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A)
    : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)
    := cpshmap_transport U El (glue_restrict w) idpath
         (cpshmap_pre U El (elements_on_nattrans (incl Γ φ)) (ungl w)).

  (** At a point of [Γ, φ] it is [unglue] at the underlying point of
      [Γ], of the element read back as a Glue element. *)
  Example unglue_restr_value {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) (a : elements (Restr Γ φ)) (u : El (cpsh_ob T a))
    : elv ((unglue_restr w).1 a u)
      = elv ((ungl w).1 (a.1; a.2.1) (transport El (glue_restrict_code w a)^ u))
    := elv_cpshmap_transport U El _ _ _ _ u _ (elv_transport_El _ _)^.

  (** Cohen et al.'s [Γ, φ ⊢ unglue b = f b]. *)
  Theorem unglue_restrict {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A)
    : unglue_restr w = w.
  Proof.
    apply path_sigma_hprop. apply path_forall; intros [m z]. apply path_forall; intro u.
    apply elv_inj.
    unshelve refine (elv_cpshmap_transport U El _ _ _ _ u _ _ @ _).
    1: exact (transport El (glue_restrict_code w (m; z))^ u).
    1: exact (elv_transport_El _ _)^.
    destruct z as [ρ q].
    refine (unglue_at_true w (m; ρ) _ idpath (El_cofc _ q) _ @ _).
    refine (elv_cpshmap U El w
              (ap (fun r => ((m; (ρ; r)) : elements (Restr Γ φ))) (eissect (El_cofc _) q)) _).
    exact (elv_transport_El _ _ @ elv_transport_El _ _).
  Qed.

End UnglueRestrict.

Arguments unglue_restr {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w.
Arguments unglue_restrict {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w.
