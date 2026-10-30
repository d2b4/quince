(** [unglue] is an equivalence. For a Glue type whose map [w] carries
    an equivalence structure [E] where [φ] holds, and [A] Kan, the map
    [unglue] from [Glue(φ, T, A, w)] to [A] carries an equivalence
    structure: at each natural generalised element its extension is
    [UnglueEquivGlue]'s [b̃] and its path [UnglueEquivFill]'s [α̃], with
    [UnglueEquivUniform]'s laws for their uniformity.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical
    type theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1,
    section 7.2, Theorem 9, page 16 ("The map unglue : B → A is an
    equivalence"), in the form of their Lemma 7: [unglue_eqv] gives, for
    [b̃] and [α̃] on [ψ], extensions to the whole of [x].

    Contents:
    1. The equivalence structure

    Layer: TypeTheory.
    Dependencies: UnglueEquivUniform, UnglueEquivGlue, UnglueEquivFill,
    GlueEquivStr, GlueUnglueNat, PresheafGlueAction, PresheafPartialMap,
    PresheafCofType, KanPiApp, KanStructure, KanFamily,
    CubeCofibration, CubeSieve, CartesianCube, PresheafPiData,
    PresheafCwF, PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanPiApp
  PresheafCofType PresheafPartialMap PresheafGlueAction GlueUnglueNat GlueEquivStr
  UnglueEquivFill UnglueEquivGlue UnglueEquivUniform.

Section UnglueEquiv.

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

  (** * 1. The equivalence structure *)

  (* [w], [K] and [E] are binders, not a section [Context]: under one,
     the statement took 78 seconds (pitfalls, "Universes"). *)

  (** Cohen et al.'s Theorem 9: [unglue] is an equivalence. *)
  Definition unglue_eqv
    {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    : EquivStr (ungl w).
  Proof.
    snapply Build_EquivStr.
    - intros n x xn ψ b a ω e. exact (ug_glue w K E xn b ψ a ω e).
    - intros n x xn ψ b a ω e. exact (uf_path w K E xn b ψ a ω e).
    - intros n x xn ψ b a ω e. exact (ug_glue_g w K E xn b ψ a ω e).
    - intros n x xn ψ b a ω e. exact (uf_path_ω w K E xn b ψ a ω e).
    - intros n x xn ψ b a ω e. exact (ug_fibre_path w K E xn b ψ a ω e).
    - intros j n h x xn ψ b a ω e b' a' ω' e' pb pa pw m f hb hb'.
      exact (ug_glue_uniform w K E h xn b ψ a ω e b' a' ω' e' pb pa pw m f hb hb').
    - intros j n h x xn ψ b a ω e b' a' ω' e' pb pa pw m f hw hw'.
      exact (uf_path_uniform w K E h xn b ψ a ω e b' a' ω' e' pb pa pw m f hw hw').
  Defined. (* data: the extension and the path are computed with *)

  Example unglue_eqv_el
    {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    {n : nat} (x : GenEl (Γ := Γ) (cube n)) (xn : IsNaturalEl x)
    (ψ : DSieve (cube n)) (b : PFam A x (ds_top (cube n))) (a : PFam (glue_ty w) x ψ)
    (ω : Tube A (genel_restrict (cube_wk n) x) ψ) (e : IsFibrePath (ungl w) b a ω)
    : eqv_el (unglue_eqv w K E) x xn ψ b a ω e = ug_glue w K E xn b ψ a ω e
    := idpath.

  Example unglue_eqv_path
    {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    {n : nat} (x : GenEl (Γ := Γ) (cube n)) (xn : IsNaturalEl x)
    (ψ : DSieve (cube n)) (b : PFam A x (ds_top (cube n))) (a : PFam (glue_ty w) x ψ)
    (ω : Tube A (genel_restrict (cube_wk n) x) ψ) (e : IsFibrePath (ungl w) b a ω)
    : eqv_path (unglue_eqv w K E) x xn ψ b a ω e = uf_path w K E xn b ψ a ω e
    := idpath.

End UnglueEquiv.

Arguments unglue_eqv {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w K E.
