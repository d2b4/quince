(** [unglue]'s equivalence structure extends [E]. Restricted to
    [Γ, φ] along [incl] and carried along the path of types
    [GlueRestrict.glue_restrict] and the path of maps
    [UnglueRestrict.unglue_restrict], the structure
    [UnglueEquiv.unglue_eqv w K E] is [E] itself
    ([unglue_eqv_restrict]): both have the same extensions and paths
    ([GlueAlignedPath.path_equivstr]), which [UnglueEquivExtends]
    computes pointwise.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1,
    Appendix B, page 32, footnote 11 ("the proof of Theorem 9 can be
    given such that it extends [f.2] and hence in Corollary 10 we do not
    need the fact that [isEquiv X A f.1] is a proposition"). The
    source's equation is strict; here it is a path of structures over
    the paths of types and maps.

    Contents:
    1. The restricted structure

    Layer: TypeTheory.
    Dependencies: UnglueEquivExtends, UnglueRestrict, UnglueEquiv,
    GlueRestrict, GlueAlignedPath, EquivStrTransport, CpshMapJoin,
    GlueEquivSubst, GlueEquivStr, GlueUnglueNat, PresheafGlueAction,
    PresheafPartialMap, PresheafCofType, KanPiApp, KanStructure,
    KanFamily, CubeSieve, CartesianCube, PresheafPiData, PresheafCwF,
    PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve KanFamily KanStructure KanPiApp PresheafCofType PresheafPartialMap
  PresheafGlueAction GlueUnglueNat GlueEquivStr GlueEquivSubst CpshMapJoin EquivStrTransport
  GlueAlignedPath GlueRestrict UnglueEquiv UnglueRestrict UnglueEquivExtends.

Section UnglueEquivRestrict.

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

  Local Notation glue_restrict := (glue_restrict (U := U) (El := El) (cofc := cofc)
    (El_cofc := El_cofc) (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).
  Local Notation unglue_restrict := (unglue_restrict (U := U) (El := El) (cofc := cofc)
    (El_cofc := El_cofc) (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The restricted structure *)

  (** Cohen et al.'s [Γ, φ ⊢ unglue_eqv = f.2], as footnote 11 has it. *)
  Theorem unglue_eqv_restrict
    {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    : transport EquivStr (unglue_restrict w)
        (equivstr_transport U El (glue_restrict w) idpath
           (eqv_subst (incl Γ φ) (unglue_eqv w K E)))
      = E.
  Proof.
    apply (path_equivstr U El); intros n x xn ψ b a ω e m f h; apply elv_inj.
    - refine (ap (fun t => elv (t.1 m f h))
                (fst (eqv_el_map_path U El (unglue_restrict w) _ x xn ψ b a ω e)) @ _).
      refine (elv_eqv_el_transport U El (glue_restrict w) idpath _ x xn ψ b a ω _ m f h @ _).
      refine (unglue_eqv_extends_el w K E x xn ψ b _ ω _ a e _ m f h h).
      intros m0 f0 q q'. exact (elv_pfam a idpath q' q @ (elv_pfam_ty U El _ a m0 f0 q)^).
    - refine (ap (fun t => elv (t.1 m f h))
                (snd (eqv_el_map_path U El (unglue_restrict w) _ x xn ψ b a ω e)) @ _).
      refine (elv_eqv_path_transport U El (glue_restrict w) idpath _ x xn ψ b a ω _ m f h @ _).
      refine (unglue_eqv_extends_path w K E x xn ψ b _ ω _ a e _ m f h h).
      intros m0 f0 q q'. exact (elv_pfam a idpath q' q @ (elv_pfam_ty U El _ a m0 f0 q)^).
  Qed.

End UnglueEquivRestrict.

Arguments unglue_eqv_restrict {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
  Γ φ T A} w K E.
