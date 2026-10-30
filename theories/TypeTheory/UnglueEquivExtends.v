(** [unglue]'s equivalence structure extends [E]. Where [φ] holds,
    the structure [UnglueEquiv.unglue_eqv w K E] restricted to [Γ, φ]
    has the values of [E]'s outputs, for inputs with the same values:
    at a point of [Γ, φ] the sieve of [UnglueEquivSieve] is the whole
    cube, so [b̃] is the Glue family [t] ([ug_glue_t]) and [α̃] is the
    tube [β] ([uf_path_β]), and these are [E]'s outputs at the lifted
    inputs, which are [E]'s outputs at [x0] read along each map
    ([GlueEquivCongr.eqv_el_shift], [eqv_path_shift]).

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1,
    Appendix B, page 32, footnote 11 ("the proof of Theorem 9 can be
    given such that it extends [f.2] and hence in Corollary 10 we do not
    need the fact that [isEquiv X A f.1] is a proposition").

    Contents:
    1. The extension
    2. The path

    Layer: TypeTheory.
    Dependencies: UnglueEquiv, UnglueEquivGlue, UnglueEquivFill,
    UnglueEquivFam, UnglueEquivSieve, KanAdjustFill, GlueEquivCongr,
    GlueEquivSubst, GlueEquivFam, GlueEquivLift, GlueUnglueNat,
    GlueEquivStr, PresheafGlueAction, PresheafPartialMap,
    PresheafCofType, KanSubst, KanPiApp, KanStructure, KanFamily,
    CubeCofibration, CubeSieve, CartesianCube, PresheafPiData,
    PresheafCwF, PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanPiApp KanSubst
  PresheafCofType PresheafPartialMap PresheafGlueAction GlueUnglueNat GlueEquivStr
  GlueEquivLift GlueEquivSubst GlueEquivCongr GlueEquivFam KanAdjustFill UnglueEquivSieve
  UnglueEquivFam UnglueEquivFill UnglueEquivGlue UnglueEquiv.

Section UnglueEquivExtends.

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
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  #[local] Instance ishprop_El_cofc_extends (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The extension *)

  (** At [x0] in [Γ, φ], [b̃] has the values of [E]'s extension. *)
  Lemma unglue_eqv_extends_el
    {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    {n : nat} (x0 : GenEl (Γ := Restr Γ φ) (cube n)) (x0n : IsNaturalEl x0)
    (ψ : DSieve (cube n)) (b : PFam (psh_ty_mor U El cart_cube (incl Γ φ) A) x0 (ds_top (cube n)))
    (a : PFam (psh_ty_mor U El cart_cube (incl Γ φ) (glue_ty w)) x0 ψ)
    (ω : Tube (psh_ty_mor U El cart_cube (incl Γ φ) A) (wk x0) ψ)
    (e : IsFibrePath (cpshmap_pre U El (elements_on_nattrans (incl Γ φ)) (ungl w)) b a ω)
    (a' : PFam T x0 ψ)
    (e' : IsFibrePath (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)) b a' ω)
    (pa : forall m f h h', elv (a'.1 m f h') = elv (a.1 m f h))
    (m : cart_cube) (f : hom m (cube n)) (h h' : ds_holds (ds_top (cube n)) f)
    : elv ((eqv_el (eqv_subst (incl Γ φ) (unglue_eqv w K E)) x0 x0n ψ b a ω e).1 m f h)
      = elv ((eqv_el E x0 x0n ψ b a' ω e').1 m f h').
  Proof.
    pose (p := El_cofc _ (x0 m f).2).
    refine (ap elv (ug_glue_t w K E _ _ _ _ _ _ m f p h)^ @ _).
    refine (elv_ue_t_val w E _ _ _ _ _ _ f p @ _).
    unshelve refine (eqv_el_shift E f x0n b a' ω e' _ _ idpath _ _ _ _ _ _ _ m (cat_id m) _ _
                     @ _).
    - exact idpath.
    - intros m0 f0. apply path_sigma_hprop. reflexivity.
    - intros m0 f0 q q'. exact (ap (fun z => elv (b.1 m0 (cat_comp f0 f) z)) (path_ishprop _ _)).
    - intros m0 f0 q q'. exact (elv_transport_El _ _ @ (pa _ _ _ _)^).
    - intros m0 f0 q q'. exact (elv_tube_lift U El cofc El_cofc _ _ _ _ _ m0 f0 q' q).
    - exact (elv_pfam _ (id_left f) _ _).
  Qed.

  (** * 2. The path *)

  (** At [x0] in [Γ, φ], [α̃] has the values of [E]'s path. *)
  Lemma unglue_eqv_extends_path
    {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    {n : nat} (x0 : GenEl (Γ := Restr Γ φ) (cube n)) (x0n : IsNaturalEl x0)
    (ψ : DSieve (cube n)) (b : PFam (psh_ty_mor U El cart_cube (incl Γ φ) A) x0 (ds_top (cube n)))
    (a : PFam (psh_ty_mor U El cart_cube (incl Γ φ) (glue_ty w)) x0 ψ)
    (ω : Tube (psh_ty_mor U El cart_cube (incl Γ φ) A) (wk x0) ψ)
    (e : IsFibrePath (cpshmap_pre U El (elements_on_nattrans (incl Γ φ)) (ungl w)) b a ω)
    (a' : PFam T x0 ψ)
    (e' : IsFibrePath (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)) b a' ω)
    (pa : forall m f h h', elv (a'.1 m f h') = elv (a.1 m f h))
    (m : cart_cube) (f : hom m (cube (S n)))
    (h h' : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) f)
    : elv ((eqv_path (eqv_subst (incl Γ φ) (unglue_eqv w K E)) x0 x0n ψ b a ω e).1 m f h)
      = elv ((eqv_path E x0 x0n ψ b a' ω e').1 m f h').
  Proof.
    pose (p := El_cofc _ (x0 m (cat_comp f (cube_wk n))).2).
    refine (ap elv (uf_path_β w K E _ _ _ _ _ _ m f p h)^ @ _).
    refine (elv_transport (fun r => cpsh_ob A (m; r)) _ _ @ _).
    (* [x'] is given by name, or unification reads it from the line *)
    unshelve refine (eqv_path_shift E (cat_comp f (cube_wk n)) x0n b a' ω e'
                       (x' := cof_lift U El cofc El_cofc φ (isnaturalel_push (incl Γ φ) x0n)
                                (cat_comp f (cube_wk n)) p)
                       _ _ idpath _ _ _ _ _ _ _ m (line_at_name f) _ _ @ _).
    - exact idpath.
    - intros m0 f0. apply path_sigma_hprop. reflexivity.
    - intros m0 f0 q q'. exact (ap (fun z => elv (b.1 m0 _ z)) (path_ishprop _ _)).
    - intros m0 f0 q q'. exact (elv_transport_El _ _ @ (pa _ _ _ _)^).
    - intros m0 f0 q q'. exact (elv_tube_lift U El cofc El_cofc _ _ _ _ _ m0 f0 q' q).
    - exact (elv_pfam _ (line_at_name_lift f) _ _).
  Qed.

End UnglueEquivExtends.

Arguments unglue_eqv_extends_el {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
  Γ φ T A} w K E {n} x0 x0n ψ b a ω e a' e' pa m f h h'.
Arguments unglue_eqv_extends_path {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
  Γ φ T A} w K E {n} x0 x0n ψ b a ω e a' e' pa m f h h'.
