(** [Glue(1, T, A, w) = T] as types, in the presheaf model over the
    Cartesian cubes. Where the cofibration is [1], [Γ, 1] is [Γ]: the
    inclusion has a section [ρ ↦ (ρ, 1 = 1)], and the two are inverse as
    natural transformations. Glue at [1] is then [T] read along the
    section, with the same codes and actions, and restricting it back
    along the inclusion gives [T] itself.

    Original over PresheafGlueAction, following Cohen, Coquand, Huber
    and Mörtberg, "Cubical type theory: a constructive interpretation
    of the univalence axiom", TYPES 2015, arXiv 1611.02108v1, section
    8.2, "Semantic glueing", equations (3), p. 20: "Note that we get
    [Glue_Γ(1_F, T, A, w) = T]". The second of equations (3),
    stability under substitution, is not here.

    Contents:
    1. Γ, 1 is Γ
    2. Glue at 1

    Layer: TypeTheory.
    Dependencies: CwF, PresheafTypes, PresheafCwF, PresheafPiData,
    CartesianCube, CubeSieve, PresheafCofType, PresheafPartialMap,
    PresheafGlueFibre, PresheafGlueAction; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, Yoneda; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve PresheafCofType PresheafPartialMap PresheafGlueFibre
  PresheafGlueAction.

Section GlueTop.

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
  Local Notation CofTy := (psh_cof_ty U El cofc El_cofc).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).

  #[local] Instance ishprop_El_cofc_top (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 1. Γ, 1 is Γ *)

  (** [ρ ↦ (ρ, 1 = 1)], a section of the inclusion [Γ, 1 → Γ]. *)
  Definition restrict_top_sec (Γ : Psh) : NatTrans Γ (Restr Γ (cof_top Γ)).
  Proof.
    srefine (Build_NatTrans _ _ Γ (Restr Γ (cof_top Γ))
               (fun c ρ => (ρ; (El_cofc true)^-1 idpath)) _).
    intros c d u. apply path_forall; intro ρ.
    snapply path_sigma; [reflexivity | apply path_ishprop].
  Defined. (* data: its components are computed with *)

  Example restrict_top_sec_component (Γ : Psh) (c : opposite cart_cube) (ρ : Γ c)
    : restrict_top_sec Γ c ρ = (ρ; (El_cofc true)^-1 idpath) := idpath.

  Lemma restrict_top_sec_incl (Γ : Psh)
    : nattrans_comp (restrict_top_sec Γ) (incl Γ (cof_top Γ)) = nattrans_id Γ.
  Proof. apply path_nattrans; intro c. reflexivity. Qed.

  Lemma restrict_top_incl_sec (Γ : Psh)
    : nattrans_comp (incl Γ (cof_top Γ)) (restrict_top_sec Γ)
      = nattrans_id (Restr Γ (cof_top Γ)).
  Proof.
    apply path_nattrans; intro c. apply path_forall; intros [ρ x].
    snapply path_sigma; [reflexivity | apply path_ishprop].
  Qed.

  (** * 2. Glue at 1 *)

  (** [Glue(1, T, A, w) = T], read in [Γ] along the section. *)
  Lemma glue_ty_top {Γ : Psh} {T : Ty (Restr Γ (cof_top Γ))} {A : Ty Γ}
    (w : PshPartialMap (cof_top Γ) T A)
    : glue_ty w = psh_ty_mor U El cart_cube (restrict_top_sec Γ) T.
  Proof.
    unshelve refine (path_codepsh U El (glue_ty w)
                       (psh_ty_mor U El cart_cube (restrict_top_sec Γ) T) idpath _).
    intros a b f u. cbn.
    apply (ap (fun m => cpsh_mor T m u)). apply path_elem_mor. reflexivity.
  Qed.

  (** [Glue(1, T, A, w) = T] in [Γ, 1]. *)
  Lemma glue_ty_top_incl {Γ : Psh} {T : Ty (Restr Γ (cof_top Γ))} {A : Ty Γ}
    (w : PshPartialMap (cof_top Γ) T A)
    : psh_ty_mor U El cart_cube (incl Γ (cof_top Γ)) (glue_ty w) = T.
  Proof.
    refine (ap (psh_ty_mor U El cart_cube (incl Γ (cof_top Γ))) (glue_ty_top w) @ _).
    change (ty_subst Ty (incl Γ (cof_top Γ) : hom (A := presheaf_precategory cart_cube) _ _)
              (ty_subst Ty (restrict_top_sec Γ : hom (A := presheaf_precategory cart_cube) _ _) T)
            = T).
    refine ((ty_subst_comp Ty _ _ T)^ @ _).
    refine (_ @ ty_subst_id Ty T).
    apply (ap (fun k => ty_subst Ty k T)). exact (restrict_top_incl_sec Γ).
  Qed.

End GlueTop.
