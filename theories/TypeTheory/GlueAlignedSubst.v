(** The aligned Kan structure on a Glue type along a substitution. For
    [σ : Δ → Γ], [GlueAligned.glue_kan_aligned w K E KT] restricted
    along [σ] and carried along [glue_ty_subst] is [glue_kan_aligned] of
    [w[σ]], [K] restricted along [σ], [glue_eqv_subst σ w E] and [KT]
    restricted along [σ⁺] ([glue_kan_aligned_subst]). The aligned
    structure is [kan_adjust] of [glue_kan], so
    [KanAdjustSubst.kan_adjust_subst_along] and
    [GlueKanSubst.glue_kan_subst] give it, once [T]'s structure carried
    to Glue restricted to [Δ, φσ] is compared with [KT]'s
    ([glue_kan_restr_subst]): the two are transports of [KT[σ⁺]] along
    paths between the same types, which are equal since types form a
    set.

    Original over GlueAligned, GlueKanSubst and KanAdjustSubst,
    following Cohen, Coquand, Huber and Mörtberg, "Cubical type theory:
    a constructive interpretation of the univalence axiom", TYPES 2015,
    arXiv 1611.02108v1, section 8.2, equations (3), p. 20, and Theorem
    17, p. 21: Glue's composition structure satisfies equations (3), so
    is stable under substitution. Here that is the aligned structure of
    Angiuli et al., MSCS 31(4) (2021), section 2.11, page 449.

    Contents:
    1. The structure on the restriction to [φ] along [σ]
    2. The aligned structure along the substitution

    Layer: TypeTheory.
    Dependencies: GlueKanSubst, GlueAligned, KanAdjustSubst, KanAdjust,
    GlueRestrict, GlueKan, GlueDataSubst, PresheafGlueSubst,
    PresheafPartialMapSubst, GlueEquivStr, GlueUnglueNat,
    PresheafGlueAction, PresheafPartialMap, PresheafCofType, KanSubst,
    KanStructure, KanFamily, CubeCofibration, CubeSieve, CartesianCube,
    PresheafPiData, PresheafCwF, PresheafTypes, CwF; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements,
    Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData CartesianCube
  CubeSieve CubeCofibration KanFamily KanStructure KanSubst PresheafCofType PresheafPartialMap
  PresheafGlueAction GlueUnglueNat GlueEquivStr PresheafPartialMapSubst PresheafGlueSubst
  GlueDataSubst GlueKan GlueRestrict KanAdjust KanAdjustSubst GlueAligned GlueKanSubst.

Section GlueAlignedSubst.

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
  Local Notation rmor := (psh_restrict_mor U El cofc El_cofc).
  Local Notation glue_restrict := (glue_restrict (pshpic := pshpic) (El_pshpic := El_pshpic)
    (sigc := sigc) (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).

  (** * 1. The structure on the restriction to [φ] along [σ] *)

  (** [KT] carried to Glue restricted to [Δ, φσ], from [KT] along [σ⁺],
      is [GlueAligned.glue_kan_restr w KT] restricted along [σ⁺] and
      carried along [glue_ty_subst]. *)
  Lemma glue_kan_restr_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (KT : KanStr T)
    : transport KanStr (ap (psh_ty_mor U El cart_cube (incl Δ (nattrans_comp σ φ)))
                          (glue_ty_subst σ w))
        (kan_restr_subst σ φ (glue_kan_restr w KT))
      = glue_kan_restr (partial_map_subst σ w) (kan_subst (rmor σ φ) T KT).
  Proof.
    unfold kan_restr_subst, glue_kan_restr.
    rewrite kan_subst_transport, <- !transport_pp.
    exact (ap (fun p => transport KanStr p _) (path_ishprop _ _)).
  Qed.

  (** * 2. The aligned structure along the substitution *)

  Theorem glue_kan_aligned_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    (KT : KanStr T)
    : transport KanStr (glue_ty_subst σ w) (kan_subst σ (glue_ty w) (glue_kan_aligned w K E KT))
      = glue_kan_aligned (partial_map_subst σ w) (kan_subst σ A K) (glue_eqv_subst σ w E)
          (kan_subst (rmor σ φ) T KT).
  Proof.
    refine (ap (transport KanStr _) (kan_adjust_subst_along σ φ _ _)
            @ kan_adjust_transport _ _ _ _ @ _).
    exact (ap011 (kan_adjust U El cofc El_cofc _) (glue_kan_subst σ w K E)
             (glue_kan_restr_subst σ w KT)).
  Qed.

End GlueAlignedSubst.

Arguments glue_kan_restr_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ}
  σ {φ T A} w KT.
Arguments glue_kan_aligned_subst
  {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ {φ T A} w K E KT.
