(** The aligned Kan structure on a Glue type. From a Kan structure on
    [A], an equivalence structure on [w] and a Kan structure [KT] on
    [T], [adjust_com] ([KanAdjust]) applied to the incoherent structure
    [glue_kan] and to [KT], carried to Glue restricted to [Γ, φ] along
    the path of [GlueRestrict], gives a Kan structure on Glue whose
    restriction to [Γ, φ] is [KT]: the composite of a Glue problem along
    a line lying in [φ] is [T]'s.

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.11, page 449: [com_Glue := icom_G [β ↦ z.t,
    ∀z.α ↦ z'.com_T^{z→z'}(β ↦ z.t)(b)](b)], "adjust_com (Section 2.7)
    applied to a total and a partial composition structure". Cohen,
    Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Theorem 17, p. 21,
    align the same way.

    Contents:
    1. The aligned structure
    2. Its restriction to [Γ, φ]

    Layer: TypeTheory.
    Dependencies: KanAdjust, GlueRestrict, GlueKan, GlueEquivStr,
    GlueUnglueNat, PresheafGlueAction, PresheafPartialMap,
    PresheafCofType, KanSubst, KanStructure, KanFamily,
    CubeCofibration, CubeSieve, CartesianCube, PresheafPiData,
    PresheafCwF, PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanSubst PresheafCofType
  PresheafPartialMap PresheafGlueAction GlueUnglueNat GlueEquivStr GlueKan GlueRestrict
  KanAdjust.

Section GlueAligned.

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
  Local Notation glue_restrict := (glue_restrict (pshpic := pshpic) (El_pshpic := El_pshpic)
    (sigc := sigc) (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).

  (* [w] is a binder of each declaration, not a [Context] variable
     (pitfalls, "Universes"). *)

  (** * 1. The aligned structure *)

  (** [KT] carried to Glue restricted to [Γ, φ]. *)
  Definition glue_kan_restr {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) (KT : KanStr T)
    : KanStr (psh_ty_mor U El cart_cube (incl Γ φ) (glue_ty w))
    := transport KanStr (glue_restrict w)^ KT.

  Example glue_kan_restr_back {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) (KT : KanStr T)
    : transport KanStr (glue_restrict w) (glue_kan_restr w KT) = KT
    := transport_pV KanStr (glue_restrict w) KT.

  (** [adjust_com] of [glue_kan] by [KT]. *)
  Definition glue_kan_aligned {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    (KT : KanStr T) : KanStr (glue_ty w)
    := kan_adjust U El cofc El_cofc φ (glue_kan w K E) (glue_kan_restr w KT).

  (** Its composite is [glue_kan]'s, with the tube extended on [∀z. φ]
      by [KT]'s composites. *)
  Example glue_kan_aligned_comp {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    (KT : KanStr T) {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    (r r' : dim_term n) (β : DSieve (cube n)) (t : Tube (glue_ty w) x β)
    (b : Cap (glue_ty w) x r) (a : PAgree (A := glue_ty w) t b)
    : kan_comp (glue_kan_aligned w K E KT) x xn r r' β t b a
      = kan_comp (glue_kan w K E) x xn r r' (ds_or β (ds_forall (cof_sieve φ xn)))
          (kadj_tube U El cofc El_cofc φ (glue_kan_restr w KT) xn r β t b a) b
          (kadj_agree U El cofc El_cofc φ (glue_kan_restr w KT) xn r β t b a)
    := idpath.

  (** * 2. Its restriction to [Γ, φ] *)

  (** Restricted to [Γ, φ] and read in [T], the aligned structure is
      [KT]. *)
  Theorem glue_kan_aligned_restrict {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    (KT : KanStr T)
    : transport KanStr (glue_restrict w)
        (kan_subst (incl Γ φ) (glue_ty w) (glue_kan_aligned w K E KT))
      = KT.
  Proof.
    refine (ap (transport KanStr (glue_restrict w))
              (kan_adjust_subst U El cofc El_cofc φ (glue_kan w K E) (glue_kan_restr w KT))
            @ _).
    exact (glue_kan_restr_back w KT).
  Qed.

End GlueAligned.

Arguments glue_kan_restr {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w KT.
Arguments glue_kan_aligned {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w K E KT.
Arguments glue_kan_aligned_restrict
  {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w K E KT.
