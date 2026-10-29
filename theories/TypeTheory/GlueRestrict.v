(** Glue restricted to [Γ, φ] is [T], for any cofibration [φ], in the
    presheaf model over the Cartesian cubes. At a point of [Γ, φ] the
    Glue code is [T]'s, since [φ] holds there ([glue_code_at_true]), and
    the Glue action between two such points is [T]'s along the lifted
    arrow ([glue_mor_at_true]); codes forming a set, the two presheaves
    of codes are equal.

    Original over PresheafGlueFibre and GlueFamPartial, following Cohen,
    Coquand, Huber and Mörtberg, "Cubical type theory: a constructive
    interpretation of the univalence axiom", TYPES 2015, arXiv
    1611.02108v1, section 6.1, Figure 4, p. 13: [Γ ⊢ Glue [1_F ↦ (T, f)]
    A = T], read here under [φ] rather than at [φ = 1];
    [PresheafGlueTop] has the case [φ = 1] of the context.

    Contents:
    1. The codes
    2. The path of types

    Layer: TypeTheory.
    Dependencies: GlueFamPartial, PresheafGlueAction, PresheafGlueFibre,
    PresheafPartialMap, PresheafCofType, PresheafUniverse, KanPiApp,
    PresheafPiData, CubeSieve, CartesianCube, PresheafCwF,
    PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  PresheafUniverse CartesianCube CubeSieve KanPiApp PresheafCofType PresheafPartialMap
  PresheafGlueFibre PresheafGlueAction GlueFamPartial.

Section GlueRestrict.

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

  #[local] Instance ishprop_El_cofc_restrict (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (* [w] is a binder of each declaration, not a [Context] variable
     (pitfalls, "Universes"). *)

  (** * 1. The codes *)

  (** At a point of [Γ, φ], the Glue code is [T]'s. *)
  Definition glue_restrict_code {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) (e : elements (Restr Γ φ))
    : cpsh_ob (psh_ty_mor U El cart_cube (incl Γ φ) (glue_ty w)) e = cpsh_ob T e.
  Proof.
    destruct e as [c [ρ q]].
    exact (glue_code_at_true U El cofc El_cofc pshpic El_pshpic sigc idc w (c; ρ) _ idpath
             (El_cofc _ q)
           @ ap (fun q' => cpsh_ob T (c; (ρ; q'))) (eissect (El_cofc _) q)).
  Defined. (* data: Glue elements are moved along it *)

  (** Moved along it, a Glue element keeps its value. *)
  Example glue_restrict_code_elv {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) (e : elements (Restr Γ φ))
    (u : El (cpsh_ob (psh_ty_mor U El cart_cube (incl Γ φ) (glue_ty w)) e))
    : elv (U := U) (El := El) (transport El (glue_restrict_code w e) u)
      = elv (U := U) (El := El) u
    := elv_transport_El (glue_restrict_code w e) u.

  (** * 2. The path of types *)

  (** [Glue [φ ↦ (T, w)] A] restricted to [Γ, φ] is [T]. *)
  Lemma glue_restrict {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A)
    : psh_ty_mor U El cart_cube (incl Γ φ) (glue_ty w) = T.
  Proof.
    refine (path_codepsh_pointwise U El _ T (glue_restrict_code w) _).
    intros [c [ρ q]] [c' [ρ' q']] f u. apply elv_inj.
    refine (elv_transport_El _ _ @ _).
    refine (glue_mor_at_true w _ _ idpath _ idpath (El_cofc _ q) (El_cofc _ q') u @ _).
    unshelve refine (elv_cpsh_mor T (ap (fun z => (ρ; z)) (eissect (El_cofc _) q))
                       (ap (fun z => (ρ'; z)) (eissect (El_cofc _) q')) _ f _ _).
    2: exact (elv_transport_El _ _ @ (elv_transport_El _ _)^).
    reflexivity.
  Qed.

End GlueRestrict.

Arguments glue_restrict_code {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w e.
Arguments glue_restrict {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w.
