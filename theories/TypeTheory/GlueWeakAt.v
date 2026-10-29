(** Weak glueing uniform at a line only pointwise equal to a restriction.
    [GlueWeak.weak_glue_uniform] and [GlueEquivLaws.ge_t_uniform] compare
    inputs over [x] with inputs over exactly [genel_restrict h x]; a
    restricted composition problem in Glue has its end at a line only
    pointwise equal to that, and its cofibration only equal to
    [ds_pull ψ h]. Over any such line, weak glueing with the extension
    of [GlueEquivFam] has the values of the unrestricted one at the
    composed maps, by funext and path induction on the line.

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.11, page 449 (uniformity of [wglue] under
    substitution).

    Contents:
    1. Uniformity at a pointwise equal line

    Layer: TypeTheory.
    Dependencies: GlueEquivLaws, GlueEquivFam, GlueWeak, GlueEquivStr,
    GlueUnglueNat, PresheafGlueAction, PresheafPartialMap,
    PresheafCofType, KanPiApp, KanStructure, KanFamily, CubeCofibration,
    CubeSieve, CartesianCube, PresheafPiData, PresheafCwF,
    PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData
  CartesianCube CubeSieve CubeCofibration KanFamily KanStructure KanPiApp
  PresheafCofType PresheafPartialMap PresheafGlueAction GlueUnglueNat GlueEquivStr GlueWeak
  GlueEquivFam GlueEquivLaws.

Section GlueWeakAt.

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

  (** * 1. Uniformity at a pointwise equal line *)

  Section At.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A) (K : KanStr A)
      (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
      {j n : nat} (h : hom (cube j) (cube n)) {x : GenEl (Γ := Γ) (cube n)} (xn : IsNaturalEl x)
      (b : PFam A x (ds_top (cube n))) (ψ : DSieve (cube n)) (g : PFam (glue_ty w) x ψ)
      (gb : PAgree (A := A) (pfam_map (ungl w) g) b)
      {x' : GenEl (Γ := Γ) (cube j)} (xn' : IsNaturalEl x')
      (px : forall (m : cart_cube) (f : hom m (cube j)), x m (cat_comp f h) = x' m f)
      (b' : PFam A x' (ds_top (cube j))) {ψ' : DSieve (cube j)} (eψ : ds_pull ψ h = ψ')
      (g' : PFam (glue_ty w) x' ψ') (gb' : PAgree (A := A) (pfam_map (ungl w) g') b')
      (hb : forall m f p p', elv (b'.1 m f p') = elv (b.1 m (cat_comp f h) p))
      (hg : forall m f p p', elv (g'.1 m f p') = elv (g.1 m (cat_comp f h) p)).

    (** Inputs over [x'] whose values are those of inputs over [x] at
        the composed maps glue to the value at the composed maps. *)
    Lemma weak_glue_ge_uniform (m : cart_cube) (f : hom m (cube j))
      (u : ds_holds (ds_top (cube n)) (cat_comp f h)) (u' : ds_holds (ds_top (cube j)) f)
      : elv ((weak_glue w K xn' b' ψ' g' gb' (ge_t w E xn' b' ψ' g' gb')
                (ge_tube w E xn' b' ψ' g' gb') (ge_fibre_path w E xn' b' ψ' g' gb')
                (ge_tube_g w E xn' b' ψ' g' gb')).1 m f u')
        = elv ((weak_glue w K xn b ψ g gb (ge_t w E xn b ψ g gb) (ge_tube w E xn b ψ g gb)
                  (ge_fibre_path w E xn b ψ g gb) (ge_tube_g w E xn b ψ g gb)).1 m (cat_comp f h) u).
    Proof.
      assert (P : genel_restrict h x = x').
      { apply path_forall; intro m0. apply path_forall; intro f0. exact (px m0 f0). }
      clear px. destruct P, eψ, (path_ishprop (isnaturalel_restrict h xn) xn').
      pose (hb0 := fun m0 f0 p p' => elv_inj (hb m0 f0 p p')).
      pose (hg0 := fun m0 f0 p p' => elv_inj (hg m0 f0 p p')).
      exact (ap elv (weak_glue_uniform w K h xn b ψ g gb _ _ _ _ b' g' gb' _ _ _ _ hb0 hg0
                       (ge_t_uniform w E h xn b ψ g gb b' g' gb' hb0 hg0)
                       (ge_tube_uniform w E h xn b ψ g gb b' g' gb' hb0 hg0) m f u u')).
    Qed.

  End At.

End GlueWeakAt.

Arguments weak_glue_ge_uniform {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w K E {j n} h {x} xn b ψ g gb {x'} xn' px b' {ψ'} eψ g' gb' hb hg m f u u'.
