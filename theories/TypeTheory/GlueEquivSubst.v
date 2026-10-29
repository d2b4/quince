(** An equivalence structure on [w : X → Y] gives one on [wσ : Xσ → Yσ]
    for every substitution [σ : Θ → Δ]: the extension along [x] is the
    extension along [σ ∘ x], with the same values. Equations (3) for
    Glue's composition structure need it.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    8.2, Definition 16, pages 20-21, and Theorem 17, page 21 (the
    equations (3) hold for the composition structures).

    Contents:
    1. Fibre paths along a substitution
    2. The substituted equivalence structure

    Layer: TypeTheory.
    Dependencies: GlueEquivStr, PresheafPartialMap, KanSubst, KanStructure,
    KanFamily, KanPiApp, CubeCofibration, CubeSieve, CartesianCube,
    PresheafTypes; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanSubst KanPiApp PresheafPartialMap GlueEquivStr.

Section GlueEquivSubst.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  Context {Δ : Psh} {X Y : CodePsh U El (elements Δ)} (w : CpshMap U El X Y) {Θ : Psh}
    (σ : NatTrans Θ Δ).

  (** * 1. Fibre paths along a substitution *)

  Local Notation Xσ := (psh_ty_mor U El cart_cube σ X).
  Local Notation Yσ := (psh_ty_mor U El cart_cube σ Y).

  (** [wσ], with [w]'s components. *)
  Local Notation wσ := (cpshmap_pre U El (elements_on_nattrans σ) w).

  (** A fibre path for [wσ] along [x] is one for [w] along [σ ∘ x]. *)
  Lemma isfibrepath_push {n : nat} {x : GenEl (cube n)} (xn : IsNaturalEl x)
    {ψ : DSieve (cube n)} {b : PFam Yσ x (ds_top (cube n))} {a : PFam Xσ x ψ}
    {ω : Tube Yσ (wk x) ψ} (e : IsFibrePath wσ b a ω)
    : IsFibrePath w (pfam_push σ Y xn b) (pfam_push σ X xn a)
        (pfam_push σ Y (isnaturalel_restrict (cube_wk n) xn) ω).
  Proof. destruct e as [e0 e1]. exact (e0, e1). Qed.

  (** * 2. The substituted equivalence structure *)

  (** Cohen et al.'s [eν f] at [σ]: the extension along [σ ∘ x]. *)
  Definition eqv_subst (E : EquivStr w) : EquivStr wσ.
  Proof.
    snapply Build_EquivStr.
    - intros n x xn ψ b a ω e.
      exact (pfam_pull σ X (eqv_el E (genel_push σ x) (isnaturalel_push σ xn) ψ
                              (pfam_push σ Y xn b) (pfam_push σ X xn a)
                              (pfam_push σ Y (isnaturalel_restrict _ xn) ω)
                              (isfibrepath_push xn e))).
    - intros n x xn ψ b a ω e.
      exact (pfam_pull σ Y (eqv_path E (genel_push σ x) (isnaturalel_push σ xn) ψ
                              (pfam_push σ Y xn b) (pfam_push σ X xn a)
                              (pfam_push σ Y (isnaturalel_restrict _ xn) ω)
                              (isfibrepath_push xn e))).
    - intros n x xn ψ b a ω e. exact (eqv_el_agree E _ _ _ _ _ _ (isfibrepath_push xn e)).
    - intros n x xn ψ b a ω e. exact (eqv_path_agree E _ _ _ _ _ _ (isfibrepath_push xn e)).
    - intros n x xn ψ b a ω e. exact (eqv_path_fibre E _ _ _ _ _ _ (isfibrepath_push xn e)).
    - intros j n h x xn ψ b a ω e b' a' ω' e' pb pa pw m f hb hb'.
      refine (ap (fun z : PFam X _ _ => z.1 m f hb') (eqv_el_congr E _ _ _ _ _ _ _ _)
              @ eqv_el_uniform E h (genel_push σ x) (isnaturalel_push σ xn) ψ _ _ _
                  (isfibrepath_push xn e)
                  (pfam_push σ Y _ b') (pfam_push σ X _ a') (pfam_push σ Y _ ω')
                  (isfibrepath_push (isnaturalel_restrict h xn) e')
                  pb pa pw m f hb hb').
    - intros j n h x xn ψ b a ω e b' a' ω' e' pb pa pw m f hw hw'.
      refine (ap (fun z : PFam Y _ _ => elv (z.1 m f hw')) (eqv_path_congr E _ _ _ _ _ _ _ _)
              @ eqv_path_uniform E h (genel_push σ x) (isnaturalel_push σ xn) ψ _ _ _
                  (isfibrepath_push xn e)
                  (pfam_push σ Y _ b') (pfam_push σ X _ a') (pfam_push σ Y _ ω')
                  (isfibrepath_push (isnaturalel_restrict h xn) e')
                  pb pa pw m f hw hw').
  Defined. (* data: the substituted extension is computed with *)

  Example eqv_subst_value (E : EquivStr w) {n : nat} (x : GenEl (cube n)) (xn : IsNaturalEl x)
    (ψ : DSieve (cube n)) (b : PFam Yσ x (ds_top (cube n))) (a : PFam Xσ x ψ)
    (ω : Tube Yσ (wk x) ψ) (e : IsFibrePath wσ b a ω) (m : cart_cube)
    (f : hom m (cube n)) (h : ds_holds (ds_top (cube n)) f)
    : (eqv_el (eqv_subst E) x xn ψ b a ω e).1 m f h
      = (eqv_el E (genel_push σ x) (isnaturalel_push σ xn) ψ (pfam_push σ Y xn b)
           (pfam_push σ X xn a) (pfam_push σ Y (isnaturalel_restrict _ xn) ω)
           (isfibrepath_push xn e)).1 m f h
    := idpath.

End GlueEquivSubst.

Arguments isfibrepath_push {_ U El Δ X Y w Θ} σ {n x} xn {ψ b a ω} e.
Arguments eqv_subst {_ U El Δ X Y w Θ} σ E.
