(** The outputs of an equivalence structure depend only on the values
    of its inputs: at pointwise equal generalised elements, inputs with
    equal values give outputs with equal values, and at an element equal
    to [x h], inputs with the values of [x]'s at the composed maps give
    the values of [x]'s outputs at the composed maps. The second is the
    structure's uniformity, freed from the restricted element itself.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    8.2, Definition 16, pages 20-21 (the uniformity [eν f = eν(ρf, φf,
    bf, af, ωf)]).

    Contents:
    1. Outputs at equal and at restricted inputs

    Layer: TypeTheory.
    Dependencies: GlueEquivStr, KanPiApp, KanStructure, KanFamily,
    CubeCofibration, CubeSieve, CartesianCube, PresheafTypes; Categories
    Category, Functor, Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanPiApp PresheafPartialMap GlueEquivStr.

(** * 1. Outputs at equal and at restricted inputs *)

Section EquivOutputs.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  Context {Δ : Psh} {X Y : CodePsh U El (elements Δ)} {w : CpshMap U El X Y} (E : EquivStr w).

  (** Equal elements with inputs of equal values have outputs of equal values. *)
  Lemma eqv_el_elv {n : nat} {x x' : GenEl (Γ := Δ) (cube n)} (xn : IsNaturalEl x)
    (xn' : IsNaturalEl x') (px : forall m f, x m f = x' m f) {ψ ψ' : DSieve (cube n)}
    (pψ : ψ = ψ') (b : PFam Y x (ds_top (cube n))) (a : PFam X x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω) (b' : PFam Y x' (ds_top (cube n))) (a' : PFam X x' ψ')
    (ω' : Tube Y (wk x') ψ') (e' : IsFibrePath w b' a' ω')
    (hb : forall m f p p', elv (b.1 m f p) = elv (b'.1 m f p'))
    (ha : forall m f p p', elv (a.1 m f p) = elv (a'.1 m f p'))
    (hω : forall m f p p', elv (ω.1 m f p) = elv (ω'.1 m f p'))
    (m : cart_cube) (f : hom m (cube n)) (p p' : ds_holds (ds_top (cube n)) f)
    : elv ((eqv_el E x xn ψ b a ω e).1 m f p) = elv ((eqv_el E x' xn' ψ' b' a' ω' e').1 m f p').
  Proof.
    destruct (path_forall x x' (fun m => path_forall _ _ (px m))), pψ.
    destruct (path_pfam b b' (fun m f p => elv_inj (hb m f p p))).
    destruct (path_pfam a a' (fun m f p => elv_inj (ha m f p p))).
    destruct (path_pfam (A := Y) ω ω' (fun m f p => elv_inj (hω m f p p))).
    destruct (path_ishprop e e'), (path_ishprop xn xn'), (path_ishprop p p').
    reflexivity.
  Qed.

  Lemma eqv_path_elv {n : nat} {x x' : GenEl (Γ := Δ) (cube n)} (xn : IsNaturalEl x)
    (xn' : IsNaturalEl x') (px : forall m f, x m f = x' m f) {ψ ψ' : DSieve (cube n)}
    (pψ : ψ = ψ') (b : PFam Y x (ds_top (cube n))) (a : PFam X x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w b a ω) (b' : PFam Y x' (ds_top (cube n))) (a' : PFam X x' ψ')
    (ω' : Tube Y (wk x') ψ') (e' : IsFibrePath w b' a' ω')
    (hb : forall m f p p', elv (b.1 m f p) = elv (b'.1 m f p'))
    (ha : forall m f p p', elv (a.1 m f p) = elv (a'.1 m f p'))
    (hω : forall m f p p', elv (ω.1 m f p) = elv (ω'.1 m f p'))
    (m : cart_cube) (f : hom m (cube (S n)))
    (p p' : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) f)
    : elv ((eqv_path E x xn ψ b a ω e).1 m f p)
      = elv ((eqv_path E x' xn' ψ' b' a' ω' e').1 m f p').
  Proof.
    destruct (path_forall x x' (fun m => path_forall _ _ (px m))), pψ.
    destruct (path_pfam b b' (fun m f p => elv_inj (hb m f p p))).
    destruct (path_pfam a a' (fun m f p => elv_inj (ha m f p p))).
    destruct (path_pfam (A := Y) ω ω' (fun m f p => elv_inj (hω m f p p))).
    destruct (path_ishprop e e'), (path_ishprop xn xn'), (path_ishprop p p').
    reflexivity.
  Qed.

  (** At an element equal to [x h], with inputs of the values of [x]'s at
      the composed maps, the outputs are [x]'s at the composed maps. *)
  Lemma eqv_el_shift {j n : nat} (h : hom (cube j) (cube n)) {x : GenEl (Γ := Δ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)} (b : PFam Y x (ds_top (cube n)))
    (a : PFam X x ψ) (ω : Tube Y (wk x) ψ) (e : IsFibrePath w b a ω)
    {x' : GenEl (Γ := Δ) (cube j)} (xn' : IsNaturalEl x')
    (px : forall m f, x' m f = x m (cat_comp f h)) {ψ' : DSieve (cube j)}
    (pψ : ψ' = ds_pull ψ h) (b' : PFam Y x' (ds_top (cube j))) (a' : PFam X x' ψ')
    (ω' : Tube Y (wk x') ψ') (e' : IsFibrePath w b' a' ω')
    (hb : forall m f p p', elv (b'.1 m f p') = elv (b.1 m (cat_comp f h) p))
    (ha : forall m f p p', elv (a'.1 m f p') = elv (a.1 m (cat_comp f h) p))
    (hω : forall m f p p', elv (ω'.1 m f p') = elv (ω.1 m (cat_comp f (cube_lift h)) p))
    (m : cart_cube) (f : hom m (cube j)) (p : ds_holds (ds_top (cube n)) (cat_comp f h))
    (p' : ds_holds (ds_top (cube j)) f)
    : elv ((eqv_el E x' xn' ψ' b' a' ω' e').1 m f p')
      = elv ((eqv_el E x xn ψ b a ω e).1 m (cat_comp f h) p).
  Proof.
    destruct (path_forall (genel_restrict h x) x' (fun m => path_forall _ _ (fun f => (px m f)^))),
      pψ^.
    destruct (path_ishprop (isnaturalel_restrict h xn) xn').
    apply ap. apply (eqv_el_uniform E h x xn ψ b a ω e b' a' ω' e').
    - intros m0 f0 q q'. exact (elv_inj (hb m0 f0 q q')).
    - intros m0 f0 q q'. exact (elv_inj (ha m0 f0 q q')).
    - intros m0 f0 q q'. exact (hω m0 f0 q q').
  Qed.

  Lemma eqv_path_shift {j n : nat} (h : hom (cube j) (cube n)) {x : GenEl (Γ := Δ) (cube n)}
    (xn : IsNaturalEl x) {ψ : DSieve (cube n)} (b : PFam Y x (ds_top (cube n)))
    (a : PFam X x ψ) (ω : Tube Y (wk x) ψ) (e : IsFibrePath w b a ω)
    {x' : GenEl (Γ := Δ) (cube j)} (xn' : IsNaturalEl x')
    (px : forall m f, x' m f = x m (cat_comp f h)) {ψ' : DSieve (cube j)}
    (pψ : ψ' = ds_pull ψ h) (b' : PFam Y x' (ds_top (cube j))) (a' : PFam X x' ψ')
    (ω' : Tube Y (wk x') ψ') (e' : IsFibrePath w b' a' ω')
    (hb : forall m f p p', elv (b'.1 m f p') = elv (b.1 m (cat_comp f h) p))
    (ha : forall m f p p', elv (a'.1 m f p') = elv (a.1 m (cat_comp f h) p))
    (hω : forall m f p p', elv (ω'.1 m f p') = elv (ω.1 m (cat_comp f (cube_lift h)) p))
    (m : cart_cube) (f : hom m (cube (S j)))
    (p : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) (cat_comp f (cube_lift h)))
    (p' : ds_holds (ds_pull (ds_top (cube j)) (cube_wk j)) f)
    : elv ((eqv_path E x' xn' ψ' b' a' ω' e').1 m f p')
      = elv ((eqv_path E x xn ψ b a ω e).1 m (cat_comp f (cube_lift h)) p).
  Proof.
    destruct (path_forall (genel_restrict h x) x' (fun m => path_forall _ _ (fun f => (px m f)^))),
      pψ^.
    destruct (path_ishprop (isnaturalel_restrict h xn) xn').
    apply (eqv_path_uniform E h x xn ψ b a ω e b' a' ω' e').
    - intros m0 f0 q q'. exact (elv_inj (hb m0 f0 q q')).
    - intros m0 f0 q q'. exact (elv_inj (ha m0 f0 q q')).
    - intros m0 f0 q q'. exact (hω m0 f0 q q').
  Qed.

End EquivOutputs.

Arguments eqv_el_elv {_ U El Δ X Y w} E {n x x'} xn xn' px {ψ ψ'} pψ b a ω e b' a' ω' e' hb ha hω
  m f p p'.
Arguments eqv_path_elv {_ U El Δ X Y w} E {n x x'} xn xn' px {ψ ψ'} pψ b a ω e b' a' ω' e' hb ha
  hω m f p p'.
Arguments eqv_el_shift {_ U El Δ X Y w} E {j n} h {x} xn {ψ} b a ω e {x'} xn' px {ψ'} pψ b' a' ω'
  e' hb ha hω m f p p'.
Arguments eqv_path_shift {_ U El Δ X Y w} E {j n} h {x} xn {ψ} b a ω e {x'} xn' px {ψ'} pψ b' a'
  ω' e' hb ha hω m f p p'.
