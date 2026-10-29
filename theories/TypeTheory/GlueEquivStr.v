(** Equivalence structures on a natural map of codes [w : X → Y] over a
    cubical set, the data that makes Glue along [w] a Kan type. At a
    natural generalised element [x] of [[n]], given a total element [b]
    of [Y], a partial element [a] of [X] on [ψ] and a partial path [ω]
    on [ψ] from [w a] to [b], an equivalence structure gives a total
    element of [X] extending [a] and a total path from its image to [b]
    extending [ω], uniformly in [[n]]. A path over [x] is a tube over
    the degenerate line [x ∘ wk], whose last name is the path's.

    Uniformity is stated as a relation: inputs whose values are those
    of other inputs at the composed maps give outputs whose values are
    those of the other outputs. Inputs are determined by their values,
    so this is the uniformity [e f = e(ρf, ψf, bf, af, ωf)] of the
    source, without moving a tube to the restricted line.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    8.2, Definition 16, pages 20-21 (an equivalence structure for [w] is
    [e0(ρ, φ, b, a, ω) ∈ Aρ] and a path [e1(ρ, φ, b, a, ω)] between
    [app(wρ, e0)] and [b], with [e0 ι = a], [e1 ι = ω], and [eν f =
    eν(ρf, φf, bf, af, ωf)]).

    Contents:
    1. Partial families along a map
    2. Ends of tubes
    3. Equivalence structures

    Layer: TypeTheory.
    Dependencies: PresheafPartialMap, KanStructure, KanFamily,
    KanPiApp, CubeCofibration, CubeSieve, CartesianCube, PresheafTypes;
    Categories Category, Functor, Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanPiApp PresheafPartialMap.

Section GlueEquivStr.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Context {Δ : Psh} {X Y : CodePsh U El (elements Δ)}.

  (** * 1. Partial families along a map *)

  (** [w t]: a partial family carried along [w]. *)
  Definition pfam_map (w : CpshMap U El X Y) {c : cart_cube} {x : GenEl c} {S : DSieve c}
    (t : PFam X x S) : PFam Y x S.
  Proof.
    exists (fun m f h => w.1 (m; x m f) (t.1 m f h)).
    intros m k g f f' h h' e q.
    exact ((w.2 _ _ _ _)^ @ ap (w.1 _) (t.2 m k g f f' h h' e q)).
  Defined. (* data: the carried values are computed with *)

  Example pfam_map_value (w : CpshMap U El X Y) {c : cart_cube} {x : GenEl c}
    {S : DSieve c} (t : PFam X x S) (m : cart_cube) (f : hom m c) (h : ds_holds S f)
    : (pfam_map w t).1 m f h = w.1 (m; x m f) (t.1 m f h)
    := idpath.

  (** A total family restricted to any sieve. *)
  Definition pfam_sub {Z : CodePsh U El (elements Δ)} {c : cart_cube} {x : GenEl c}
    (S : DSieve c) (b : PFam Z x (ds_top c)) : PFam Z x S
    := pfam_mono (A := Z) (S := S) (S' := ds_top c)
         (fun _ _ _ => idpath : ds_holds (ds_top c) _) b.

  Example pfam_sub_value {Z : CodePsh U El (elements Δ)} {c : cart_cube} {x : GenEl c}
    (S : DSieve c) (b : PFam Z x (ds_top c)) (m : cart_cube) (f : hom m c) (h : ds_holds S f)
    : (pfam_sub S b).1 m f h = b.1 m f idpath
    := idpath.

  (** * 2. Ends of tubes *)

  (** [x ∘ wk], the line constant in its last name. *)
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (** [ω] is [v] on the face [z = s]. *)
  Definition TubeEnd {Z : CodePsh U El (elements Δ)} {n : nat} {x : GenEl (cube (S n))}
    {ψ : DSieve (cube n)} (ω v : Tube Z x ψ) (s : dim_term n) : Type
    := forall (m : cart_cube) (f : hom m (cube (S n))) (h : ds_holds (ds_pull ψ (cube_wk n)) f),
       ds_holds (cap_sieve n s) f -> ω.1 m f h = v.1 m f h.

  Global Instance ishprop_tubeend {Z : CodePsh U El (elements Δ)} {n : nat}
    {x : GenEl (cube (S n))} {ψ : DSieve (cube n)} (ω v : Tube Z x ψ) (s : dim_term n)
    : IsHProp (TubeEnd ω v s)
    := _.

  Example tubeend_refl {Z : CodePsh U El (elements Δ)} {n : nat} {x : GenEl (cube (S n))}
    {ψ : DSieve (cube n)} (ω : Tube Z x ψ) (s : dim_term n) : TubeEnd ω ω s
    := fun _ _ _ _ => idpath.

  (** [a] as a constant path, [a ∘ wk]. *)
  Definition tube_const {Z : CodePsh U El (elements Δ)} {n : nat} {x : GenEl (cube n)}
    {ψ : DSieve (cube n)} (a : PFam Z x ψ) : Tube Z (wk x) ψ
    := pfam_restrict (A := Z) (cube_wk n) a.

  Example tube_const_value {Z : CodePsh U El (elements Δ)} {n : nat} {x : GenEl (cube n)}
    {ψ : DSieve (cube n)} (a : PFam Z x ψ) (m : cart_cube) (f : hom m (cube (S n)))
    (h : ds_holds (ds_pull ψ (cube_wk n)) f)
    : (tube_const a).1 m f h = a.1 m (cat_comp f (cube_wk n)) h
    := idpath.

  (** * 3. Equivalence structures *)

  Context (w : CpshMap U El X Y).

  (** [ω] is a partial path from [w a] to [b]. *)
  Definition IsFibrePath {n : nat} {x : GenEl (cube n)} {ψ : DSieve (cube n)}
    (b : PFam Y x (ds_top (cube n))) (a : PFam X x ψ) (ω : Tube Y (wk x) ψ) : Type
    := TubeEnd ω (tube_const (pfam_map w a)) (inr false)
       * TubeEnd ω (tube_const (pfam_sub ψ b)) (inr true).

  Global Instance ishprop_isfibrepath {n : nat} {x : GenEl (cube n)} {ψ : DSieve (cube n)}
    (b : PFam Y x (ds_top (cube n))) (a : PFam X x ψ) (ω : Tube Y (wk x) ψ)
    : IsHProp (IsFibrePath b a ω)
    := _.

  Example isfibrepath_empty {n : nat} {x : GenEl (cube n)} (b : PFam Y x (ds_top (cube n)))
    (a : PFam X x (ds_bot (cube n))) (ω : Tube Y (wk x) (ds_bot (cube n)))
    : IsFibrePath b a ω
    := (fun _ _ h _ => Empty_rec (false_ne_true h), fun _ _ h _ => Empty_rec (false_ne_true h)).

  Record EquivStr := {
    eqv_el : forall (n : nat) (x : GenEl (cube n)), IsNaturalEl x ->
      forall (ψ : DSieve (cube n)) (b : PFam Y x (ds_top (cube n))) (a : PFam X x ψ)
        (ω : Tube Y (wk x) ψ), IsFibrePath b a ω -> PFam X x (ds_top (cube n)) ;
    eqv_path : forall n x (xn : IsNaturalEl x) ψ b a ω (e : IsFibrePath b a ω),
      Tube Y (wk x) (ds_top (cube n)) ;
    eqv_el_agree : forall n x xn ψ b a ω e, PAgree (A := X) a (eqv_el n x xn ψ b a ω e) ;
    eqv_path_agree : forall n x xn ψ b a ω e, PAgree (A := Y) ω (eqv_path n x xn ψ b a ω e) ;
    eqv_path_fibre : forall n x xn ψ b a ω e,
      IsFibrePath b (eqv_el n x xn ψ b a ω e) (eqv_path n x xn ψ b a ω e) ;
    eqv_el_uniform : forall (j n : nat) (h : hom (cube j) (cube n)) x xn ψ b a ω e
      (b' : PFam Y (genel_restrict h x) (ds_top (cube j)))
      (a' : PFam X (genel_restrict h x) (ds_pull ψ h))
      (ω' : Tube Y (wk (genel_restrict h x)) (ds_pull ψ h)) (e' : IsFibrePath b' a' ω'),
      (forall m f hb hb', b'.1 m f hb' = b.1 m (cat_comp f h) hb) ->
      (forall m f ha ha', a'.1 m f ha' = a.1 m (cat_comp f h) ha) ->
      (forall m f hw hw', elv (ω'.1 m f hw') = elv (ω.1 m (cat_comp f (cube_lift h)) hw)) ->
      forall m f hb hb',
      (eqv_el j (genel_restrict h x) (isnaturalel_restrict h xn) (ds_pull ψ h) b' a' ω' e').1
        m f hb'
      = (eqv_el n x xn ψ b a ω e).1 m (cat_comp f h) hb ;
    eqv_path_uniform : forall (j n : nat) (h : hom (cube j) (cube n)) x xn ψ b a ω e
      (b' : PFam Y (genel_restrict h x) (ds_top (cube j)))
      (a' : PFam X (genel_restrict h x) (ds_pull ψ h))
      (ω' : Tube Y (wk (genel_restrict h x)) (ds_pull ψ h)) (e' : IsFibrePath b' a' ω'),
      (forall m f hb hb', b'.1 m f hb' = b.1 m (cat_comp f h) hb) ->
      (forall m f ha ha', a'.1 m f ha' = a.1 m (cat_comp f h) ha) ->
      (forall m f hw hw', elv (ω'.1 m f hw') = elv (ω.1 m (cat_comp f (cube_lift h)) hw)) ->
      forall m f hw hw',
      elv ((eqv_path j (genel_restrict h x) (isnaturalel_restrict h xn) (ds_pull ψ h) b' a' ω' e').1
             m f hw')
      = elv ((eqv_path n x xn ψ b a ω e).1 m (cat_comp f (cube_lift h)) hw) }.

  Definition issig_equivstr : _ <~> EquivStr := ltac:(issig).

  Global Instance ishset_equivstr : IsHSet EquivStr.
  Proof. exact (istrunc_equiv_istrunc _ issig_equivstr). Qed.

  (** Where [a] is total, the extension is [a]. *)
  Lemma eqv_el_total (E : EquivStr) {n : nat} (x : GenEl (cube n)) (xn : IsNaturalEl x)
    (b : PFam Y x (ds_top (cube n))) (a : PFam X x (ds_top (cube n)))
    (ω : Tube Y (wk x) (ds_top (cube n))) (e : IsFibrePath b a ω)
    : eqv_el E n x xn (ds_top (cube n)) b a ω e = a.
  Proof.
    apply path_pfam. intros m f h. exact (eqv_el_agree E n x xn _ b a ω e m f h h)^.
  Qed.

  (** The extension does not depend on the proof that [x] is natural. *)
  Lemma eqv_el_congr (E : EquivStr) {n : nat} (x : GenEl (cube n)) (xn xn' : IsNaturalEl x)
    (ψ : DSieve (cube n)) (b : PFam Y x (ds_top (cube n))) (a : PFam X x ψ)
    (ω : Tube Y (wk x) ψ) (e : IsFibrePath b a ω)
    : eqv_el E n x xn ψ b a ω e = eqv_el E n x xn' ψ b a ω e.
  Proof. destruct (path_ishprop xn xn'). reflexivity. Qed.

  Lemma eqv_path_congr (E : EquivStr) {n : nat} (x : GenEl (cube n)) (xn xn' : IsNaturalEl x)
    (ψ : DSieve (cube n)) (b : PFam Y x (ds_top (cube n))) (a : PFam X x ψ)
    (ω : Tube Y (wk x) ψ) (e : IsFibrePath b a ω)
    : eqv_path E n x xn ψ b a ω e = eqv_path E n x xn' ψ b a ω e.
  Proof. destruct (path_ishprop xn xn'). reflexivity. Qed.

End GlueEquivStr.

Arguments pfam_map {_ U El Δ X Y} w {c x S} t.
Arguments pfam_sub {_ U El Δ Z c x} S b.
Arguments TubeEnd {_ U El Δ Z n x ψ} ω v s.
Arguments tube_const {_ U El Δ Z n x ψ} a.
Arguments IsFibrePath {_ U El Δ X Y} w {n x ψ} b a ω.
Arguments EquivStr {_ U El Δ X Y} w.
Arguments eqv_el {_ U El Δ X Y w} _ {n} x xn ψ b a ω e.
Arguments eqv_path {_ U El Δ X Y w} _ {n} x xn ψ b a ω e.
Arguments eqv_el_agree {_ U El Δ X Y w} _ {n} x xn ψ b a ω e _ _ _ _.
Arguments eqv_path_agree {_ U El Δ X Y w} _ {n} x xn ψ b a ω e _ _ _ _.
Arguments eqv_path_fibre {_ U El Δ X Y w} _ {n} x xn ψ b a ω e.
Arguments eqv_el_uniform {_ U El Δ X Y w} _ {j n} h x xn ψ b a ω e b' a' ω' e' _ _ _ _ _ _ _.
Arguments eqv_path_uniform {_ U El Δ X Y w} _ {j n} h x xn ψ b a ω e b' a' ω' e' _ _ _ _ _ _ _.
Arguments eqv_el_congr {_ U El Δ X Y w} E {n} x xn xn' ψ b a ω e.
Arguments eqv_path_congr {_ U El Δ X Y w} E {n} x xn xn' ψ b a ω e.
