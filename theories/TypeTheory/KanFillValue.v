(** Fillers and composites compared by their values. Fillers of two
    problems over
    lines with the same points, with the same end and cofibration, whose
    tubes and caps have the same values, have the same values. With the
    uniformity of the filler, the filler of a problem whose line, tube
    and cap have the values of another problem at the maps composed with
    [h ↑] has the values of the other filler at those maps: the
    hypotheses ask only for values, not for equal families. The same
    holds for composites, from their uniformity.

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Lemma 5.10, page 11 (a filling structure from a composition
    structure, stable under re-indexing).

    Contents:
    1. Fillers with the same values
    2. Fillers of restricted problems
    3. Composites of restricted problems

    Layer: TypeTheory.
    Dependencies: KanFill, KanPiApp, KanStructure, KanFamily,
    CubeCofibration, CubeSieve, CartesianCube, PresheafTypes; Categories
    Category, Functor, Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanFill KanPiApp.

Section KanFillValue.

  Context `{Funext} {U : HSet} {El : U -> HSet}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  (** * 1. Fillers with the same values *)

  (** Fillers of problems over lines with the same points, with the same
      end and cofibration, whose tubes and caps have equal values. *)
  Lemma kan_fill_elv {Θ : Psh} {C : CodePsh U El (elements Θ)} (K : KanStr C) {n : nat}
    {x x' : GenEl (Γ := Θ) (cube (S n))} (xn : IsNaturalEl x) (xn' : IsNaturalEl x')
    (p : forall (m : cart_cube) (f : hom m (cube (S n))), x m f = x' m f)
    {r r' : dim_term n} (er : r = r') {φ φ' : DSieve (cube n)} (eφ : φ = φ')
    (t : Tube C x φ) (b : Cap C x r) (a : PAgree (A := C) t b)
    (t' : Tube C x' φ') (b' : Cap C x' r') (a' : PAgree (A := C) t' b')
    (pt : forall m f h h', elv (t'.1 m f h') = elv (t.1 m f h))
    (pb : forall m f h h', elv (b'.1 m f h') = elv (b.1 m f h))
    (m : cart_cube) (f : hom m (cube (S n))) (u u' : ds_holds (ds_top (cube (S n))) f)
    : elv ((kan_fill K x' xn' r' φ' t' b' a').1 m f u')
      = elv ((kan_fill K x xn r φ t b a).1 m f u).
  Proof.
    assert (P : x = x').
    { apply path_forall; intro m0. apply path_forall; intro f0. exact (p m0 f0). }
    destruct P, er, eφ.
    assert (et : t' = t).
    { apply path_pfam; intros m0 f0 h0. exact (elv_inj (pt m0 f0 h0 h0)). }
    assert (eb : b' = b).
    { apply path_pfam; intros m0 f0 h0. exact (elv_inj (pb m0 f0 h0 h0)). }
    refine (ap (fun F : PFam C x _ => elv (F.1 m f u'))
              (kan_fill_congr K x xn' xn r φ et eb a' a) @ _).
    exact (ap (fun z => elv ((kan_fill K x xn r φ t b a).1 m f z)) (path_ishprop u' u)).
  Qed.

  (** * 2. Fillers of restricted problems *)

  (** A problem whose line, tube and cap have the values of [x], [t] and
      [b] at the maps composed with [h ↑] has the filler of [x], [t] and
      [b] at those maps. *)
  Lemma kan_fill_restrict_elv {Θ : Psh} {C : CodePsh U El (elements Θ)} (K : KanStr C)
    {j n : nat} (h : hom (cube j) (cube n))
    {x : GenEl (Γ := Θ) (cube (S n))} (xn : IsNaturalEl x) {r : dim_term n}
    {φ : DSieve (cube n)} (t : Tube C x φ) (b : Cap C x r) (a : PAgree (A := C) t b)
    {x' : GenEl (Γ := Θ) (cube (S j))} (xn' : IsNaturalEl x') {r' : dim_term j}
    {φ' : DSieve (cube j)} (t' : Tube C x' φ') (b' : Cap C x' r')
    (a' : PAgree (A := C) t' b')
    (px : forall (m : cart_cube) (f : hom m (cube (S j))),
          x' m f = x m (cat_comp f (cube_lift h)))
    (er : r' = dim_subst r h) (eφ : φ' = ds_pull φ h)
    (pt : forall m f h0 h0', elv (t'.1 m f h0') = elv (t.1 m (cat_comp f (cube_lift h)) h0))
    (pb : forall m f h0 h0', elv (b'.1 m f h0') = elv (b.1 m (cat_comp f (cube_lift h)) h0))
    (m : cart_cube) (f : hom m (cube (S j))) (u : ds_holds (ds_top (cube (S j))) f)
    (u' : ds_holds (ds_top (cube (S n))) (cat_comp f (cube_lift h)))
    : elv ((kan_fill K x' xn' r' φ' t' b' a').1 m f u)
      = elv ((kan_fill K x xn r φ t b a).1 m (cat_comp f (cube_lift h)) u').
  Proof.
    refine (_ @ ap elv (kan_fill_uniform K h x xn r φ t b a m f u u')).
    exact (kan_fill_elv K _ xn' (fun m0 f0 => (px m0 f0)^) er^ eφ^ (tube_restrict (A := C) h t)
             (cap_restrict (A := C) h b) (pagree_tube_cap (A := C) h a) t' b' a'
             (fun m0 f0 h0 h0' => pt m0 f0 _ h0') (fun m0 f0 h0 h0' => pb m0 f0 _ h0')
             m f u u).
  Qed.

  (** * 3. Composites of restricted problems *)

  (** A problem whose line, ends, tube and cap have the values of
      another's at the maps composed with [h ↑] has the other's
      composite at those maps. *)
  Lemma kan_comp_restrict_elv {Θ : Psh} {C : CodePsh U El (elements Θ)} (K : KanStr C)
    {j n : nat} (h : hom (cube j) (cube n))
    {x : GenEl (Γ := Θ) (cube (S n))} (xn : IsNaturalEl x) {r s : dim_term n}
    {φ : DSieve (cube n)} (t : Tube C x φ) (b : Cap C x r) (a : PAgree (A := C) t b)
    {x' : GenEl (Γ := Θ) (cube (S j))} (xn' : IsNaturalEl x') {r' s' : dim_term j}
    {φ' : DSieve (cube j)} (t' : Tube C x' φ') (b' : Cap C x' r')
    (a' : PAgree (A := C) t' b')
    (px : forall (m : cart_cube) (f : hom m (cube (S j))),
          x' m f = x m (cat_comp f (cube_lift h)))
    (er : r' = dim_subst r h) (es : s' = dim_subst s h) (eφ : φ' = ds_pull φ h)
    (pt : forall m f h0 h0', elv (t'.1 m f h0') = elv (t.1 m (cat_comp f (cube_lift h)) h0))
    (pb : forall m f h0 h0', elv (b'.1 m f h0') = elv (b.1 m (cat_comp f (cube_lift h)) h0))
    (m : cart_cube) (f : hom m (cube (S j))) (u : ds_holds (cap_sieve j s') f)
    (u' : ds_holds (cap_sieve n s) (cat_comp f (cube_lift h)))
    : elv ((kan_comp K x' xn' r' s' φ' t' b' a').1 m f u)
      = elv ((kan_comp K x xn r s φ t b a).1 m (cat_comp f (cube_lift h)) u').
  Proof.
    pose (u0 := transport (fun z => ds_holds (cap_sieve j z) f) es u).
    refine (kan_comp_elv K _ xn' (fun m0 f0 => (px m0 f0)^) er^ es^ eφ^
              (tube_restrict (A := C) h t) (cap_restrict (A := C) h b)
              (pagree_tube_cap (A := C) h a) t' b' a'
              (fun m0 f0 h0 h0' => pt m0 f0 _ h0') (fun m0 f0 h0 h0' => pb m0 f0 _ h0')
              m f u0 u @ _).
    refine (ap elv (pfam_ap_value (A := C) (kan_comp_uniform K h x xn r s φ t b a) m f u0)
            @ _).
    exact (ap (fun z => elv ((kan_comp K x xn r s φ t b a).1 m (cat_comp f (cube_lift h)) z))
             (path_ishprop _ _)).
  Qed.

End KanFillValue.

Arguments kan_fill_elv {_ U El Θ C} K {n x x'} xn xn' p {r r'} er {φ φ'} eφ t b a t' b' a'
  pt pb m f u u'.
Arguments kan_fill_restrict_elv {_ U El Θ C} K {j n} h {x} xn {r φ} t b a {x'} xn' {r' φ'}
  t' b' a' px er eφ pt pb m f u u'.
Arguments kan_comp_restrict_elv {_ U El Θ C} K {j n} h {x} xn {r s φ} t b a {x'} xn'
  {r' s' φ'} t' b' a' px er es eφ pt pb m f u u'.
