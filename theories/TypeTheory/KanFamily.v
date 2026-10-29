(** Partial natural families of a presheaf of codes over a cubical set,
    the data a Kan composition problem is made of. A generalised element
    [x] of a cubical set [Γ] at a cube [c] gives a point [x m f] of
    [Γ m] for every map [f : m -> c]; it is natural when [x] commutes
    with restriction, which is Yoneda's description of a natural
    transformation [y c -> Γ]. A partial family on a decidable sieve [S]
    on [c] gives an element of [A] over [x m f] for every [f] in [S],
    natural along every restriction that the sieve allows. The
    naturality condition quantifies over every path of points and every
    path of maps, so a family depends on [x] only through its points;
    this is what lets substitution act on families without transports.
    Two families agree when they are equal where both are defined.
    Restriction along a map of cubes and inclusion of sieves act on
    families and preserve agreement.

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), Definition 1, page 431: a tube is an element of [A]
    over the cofibration [α] and a cap one over the face [r/z], and the
    composite restricts to each; Orton and Pitts, "Axioms for modelling
    cubical type theory in a topos", LMCS 14(4:23) (2018), arXiv
    1712.04864v4, Definition 5.7, page 10: a partial element [(φ, f)]
    is extended by [a] when [f u = a] for every [u : [φ]].

    Contents:
    1. Generalised elements
    2. Partial families and their agreement
    3. Inclusion and restriction

    Layer: TypeTheory.
    Dependencies: CartesianCube, CubeSieve, PresheafTypes; Categories
    Category, Functor, Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve PresheafTypes.

Section KanFamily.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Context {Γ : Psh} (A : CodePsh U El (elements Γ)).

  (** * 1. Generalised elements *)

  (** A point of [Γ m] for every map [m -> c]. *)
  Definition GenEl (c : cart_cube) : Type := forall m : cart_cube, hom m c -> Γ m.

  Definition IsNaturalEl {c : cart_cube} (x : GenEl c) : Type
    := forall (m k : cart_cube) (g : hom k m) (f : hom m c),
       @fmor _ _ Γ m k g (x m f) = x k (cat_comp g f).

  Global Instance ishprop_isnaturalel {c : cart_cube} (x : GenEl c) : IsHProp (IsNaturalEl x)
    := _.

  (** The generalised element of a point, [f ↦ γ f]. *)
  Definition genel_point {c : cart_cube} (γ : Γ c) : GenEl c := fun m f => @fmor _ _ Γ c m f γ.

  Lemma isnaturalel_point {c : cart_cube} (γ : Γ c) : IsNaturalEl (genel_point γ).
  Proof. intros m k g f. exact (ap10 (fmor_comp Γ f g) γ)^. Qed.

  Example genel_point_id {c : cart_cube} (γ : Γ c)
    : genel_point γ c (cat_id c) = @fmor _ _ Γ c c (cat_id c) γ := idpath.

  (** [x] restricted along [h : d -> c], [f ↦ x (f h)]. *)
  Definition genel_restrict {c d : cart_cube} (h : hom d c) (x : GenEl c) : GenEl d
    := fun m f => x m (cat_comp f h).

  Example genel_restrict_value {c d : cart_cube} (h : hom d c) (x : GenEl c) (m : cart_cube)
    (f : hom m d) : genel_restrict h x m f = x m (cat_comp f h) := idpath.

  Lemma isnaturalel_restrict {c d : cart_cube} (h : hom d c) {x : GenEl c} (xn : IsNaturalEl x)
    : IsNaturalEl (genel_restrict h x).
  Proof. intros m k g f. exact (xn m k g _ @ ap (x k) (assoc g f h)). Qed.

  (** * 2. Partial families and their agreement *)

  (** An element of [A] over [x f] for each [f] in [S], natural along
      every [g] with [g f = f'] and every path [Γ g (x f) = x f']. *)
  Definition PFam {c : cart_cube} (x : GenEl c) (S : DSieve c) : Type
    := {t : forall (m : cart_cube) (f : hom m c), ds_holds S f -> El (cpsh_ob A (m; x m f))
        & forall (m k : cart_cube) (g : hom k m) (f : hom m c) (f' : hom k c)
            (h : ds_holds S f) (h' : ds_holds S f') (e : @fmor _ _ Γ m k g (x m f) = x k f'),
          cat_comp g f = f' ->
          cpsh_mor A (a := (m; x m f)) (b := (k; x k f')) (g; e) (t m f h) = t k f' h'}.

  Global Instance ishset_pfam {c : cart_cube} (x : GenEl c) (S : DSieve c) : IsHSet (PFam x S)
    := _.

  Lemma path_pfam {c : cart_cube} {x : GenEl c} {S : DSieve c} (t t' : PFam x S)
    (p : forall m f h, t.1 m f h = t'.1 m f h) : t = t'.
  Proof.
    apply path_sigma_hprop. apply path_forall; intro m. apply path_forall; intro f.
    apply path_forall; intro h. exact (p m f h).
  Qed.

  (** The empty family, on the empty sieve. *)
  Definition pfam_bot {c : cart_cube} (x : GenEl c) : PFam x (ds_bot c).
  Proof.
    exists (fun m f h => Empty_rec (false_ne_true h)).
    intros m k g f f' h. destruct (false_ne_true h).
  Defined. (* data: the empty family is used as a value *)

  (** [t] and [t'] are equal where both are defined. *)
  Definition PAgree {c : cart_cube} {x : GenEl c} {S S' : DSieve c} (t : PFam x S)
    (t' : PFam x S') : Type
    := forall (m : cart_cube) (f : hom m c) (h : ds_holds S f) (h' : ds_holds S' f),
       t.1 m f h = t'.1 m f h'.

  Global Instance ishprop_pagree {c : cart_cube} {x : GenEl c} {S S' : DSieve c} (t : PFam x S)
    (t' : PFam x S') : IsHProp (PAgree t t')
    := _.

  Example pagree_bot {c : cart_cube} {x : GenEl c} {S : DSieve c} (t : PFam x S)
    : PAgree (pfam_bot x) t
    := fun m f h => Empty_rec (false_ne_true h).

  (** * 3. Inclusion and restriction *)

  (** [t] on [S'] restricted to a smaller sieve [S]. *)
  Definition pfam_mono {c : cart_cube} {x : GenEl c} {S S' : DSieve c}
    (i : forall (m : cart_cube) (f : hom m c), ds_holds S f -> ds_holds S' f) (t : PFam x S')
    : PFam x S
    := (fun m f h => t.1 m f (i m f h); fun m k g f f' h h' e q => t.2 m k g f f' _ _ e q).

  Example pfam_mono_value {c : cart_cube} {x : GenEl c} {S S' : DSieve c}
    (i : forall (m : cart_cube) (f : hom m c), ds_holds S f -> ds_holds S' f) (t : PFam x S')
    (m : cart_cube) (f : hom m c) (h : ds_holds S f)
    : (pfam_mono i t).1 m f h = t.1 m f (i m f h) := idpath.

  (** [t] restricted along [h : d -> c], on the pullback of its sieve. *)
  Definition pfam_restrict {c d : cart_cube} (h : hom d c) {x : GenEl c} {S : DSieve c}
    (t : PFam x S) : PFam (genel_restrict h x) (ds_pull S h).
  Proof.
    exists (fun m f hf => t.1 m (cat_comp f h) hf).
    intros m k g f f' hf hf' e q.
    exact (t.2 m k g _ _ hf hf' e (assoc g f h @ ap (fun z => cat_comp z h) q)).
  Defined. (* data: the restricted family is computed with *)

  Example pfam_restrict_value {c d : cart_cube} (h : hom d c) {x : GenEl c} {S : DSieve c}
    (t : PFam x S) (m : cart_cube) (f : hom m d) (hf : ds_holds (ds_pull S h) f)
    : (pfam_restrict h t).1 m f hf = t.1 m (cat_comp f h) hf := idpath.

  Lemma pagree_restrict {c d : cart_cube} (h : hom d c) {x : GenEl c} {S S' : DSieve c}
    {t : PFam x S} {t' : PFam x S'} (a : PAgree t t')
    : PAgree (pfam_restrict h t) (pfam_restrict h t').
  Proof. intros m f. apply a. Qed.

  Lemma pagree_mono {c : cart_cube} {x : GenEl c} {S1 S1' S2 S2' : DSieve c}
    (i1 : forall m (f : hom m c), ds_holds S1 f -> ds_holds S1' f)
    (i2 : forall m (f : hom m c), ds_holds S2 f -> ds_holds S2' f)
    {t : PFam x S1'} {t' : PFam x S2'} (a : PAgree t t')
    : PAgree (pfam_mono i1 t) (pfam_mono i2 t').
  Proof. intros m f h h'. apply a. Qed.

End KanFamily.

Arguments PFam {_ U El Γ} A {c} x S.
Arguments path_pfam {_ U El Γ A c x S} t t' p.
Arguments pfam_bot {_ U El Γ A c} x.
Arguments PAgree {_ U El Γ A c x S S'} t t'.
Arguments pfam_mono {_ U El Γ A c x S S'} i t.
Arguments pfam_restrict {_ U El Γ A c d} h {x S} t.
Arguments pagree_restrict {_ U El Γ A c d} h {x S S' t t'} a _ _ _ _.
Arguments pagree_mono {_ U El Γ A c x S1 S1' S2 S2'} i1 i2 {t t'} a _ _ _ _.
