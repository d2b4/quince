(** The objects and morphisms of the lax comma precategory of two
    pseudofunctors [S] on [A] and [T] on [B]. An object is an object
    [a] of [A], an object [b] of [B] and a functor [f : S a -> T b]; a
    morphism from [(a, b, f)] to [(a', b', f')] is a morphism
    [g : a -> a'], a morphism [h : b -> b'] and a natural
    transformation [p : f ; T h => S g ; f'], a square that commutes up
    to [p] rather than strictly. Morphisms with the same [g] and [h]
    are equal when their transformations are, and morphisms over equal
    [g] and [h] are equal when their transformations agree after the
    morphisms of the images of those paths. Composition pastes the
    squares side by side, with [T]'s comparison for the composite of
    the [h]s on one side and the inverse of [S]'s for the [g]s on the
    other; the identity is the square of the two units. Composition is
    diagrammatic throughout.

    Re-proved from Coq-HoTT Categories.LaxComma.CoreParts ([object],
    [morphism], [issig_object], [trunc_object], [path_object],
    [issig_morphism], [trunc_morphism], [path_morphism],
    [path_morphism'], [compose], [identity]); Jason Gross, after an
    account by David Spivak of lax comma categories. Coq-HoTT's
    transformation [T h o f -> f' o S g] is, read diagrammatically,
    [f ; T h => S g ; f']; [path_morphism'] states its condition with
    [idtomor] of the image of a path, as [Pseudofunctor] does, where
    Coq-HoTT takes the morphism of its [idtoiso]. Coq-HoTT assumes that
    the functors [S a -> T b] form sets; nothing here needs it, so it is
    left out. The projections [ap_a_path_object] and
    [ap_b_path_object] are not ported.

    Contents:
    1. Objects
    2. Morphisms and their paths
    3. Composition and identities

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.LaxComma.CoreParts; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 261 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  Iso FunctorUnitors Pseudofunctor.

Section LaxComma.

  Context `{Funext} {A B : PreCategory} (S : Pseudofunctor A) (T : Pseudofunctor B).

  Local Notation FC X Y := (functor_precategory X Y).

  (** * 1. Objects *)

  (** An object of each base and a functor between their fibres. *)
  Record LaxCommaOb := {
    lc_a : A ;
    lc_b : B ;
    lc_f : Functor (S lc_a) (T lc_b) }.

  Definition issig_laxcommaob
    : {a : A & {b : B & Functor (S a) (T b)}} <~> LaxCommaOb
    := ltac:(issig).

  Global Instance istrunc_laxcommaob (n : trunc_index) `{IsTrunc n A, IsTrunc n B}
    `{forall a b, IsTrunc n (Functor (S a) (T b))}
    : IsTrunc n LaxCommaOb.
  Proof. exact (istrunc_equiv_istrunc _ issig_laxcommaob). Qed.

  (** Two objects are equal when their parts are, the functor
      transported along the paths of the bases. *)
  Definition path_laxcommaob (x y : LaxCommaOb) (pa : lc_a x = lc_a y) (pb : lc_b x = lc_b y)
    : transport (fun a => Functor (S a) (T (lc_b y))) pa
        (transport (fun b => Functor (S (lc_a x)) (T b)) pb (lc_f x))
      = lc_f y
      -> x = y.
  Proof.
    destruct x as [a b f], y as [a' b' f']; cbn in *.
    destruct pa, pb. cbn. intro q. exact (ap (Build_LaxCommaOb a b) q).
  Defined. (* data: its value is computed with *)

  Example path_laxcommaob_idpath (x : LaxCommaOb)
    : path_laxcommaob x x idpath idpath idpath = idpath
    := match x with Build_LaxCommaOb _ _ _ => idpath end.

  (** * 2. Morphisms and their paths *)

  (** Morphisms of both bases and a square commuting up to a natural
      transformation. *)
  Record LaxCommaMor (x y : LaxCommaOb) := {
    lc_g : hom (lc_a x) (lc_a y) ;
    lc_h : hom (lc_b x) (lc_b y) ;
    lc_p : NatTrans (functor_compose (lc_f x) (pf_mor T lc_h))
             (functor_compose (pf_mor S lc_g) (lc_f y)) }.

  Arguments lc_g {x y} _.
  Arguments lc_h {x y} _.
  Arguments lc_p {x y} _.

  Definition issig_laxcommamor (x y : LaxCommaOb)
    : {g : hom (lc_a x) (lc_a y) & {h : hom (lc_b x) (lc_b y)
       & NatTrans (functor_compose (lc_f x) (pf_mor T h)) (functor_compose (pf_mor S g) (lc_f y))}}
      <~> LaxCommaMor x y
    := ltac:(issig).

  Global Instance ishset_laxcommamor (x y : LaxCommaOb) : IsHSet (LaxCommaMor x y).
  Proof. exact (istrunc_equiv_istrunc _ (issig_laxcommamor x y)). Qed.

  (** Morphisms over the same morphisms of the bases are equal when
      their transformations are. *)
  Definition path_laxcommamor_p {x y : LaxCommaOb} (g : hom (lc_a x) (lc_a y))
    (h : hom (lc_b x) (lc_b y))
    (p q : NatTrans (functor_compose (lc_f x) (pf_mor T h)) (functor_compose (pf_mor S g) (lc_f y)))
    : p = q -> Build_LaxCommaMor x y g h p = Build_LaxCommaMor x y g h q
    := ap (Build_LaxCommaMor x y g h).

  Example path_laxcommamor_p_idpath {x y : LaxCommaOb} (m : LaxCommaMor x y)
    : path_laxcommamor_p (lc_g m) (lc_h m) (lc_p m) (lc_p m) idpath = idpath := idpath.

  (** Morphisms over equal morphisms of the bases are equal when their
      transformations agree after the morphisms of the images of the
      paths. *)
  Lemma path_laxcommamor {x y : LaxCommaOb} (m n : LaxCommaMor x y)
    (pg : lc_g m = lc_g n) (ph : lc_h m = lc_h n)
    : nattrans_comp (lc_p m)
        (post_whisker (idtomor (A := FC (S (lc_a x)) (S (lc_a y))) (ap (@pf_mor _ A S _ _) pg))
           (lc_f y))
      = nattrans_comp
          (pre_whisker (lc_f x) (idtomor (A := FC (T (lc_b x)) (T (lc_b y)))
                                   (ap (@pf_mor _ B T _ _) ph)))
          (lc_p n)
      -> m = n.
  Proof.
    destruct m as [g h p], n as [g' h' q]; cbn in *.
    destruct pg, ph. intro r. apply path_laxcommamor_p, path_nattrans. intro s.
    pose proof (ap (fun t => nt_component t s) r) as r'. cbn in r'.
    rewrite fmor_id, id_right, id_left in r'. exact r'.
  Qed.

  (** * 3. Composition and identities *)

  (** Paste [m] and then [n] side by side. *)
  Definition lc_comp {x y z : LaxCommaOb} (m : LaxCommaMor x y) (n : LaxCommaMor y z)
    : LaxCommaMor x z.
  Proof.
    refine (Build_LaxCommaMor x z (cat_comp (lc_g m) (lc_g n)) (cat_comp (lc_h m) (lc_h n)) _).
    refine (nattrans_comp _ (post_whisker (iso_inv (iso_is_iso (pf_comp S (lc_g m) (lc_g n))))
                               (lc_f z))).
    refine (nattrans_comp _ (nattrans_assoc (pf_mor S (lc_g m)) (pf_mor S (lc_g n)) (lc_f z))).
    refine (nattrans_comp _ (pre_whisker (pf_mor S (lc_g m)) (lc_p n))).
    refine (nattrans_comp _ (nattrans_assoc_inv (pf_mor S (lc_g m)) (lc_f y) (pf_mor T (lc_h n)))).
    refine (nattrans_comp _ (post_whisker (lc_p m) (pf_mor T (lc_h n)))).
    exact (nattrans_comp (pre_whisker (lc_f x) (iso_mor (pf_comp T (lc_h m) (lc_h n))))
             (nattrans_assoc (lc_f x) (pf_mor T (lc_h m)) (pf_mor T (lc_h n)))).
  Defined. (* data: its value is computed with *)

  (** The square of the two units. *)
  Definition lc_id (x : LaxCommaOb) : LaxCommaMor x x.
  Proof.
    refine (Build_LaxCommaMor x x (cat_id (lc_a x)) (cat_id (lc_b x)) _).
    refine (nattrans_comp _ (post_whisker (iso_inv (iso_is_iso (pf_id S (lc_a x)))) (lc_f x))).
    refine (nattrans_comp _ (nattrans_id_left_inv (lc_f x))).
    exact (nattrans_comp (pre_whisker (lc_f x) (iso_mor (pf_id T (lc_b x))))
             (nattrans_id_right (lc_f x))).
  Defined. (* data: its value is computed with *)

  Example lc_comp_g {x y z : LaxCommaOb} (m : LaxCommaMor x y) (n : LaxCommaMor y z)
    : lc_g (lc_comp m n) = cat_comp (lc_g m) (lc_g n) := idpath.

  Example lc_comp_p {x y z : LaxCommaOb} (m : LaxCommaMor x y) (n : LaxCommaMor y z)
    (s : S (lc_a x))
    : nt_component (lc_p (lc_comp m n)) s
      = cat_comp (cat_comp (cat_comp (cat_comp (cat_comp (cat_comp
          (nt_component (iso_mor (pf_comp T (lc_h m) (lc_h n))) (lc_f x s))
          (cat_id _))
          (fmor (pf_mor T (lc_h n)) (nt_component (lc_p m) s)))
          (cat_id _))
          (nt_component (lc_p n) (pf_mor S (lc_g m) s)))
          (cat_id _))
          (fmor (lc_f z) (nt_component (iso_inv (iso_is_iso (pf_comp S (lc_g m) (lc_g n)))) s))
    := idpath.

  Example lc_id_p (x : LaxCommaOb) (s : S (lc_a x))
    : nt_component (lc_p (lc_id x)) s
      = cat_comp (cat_comp (cat_comp
          (nt_component (iso_mor (pf_id T (lc_b x))) (lc_f x s))
          (cat_id _))
          (cat_id _))
          (fmor (lc_f x) (nt_component (iso_inv (iso_is_iso (pf_id S (lc_a x)))) s))
    := idpath.

End LaxComma.

Arguments lc_a {_ A B S T} _.
Arguments lc_b {_ A B S T} _.
Arguments lc_f {_ A B S T} _.
Arguments lc_g {_ A B S T x y} _.
Arguments lc_h {_ A B S T x y} _.
Arguments lc_p {_ A B S T x y} _.
Arguments lc_comp {_ A B S T x y z} _ _.
Arguments lc_id {_ A B S T} _.
