(** Wild (2,1)-categories: a wild 1-category whose hom-types are wild
    1-groupoids, composition with a fixed morphism on either side a
    1-functor of hom-types, whiskerings on the two sides commuting, the
    associator natural in each of its three variables and the unitors
    natural, with the pentagon and the triangle as 3-cells. Whiskering
    preserves composites of 2-cells, and horizontal composition of
    2-cells satisfies the exchange law. Every type with its paths is a
    wild (2,1)-category, and so is the universe with homotopies.

    Composition is diagrammatic, so every law is the mirror of Coq-HoTT's
    statement: the pentagon starts from [cat_comp f (cat_comp g
    (cat_comp h k))], and the triangle from
    [cat_comp f (cat_comp (cat_id b) g)]. The unitor fields are named for
    the unit law they make natural, so [is1natural_cat_idr], about
    postcomposition with an identity, is Coq-HoTT's [is1natural_cat_idl].
    [cat_postwhisker_pp] is about [p $@R h], composition with [h] after,
    as [cat_postwhisker] is in [WildCore].

    Re-proved from Coq-HoTT WildCat.TwoOneCat ([Is21Cat],
    [cat_postwhisker_pp], [cat_prewhisker_pp], [cat_exchange]),
    WildCat.Paths ([is21cat_paths]) and WildCat.Universe
    ([is21cat_type]); the modules name no author. The path instance is
    proved by path induction where Coq-HoTT cites the path-algebra
    lemmas, since its whiskerings are [ap] here.

    Contents:
    1. Wild (2,1)-categories
    2. Whiskering and the exchange law
    3. The path (2,1)-category
    4. The universe

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.TwoOneCat, Paths
    (`is21cat_paths`), Universe (`is21cat_type`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 375 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildStrong WildGroupoid WildPaths
  WildUniverse WildNatTrans.

Local Open Scope wild_scope.

(** * 1. Wild (2,1)-categories *)

Class Is21Cat (A : Type) `{Is1Cat A} `{!Is3Graph A} := {
  is1cat_hom :: forall a b : A, Is1Cat (hom a b) ;
  is1gpd_hom :: forall a b : A, Is1Gpd (hom a b) ;
  is1functor_postcomp :: forall (a b c : A) (g : hom b c), Is1Functor (cat_postcomp a g) ;
  is1functor_precomp :: forall (a b c : A) (f : hom a b), Is1Functor (cat_precomp c f) ;
  (** Changing the second factor, then the first, is changing the first,
      then the second. *)
  bifunctor_coh_comp : forall {a b c : A} {f f' : hom a b} {g g' : hom b c}
    (p : f $== f') (p' : g $== g'),
    (f $@L p') $@ (p $@R g') $== (p $@R g) $@ (f' $@L p') ;
  is1natural_cat_assoc_l : forall (a b c d : A) (f : hom a b) (g : hom b c),
    Is1Natural (cat_precomp d f o cat_precomp d g) (cat_precomp d (cat_comp f g))
      (fun h => cat_assoc f g h) ;
  is1natural_cat_assoc_m : forall (a b c d : A) (f : hom a b) (h : hom c d),
    Is1Natural (cat_precomp d f o cat_postcomp b h) (cat_postcomp a h o cat_precomp c f)
      (fun g => cat_assoc f g h) ;
  is1natural_cat_assoc_r : forall (a b c d : A) (g : hom b c) (h : hom c d),
    Is1Natural (cat_postcomp a (cat_comp g h)) (cat_postcomp a h o cat_postcomp a g)
      (fun f => cat_assoc f g h) ;
  is1natural_cat_idr : forall a b : A,
    Is1Natural (cat_postcomp a (cat_id b)) (fun f => f) (fun f => cat_idr f) ;
  is1natural_cat_idl : forall a b : A,
    Is1Natural (cat_precomp b (cat_id a)) (fun f => f) (fun f => cat_idl f) ;
  cat_pentagon : forall (a b c d e : A) (f : hom a b) (g : hom b c) (h : hom c d) (k : hom d e),
    ((f $@L cat_assoc g h k) $@ cat_assoc f (cat_comp g h) k) $@ (cat_assoc f g h $@R k)
    $== cat_assoc f g (cat_comp h k) $@ cat_assoc (cat_comp f g) h k ;
  cat_tril : forall (a b c : A) (f : hom a b) (g : hom b c),
    cat_assoc f (cat_id b) g $@ (cat_idr f $@R g) $== f $@L cat_idl g }.

Existing Instances is1natural_cat_assoc_l is1natural_cat_assoc_m is1natural_cat_assoc_r
  is1natural_cat_idr is1natural_cat_idl.

(** * 2. Whiskering and the exchange law *)

Definition cat_postwhisker_pp {A : Type} `{Is21Cat A} {a b c : A}
  {f g h : hom a b} (k : hom b c) (p : f $== g) (q : g $== h)
  : (p $@ q) $@R k $== (p $@R k) $@ (q $@R k)
  := fmap_comp (cat_postcomp a k) p q.

Definition cat_prewhisker_pp {A : Type} `{Is21Cat A} {a b c : A}
  {f g h : hom b c} (k : hom a b) (p : f $== g) (q : g $== h)
  : k $@L (p $@ q) $== (k $@L p) $@ (k $@L q)
  := fmap_comp (cat_precomp c k) p q.

(** Horizontal and vertical composition of 2-cells commute. *)
Definition cat_exchange {A : Type} `{Is21Cat A} {a b c : A}
  {f f' f'' : hom a b} {g g' g'' : hom b c}
  (p : f $== f') (q : f' $== f'') (r : g $== g') (s : g' $== g'')
  : (p $@ q) $@@ (r $@ s) $== (p $@@ r) $@ (q $@@ s).
Proof.
  unfold cat_comp2.
  refine ((cat_postwhisker_pp g p q $@@ cat_prewhisker_pp f'' r s) $@ _).
  refine (cat_assoc_opp _ _ _ $@ _ $@ cat_assoc _ _ _).
  refine (_ $@L _).
  refine (cat_assoc _ _ _ $@ _ $@ cat_assoc_opp _ _ _).
  exact ((bifunctor_coh_comp q r)^$ $@R _).
Defined. (* data: a 3-cell, built from the fields of the class *)

(** * 3. The path (2,1)-category *)

Section Paths.

  Local Existing Instances hom_paths is2graph_paths is3graph_paths | 10.

  (** Every type, with paths, paths between paths and paths between
      those; each coherence is path induction. *)
  #[export] Instance is21cat_paths (A : Type) : @Is21Cat A (hom_paths A) _ _ _ _ _.
  Proof.
    snapply Build_Is21Cat.
    1, 2: exact _.
    - intros x y z p; snapply Build_Is1Functor.
      + intros q q' r s h; exact (ap (ap (cat_postcomp x p)) h).
      + intro q; reflexivity.
      + intros q q' q'' r s; exact (ap_pp (cat_postcomp x p) r s).
    - intros x y z p; snapply Build_Is1Functor.
      + intros q q' r s h; exact (ap (ap (cat_precomp z p)) h).
      + intro q; reflexivity.
      + intros q q' q'' r s; exact (ap_pp (cat_precomp z p) r s).
    - intros a b c f f' g g' p p'; destruct p, p'; reflexivity.
    - intros a b c d f g; snapply Build_Is1Natural.
      intros h h' p; destruct p; exact (concat_1p _ @ (concat_p1 _)^).
    - intros a b c d f h; snapply Build_Is1Natural.
      intros g g' p; destruct p; exact (concat_1p _ @ (concat_p1 _)^).
    - intros a b c d g h; snapply Build_Is1Natural.
      intros f f' p; destruct p; exact (concat_1p _ @ (concat_p1 _)^).
    - intros a b; snapply Build_Is1Natural.
      intros f f' p; destruct p; exact (concat_1p _ @ (concat_p1 _)^).
    - intros a b; snapply Build_Is1Natural.
      intros f f' p; destruct p; exact (concat_1p _ @ (concat_p1 _)^).
    - intros a b c d e f g h k; destruct k, h, g, f; reflexivity.
    - intros a b c f g; destruct g, f; reflexivity.
  Defined. (* data: a wild-category structure or cell, computed with *)

  Example cat_exchange_paths {A : Type} {a b c : A} (f : a = b) (g : b = c)
    : cat_exchange (A := A) (idpath f) (idpath f) (idpath g) (idpath g) = idpath
    := idpath.

End Paths.

(** * 4. The universe *)

(** Types, functions, homotopies and homotopies between homotopies. *)
Global Instance is21cat_type : Is21Cat Type.
Proof.
  snapply Build_Is21Cat.
  1-4: exact _.
  - intros a b c f f' g g' p p' x; exact (concat_Ap p' (p x))^.
  - intros a b c d f g; snapply Build_Is1Natural.
    intros h h' p x; exact (concat_p1 _ @ (concat_1p _)^).
  - intros a b c d f h; snapply Build_Is1Natural.
    intros g g' p x; exact (concat_p1 _ @ (concat_1p _)^).
  - intros a b c d g h; snapply Build_Is1Natural.
    intros f f' p x; exact (concat_p1 _ @ ap_compose g h (p x) @ (concat_1p _)^).
  - intros a b; snapply Build_Is1Natural.
    intros f f' p x; exact (concat_p1 _ @ ap_idmap (p x) @ (concat_1p _)^).
  - intros a b; snapply Build_Is1Natural.
    intros f f' p x; exact (concat_p1 _ @ (concat_1p _)^).
  - intros; reflexivity.
  - intros; reflexivity.
Defined. (* data: a wild-category structure or cell, computed with *)

Example cat_tril_type {A B C : Type} (f : A -> B) (g : B -> C)
  : cat_tril (A := Type) A B C f g = fun x => idpath
  := idpath.
