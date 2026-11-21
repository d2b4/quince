(** Dependent products of wild categories, with morphisms and 2-cells
    pointwise, and Σ-types over a family of wild 0-groupoids, with a
    morphism a path in the base and a morphism over it.

    Re-proved from Coq-HoTT WildCat.Forall and WildCat.Sigma (the graph,
    (0,1)-category, 0-groupoid, 2-graph and 1-category instances of the
    first, the graph, (0,1)-category and 0-groupoid instances of the
    second, and [is0functor_functor_sigma_id]; the modules name no
    author).

    Contents:
    1. Dependent products
    2. Σ-types

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Forall, Sigma; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 110 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore.

Local Open Scope wild_scope.

(** * 1. Dependent products *)

Section Forall.

  Context {A : Type} {B : A -> Type}.

  Global Instance hom_forall `{forall a, Hom (B a)} : Hom (forall a, B a)
    := fun x y => forall a, hom (x a) (y a).

  Global Instance catid_forall `{forall a, Hom (B a)} `{!forall a, CatId (B a)}
    : CatId (forall a, B a)
    := fun x a => cat_id (x a).

  Global Instance catcomp_forall `{forall a, Hom (B a)} `{!forall a, CatComp (B a)}
    : CatComp (forall a, B a)
    := fun x y z f g a => cat_comp (f a) (g a).

  Global Instance is0gpd_forall `{forall a, Hom (B a)} `{!forall a, CatId (B a)}
    `{!forall a, CatComp (B a)} `{!forall a, Is0Gpd (B a)}
    : Is0Gpd (forall a, B a)
    := fun x y f a => (f a)^$.

  Global Instance is2graph_forall `{forall a, Hom (B a)} `{!forall a, Is2Graph (B a)}
    : Is2Graph (forall a, B a)
    := fun x y f g => forall a, f a $== g a.

  Global Instance is1cat_forall `{forall a, Hom (B a)} `{!forall a, Is2Graph (B a)}
    `{!forall a, CatId (B a)} `{!forall a, CatComp (B a)} `{!forall a, Is1Cat (B a)}
    : Is1Cat (forall a, B a).
  Proof.
    snapply Build_Is1Cat.
    - intros x y f a; exact (cat_id (f a)).
    - intros x y f g h p q a; exact (p a $@ q a).
    - intros x y f g p a; exact (p a)^$.
    - intros x y z h f g p a; exact (p a $@R h a).
    - intros x y z h f g p a; exact (h a $@L p a).
    - intros w x y z f g h a; exact (cat_assoc (f a) (g a) (h a)).
    - intros w x y z f g h a; exact (cat_assoc_opp (f a) (g a) (h a)).
    - intros x y f a; exact (cat_idl (f a)).
    - intros x y f a; exact (cat_idr (f a)).
  Defined. (* data: a wild-category structure or cell, computed with *)

End Forall.

Example cat_comp_forall {A : Type} {B : A -> Type} `{forall a, Hom (B a)}
  `{!forall a, CatComp (B a)} {x y z : forall a, B a} (f : hom x y) (g : hom y z) (a : A)
  : cat_comp f g a = cat_comp (f a) (g a)
  := idpath.

(** * 2. Σ-types *)

Section Sigma.

  Context {A : Type} {B : A -> Type} `{forall a, Hom (B a)}
    `{!forall a, CatId (B a)} `{!forall a, CatComp (B a)} `{!forall a, Is0Gpd (B a)}.

  (** A morphism from [(x; u)] to [(y; v)] is a path [p : x = y] and a
      morphism from [p # u] to [v]. *)
  Global Instance hom_sigma : Hom (sig B)
    := fun x y => {p : x.1 = y.1 & hom (p # x.2) y.2}.

  Global Instance catid_sigma : CatId (sig B)
    := fun x => (idpath; cat_id x.2).

  Global Instance catcomp_sigma : CatComp (sig B).
  Proof.
    intros [x u] [y v] [z w] [p f] [q g]; cbn in *.
    exists (p @ q).
    destruct p, q; cbn in *.
    exact (cat_comp f g).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Global Instance is0gpd_sigma : Is0Gpd (sig B).
  Proof.
    intros [x u] [y v] [p f]; cbn in *.
    exists p^.
    destruct p; cbn in *.
    exact f^$.
  Defined. (* data: a wild-category structure or cell, computed with *)

End Sigma.

Example cat_id_sigma {A : Type} {B : A -> Type} `{forall a, Hom (B a)}
  `{!forall a, CatId (B a)} (x : sig B)
  : (cat_id x).1 = idpath
  := idpath.

Global Instance is0functor_functor_sigma_id {A : Type} {B C : A -> Type}
  `{forall a, Hom (B a)} `{forall a, Hom (C a)}
  (F : forall a, B a -> C a) `{!forall a, Is0Functor (F a)}
  : Is0Functor (fun x : sig B => (x.1; F x.1 x.2) : sig C).
Proof.
  intros [x u] [y v] [p f]; cbn in *.
  exists p.
  destruct p; cbn in *.
  exact (fmap (F x) f).
Defined. (* data: a wild-category structure or cell, computed with *)
