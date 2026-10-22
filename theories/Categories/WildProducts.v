(** Indexed products in a wild 1-category. A product of a family
    [x : I -> A] is an object with projections such that, for every
    object [z], the map of 0-groupoids from [hom z (cat_prod I x)] to
    the product of the [hom z (x i)], postcomposing with the
    projections, is an equivalence. From it come the corecursor, its
    beta and eta laws up to 2-cells, the natural equivalence of
    representables, uniqueness of products up to equivalence (over an
    equivalence of index types), the product as a 1-functor on
    families, the empty product terminal, and the products of [Type]
    (under function extensionality) and of [ZeroGpd].

    Composition is diagrammatic, as in [WildCore]: Coq-HoTT's
    [cat_pr i $o f] is [cat_comp f (cat_pr i)] here.

    Re-proved from Coq-HoTT WildCat.Products ([cat_prod_corec_inv],
    [Product], [Build_Product], [cate_cat_prod_corec_inv],
    [cate_cat_prod_corec], [cat_prod_corec], [cat_prod_beta],
    [cat_prod_eta], [natequiv_cat_prod_corec_inv],
    [cat_prod_corec_eta], [cat_prod_pr_eta], [cat_prod_diag],
    [cate_cat_prod], [cat_prod_unique], [HasProducts],
    [HasAllProducts], [is0functor_cat_prod], [is1functor_cat_prod],
    [isterminal_prodempty], [hasallproducts_type],
    [hasallproducts_0gpd]; the module names no author). Binary
    products are in [WildBinProducts].

    Contents:
    1. Products
    2. The corecursor and its laws
    3. Uniqueness
    4. The product functor and the empty product
    5. Products in Type and in ZeroGpd

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildStrong,
    WildInitialTerminal, WildOpposite, WildProd, WildPiSigma, WildEquiv,
    WildEquivGpd, WildNatTrans, WildNatEquiv, WildFunctorCat,
    WildUniverse, WildZeroGpd, WildZeroGpdLimits, WildYonedaZeroGpd;
    HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildStrong WildInitialTerminal
  WildOpposite WildProd WildPiSigma WildEquiv WildEquivGpd WildNatTrans WildNatEquiv
  WildFunctorCat WildUniverse WildZeroGpd WildZeroGpdLimits WildYonedaZeroGpd.

Local Open Scope wild_scope.

(** * 1. Products *)

(** Postcomposition with a family of projections, as a map of
    0-groupoids out of [hom z prod]. *)
Definition cat_prod_corec_inv {I A : Type} `{Is1Cat A}
  (prod : A) (x : I -> A) (z : A) (pr : forall i, hom prod (x i))
  : hom (opyon_0gpd z prod) (prod_0gpd I (fun i => opyon_0gpd z (x i)))
  := equiv_prod_0gpd_corec (fun i => fmap (opyon_0gpd z) (pr i)).

Class Product (I : Type) {A : Type} `{Is1Cat A} (x : I -> A) := Build_Product' {
  cat_prod : A;
  cat_pr : forall i : I, hom cat_prod (x i);
  cat_isequiv_cat_prod_corec_inv
    : forall z : A, CatIsEquiv (cat_prod_corec_inv cat_prod x z cat_pr) }.
Existing Instance cat_isequiv_cat_prod_corec_inv.

Arguments cat_prod I {A _ _ _ _ _} x {_}.
Arguments cat_pr {I A _ _ _ _ _ x _} i.

(** A product from a corecursor with its beta law and the uniqueness of
    maps agreeing on every projection. *)
Definition Build_Product (I : Type) {A : Type} `{Is1Cat A} {x : I -> A}
  (cat_prod : A) (cat_pr : forall i : I, hom cat_prod (x i))
  (cat_prod_corec : forall z : A, (forall i : I, hom z (x i)) -> hom z cat_prod)
  (cat_prod_beta_pr : forall (z : A) (f : forall i, hom z (x i)) (i : I),
    cat_comp (cat_prod_corec z f) (cat_pr i) $== f i)
  (cat_prod_eta_pr : forall (z : A) (f g : hom z cat_prod),
    (forall i : I, cat_comp f (cat_pr i) $== cat_comp g (cat_pr i)) -> f $== g)
  : Product I x.
Proof.
  snapply (Build_Product' I A _ _ _ _ _ x cat_prod cat_pr).
  intro z.
  napply isequiv_0gpd_issurjinj.
  snapply Build_IsSurjInj.
  - intro f.
    exact (cat_prod_corec z f; cat_prod_beta_pr z f).
  - intros f g p.
    exact (cat_prod_eta_pr z f g p).
Defined. (* data: a product, computed with *)

(** * 2. The corecursor and its laws *)

Section Lemmata.

  Context (I : Type) {A : Type} `{Is1Cat A} {x : I -> A} `{!Product I x}.

  Definition cate_cat_prod_corec_inv {z : A}
    : opyon_0gpd z (cat_prod I x) $<~> prod_0gpd I (fun i => opyon_0gpd z (x i))
    := Build_CatEquiv (cat_prod_corec_inv (cat_prod I x) x z cat_pr).

  Definition cate_cat_prod_corec {z : A}
    : prod_0gpd I (fun i => opyon_0gpd z (x i)) $<~> opyon_0gpd z (cat_prod I x)
    := cate_cat_prod_corec_inv^-1$.

  Definition cat_prod_corec {z : A} (f : forall i, hom z (x i)) : hom z (cat_prod I x)
    := cate_fun cate_cat_prod_corec f.

  (** The [i]th projection after the tuple of the [f i] is [f i]. *)
  Definition cat_prod_beta {z : A} (f : forall i, hom z (x i))
    : forall i, cat_comp (cat_prod_corec f) (cat_pr i) $== f i
    := cate_isretr cate_cat_prod_corec_inv f.

  Definition cat_prod_eta {z : A} (f : hom z (cat_prod I x))
    : cat_prod_corec (fun i => cat_comp f (cat_pr i)) $== f
    := cate_issect cate_cat_prod_corec_inv f.

  Definition cat_prod_corec_eta {z : A} {f f' : forall i, hom z (x i)}
    (p : forall i, f i $== f' i)
    : cat_prod_corec f $== cat_prod_corec f'
    := fmap (cate_fun cate_cat_prod_corec) (a := f) (b := f') p.

  Definition cat_prod_pr_eta {z : A} {f f' : hom z (cat_prod I x)}
    (p : forall i, cat_comp f (cat_pr i) $== cat_comp f' (cat_pr i))
    : f $== f'
    := (cat_prod_eta f)^$ $@ cat_prod_corec_eta p $@ cat_prod_eta f'.

End Lemmata.

Section Natural.

  Context (I : Type) {A : Type} `{Is1Cat A} (x : I -> A) `{!Product I x}.

  (** [z] to the product of the [hom z (x i)], contravariant in [z]. *)
  Definition prod_0gpd_yon (z : wild_op A) : ZeroGpd
    := prod_0gpd I (fun i => opyon_0gpd (A := A) z (x i)).

  Global Instance is0functor_prod_0gpd_yon : Is0Functor prod_0gpd_yon.
  Proof.
    intros a b f; unfold wild_op in *; change (hom b a) in f.
    exact (Build_Fun01' (A := prod_0gpd_yon a) (B := prod_0gpd_yon b)
             (fun g i => cat_comp f (g i)) (fun g h p i => f $@L p i)).
  Defined. (* data: a 0-functor, computed with *)

  Global Instance is1functor_prod_0gpd_yon : Is1Functor prod_0gpd_yon.
  Proof.
    snapply Build_Is1Functor; unfold wild_op in *.
    - intros a b f g p r i; exact (p $@R r i).
    - intros a r i; exact (cat_idl _).
    - intros a b c f g r i; exact (cat_assoc_opp _ _ _).
  Defined. (* data: a 1-functor's cells, computed with *)

  Definition natequiv_cat_prod_corec_inv
    : NatEquiv (yon_0gpd (cat_prod I x)) prod_0gpd_yon.
  Proof.
    snapply Build_NatEquiv.
    - intro z; exact (cate_cat_prod_corec_inv I (z := z)).
    - exact (is1natural_yoneda_0gpd (cat_prod I x) prod_0gpd_yon cat_pr).
  Defined. (* data: a natural equivalence, computed with *)

End Natural.

(** The diagonal into a power of [x]. *)
Definition cat_prod_diag {I : Type} {A : Type} `{Is1Cat A} (x : A)
  `{!Product I (fun _ => x)}
  : hom x (cat_prod I (fun _ => x))
  := cat_prod_corec I (fun _ => cat_id x).

(** * 3. Uniqueness *)

(** Products of families equivalent over an equivalence of index types
    are equivalent, through the Yoneda lemma. *)
Definition cate_cat_prod {I J : Type} (ie : I <~> J) {A : Type} `{HasEquivs A}
  (x : I -> A) `{!Product I x} (y : J -> A) `{!Product J y}
  (e : forall i : I, x i $<~> y (ie i))
  : cat_prod I x $<~> cat_prod J y.
Proof.
  napply yon_equiv_0gpd.
  refine (natequiv_compose (natequiv_cat_prod_corec_inv I x) _).
  refine (natequiv_compose _ (natequiv_inverse (natequiv_cat_prod_corec_inv J y))).
  snapply Build_NatEquiv.
  - intro z.
    exact (cate_prod_0gpd ie _ _
             (fun i => cat_equiv_natequiv (natequiv_yon_equiv_0gpd (e i)) z)).
  - snapply Build_Is1Natural.
    intros a b f g j; cbn.
    destruct (eisretr ie j).
    exact (cat_assoc_opp _ _ _).
Defined. (* data: an equivalence, computed with *)

(** [I]-indexed products are unique, however they are constructed. *)
Definition cat_prod_unique {I A : Type} `{HasEquivs A}
  (x : I -> A) `{!Product I x} (y : I -> A) `{!Product I y}
  (e : forall i : I, x i $<~> y i)
  : cat_prod I x $<~> cat_prod I y
  := cate_cat_prod 1 x y e.

(** * 4. The product functor and the empty product *)

Class HasProducts (I A : Type) `{Is1Cat A}
  := has_products : forall x : I -> A, Product I x.
Existing Instance has_products.

Class HasAllProducts (A : Type) `{Is1Cat A}
  := has_all_products : forall I : Type, HasProducts I A.
Existing Instance has_all_products.

Global Instance is0functor_cat_prod (I : Type) (A : Type) `{HasProducts I A}
  : Is0Functor (fun x : I -> A => cat_prod I x)
  := fun x y f => cat_prod_corec I (fun i => cat_comp (cat_pr i) (f i)).

Global Instance is1functor_cat_prod (I : Type) (A : Type) `{HasProducts I A}
  : Is1Functor (fun x : I -> A => cat_prod I x).
Proof.
  snapply Build_Is1Functor.
  - intros x y f g p.
    exact (cat_prod_corec_eta I (fun i => cat_pr i $@L p i)).
  - intro x.
    refine (_ $@ cat_prod_eta I (cat_id _)).
    exact (cat_prod_corec_eta I (fun i => cat_idr _ $@ (cat_idl _)^$)).
  - intros x y z f g.
    snapply cat_prod_pr_eta; intro i.
    refine (cat_prod_beta _ _ _ $@ _).
    refine (_ $@ cat_assoc _ _ _).
    refine (_ $@ (_ $@L (cat_prod_beta I _ i)^$)).
    refine (_ $@ cat_assoc_opp _ _ _).
    refine (_ $@ ((cat_prod_beta I _ i)^$ $@R _)).
    exact (cat_assoc _ _ _).
Defined. (* data: a 1-functor's cells, computed with *)

Definition isterminal_prodempty {A : Type} `{Is1Cat A} {z : A}
  `{!Product Empty (fun _ => z)}
  : IsWildTerminal (cat_prod Empty (fun _ => z)).
Proof.
  intro a.
  snrefine (cat_prod_corec _ _; fun f => cat_prod_pr_eta _ _); intros [].
Defined. (* data: the map to a terminal object, computed with *)

(** * 5. Products in Type and in ZeroGpd *)

Global Instance hasallproducts_type `{Funext} : HasAllProducts Type.
Proof.
  intros I x.
  snapply Build_Product.
  - exact (forall i : I, x i).
  - intros i f; exact (f i).
  - intros Z f a i; exact (f i a).
  - intros Z f i a; reflexivity.
  - intros Z f g p a.
    exact (path_forall _ _ (fun i => p i a)).
Defined. (* data: products of types, computed with *)

Example cat_pr_type `{Funext} (x : Bool -> Type) (f : forall b, x b)
  : @cat_pr Bool Type _ _ _ _ _ x _ true f = f true
  := idpath.

(** No function extensionality: the 2-cells of the product 0-groupoid
    are families of 2-cells. *)
Global Instance hasallproducts_0gpd : HasAllProducts ZeroGpd.
Proof.
  intros I x.
  snapply Build_Product.
  - exact (prod_0gpd I x).
  - exact prod_0gpd_pr.
  - intro G; exact equiv_prod_0gpd_corec.
  - intros G f i a; reflexivity.
  - intros G f g p a i.
    exact (p i a).
Defined. (* data: products of 0-groupoids, computed with *)

Example cat_prod_corec_0gpd (I : Type) (G : ZeroGpd) (H : I -> ZeroGpd)
  (f : forall i, hom G (H i)) (g : G) (i : I)
  : cat_prod_corec I f g i = f i g
  := idpath.

Example cat_prod_diag_0gpd (G : ZeroGpd) (g : G) (b : Bool)
  : cat_prod_diag (I := Bool) G g b = g
  := idpath.
