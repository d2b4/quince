(** Products, the terminal object and pullbacks in the wild category
    of 0-groupoids. The product of a family of 0-groupoids is the type
    of dependent functions with morphisms taken pointwise; its
    projections and corecursor make 0-functors into it the families of
    0-functors into its factors, and a family of equivalences over an
    equivalence of index types gives an equivalence of products. The
    binary product, the unit 0-groupoid, terminal in [ZeroGpd], and the
    pullback of two 0-functors into a common target, whose objects
    carry a morphism between the two images and whose morphisms are
    those of the product, with its flip an equivalence.

    Composition is diagrammatic, as in [WildZeroGpd]: [cat_comp F G]
    is [F] then [G].

    Re-proved from Coq-HoTT WildCat.ZeroGroupoid ([prod_0gpd],
    [prod_0gpd_pr], [equiv_prod_0gpd_corec], [cate_prod_0gpd],
    [binprod_0gpd], [binprod_0gpd_pair], [binprod_0gpd_pr1],
    [binprod_0gpd_pr2], [equiv_binprod_0gpd_corec], [Unit_0gpd],
    [is_terminal_unit_0gpd], [pullback_0gpd], its projections,
    [pullback_0gpd_glue], [equiv_pullback_0gpd_corec],
    [pullback_0gpd_homotopic], [flip_pullback_0gpd],
    [involutive_flip_pullback_0gpd], [cate_flip_pullback_0gpd]; the
    module names no author).

    Contents:
    1. Products of families
    2. Binary products and the terminal 0-groupoid
    3. Pullbacks

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildInitialTerminal,
    WildOpposite, WildProd, WildSum, WildPiSigma, WildEquiv,
    WildNatTrans, WildFunctorCat, WildZeroGpd; HoTT Basics.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildInitialTerminal WildOpposite
  WildProd WildSum WildPiSigma WildEquiv WildNatTrans WildFunctorCat WildZeroGpd.

Local Open Scope wild_scope.

(** * 1. Products of families *)

Definition prod_0gpd (I : Type) (G : I -> ZeroGpd) : ZeroGpd
  := Build_ZeroGpd (forall i, G i) _ _ _ _.

Definition prod_0gpd_pr {I : Type} {G : I -> ZeroGpd} (i : I) : hom (prod_0gpd I G) (G i)
  := Build_Fun01' (B := G i) (fun f => f i) (fun f g p => p i).

Definition equiv_prod_0gpd_corec {I : Type} {G : ZeroGpd} {H : I -> ZeroGpd}
  : (forall i, hom G (H i)) <~> hom G (prod_0gpd I H).
Proof.
  snapply Build_Equiv.
  { intro f.
    exact (Build_Fun01' (B := prod_0gpd I H) (fun x i => f i x)
             (fun x y p i => fmap (f i) p)). }
  snapply Build_IsEquiv.
  - intros f i; exact (cat_comp f (prod_0gpd_pr i)).
  - intro f; reflexivity.
  - intro f; reflexivity.
  - intro f; reflexivity.
Defined. (* data: an equivalence of types, computed with *)

Example prod_0gpd_pr_apply {I : Type} {G : I -> ZeroGpd} (f : prod_0gpd I G) (i : I)
  : prod_0gpd_pr i f = f i
  := idpath.

(** A family of equivalences over an equivalence of the index types. *)
Definition cate_prod_0gpd {I J : Type} (ie : I <~> J)
  (G : I -> ZeroGpd) (H : J -> ZeroGpd) (f : forall i : I, G i $<~> H (ie i))
  : prod_0gpd I G $<~> prod_0gpd J H.
Proof.
  snapply cate_adjointify.
  - snapply (Build_Fun01' (A := prod_0gpd I G) (B := prod_0gpd J H)).
    + intros h j.
      exact (transport H (eisretr ie j) (cate_fun (f (ie^-1 j)) (h _))).
    + intros g h p j; cbn.
      destruct (eisretr ie j); cbn.
      exact (fmap _ (p _)).
  - exact (equiv_prod_0gpd_corec
             (fun i => cat_comp (prod_0gpd_pr (ie i)) (cate_fun (f i)^-1$))).
  - intros h j; cbn.
    destruct (eisretr ie j); cbn.
    exact (cate_isretr (f _) _).
  - intros g i; cbn.
    refine (Hom_path (ap (cate_fun (f i)^-1$) (transport2 _ (eisadj ie i) _)) $@ _).
    rewrite <- (transport_compose H ie (eissect ie i)).
    destruct (eissect ie i); cbn.
    exact (cate_issect (f _) _).
Defined. (* data: an equivalence of 0-groupoids, computed with *)

(** * 2. Binary products and the terminal 0-groupoid *)

Section BinProd.

  Context (G H : ZeroGpd).

  Definition binprod_0gpd : ZeroGpd := Build_ZeroGpd (G * H) _ _ _ _.

  Definition binprod_0gpd_pair (g : G) (h : H) : binprod_0gpd := (g, h).

  Definition binprod_0gpd_pr1 : hom binprod_0gpd G
    := Build_Fun01' (A := binprod_0gpd) fst (fun x y => fst).

  Definition binprod_0gpd_pr2 : hom binprod_0gpd H
    := Build_Fun01' (A := binprod_0gpd) snd (fun x y => snd).

  Definition equiv_binprod_0gpd_corec (K : ZeroGpd)
    : (hom K G) * (hom K H) <~> hom K binprod_0gpd.
  Proof.
    snapply Build_Equiv.
    { intros [f g].
      exact (Build_Fun01' (B := binprod_0gpd) (fun k => (f k, g k))
               (fun x y p => (fmap f p, fmap g p))). }
    snapply Build_IsEquiv.
    - exact (fun f => (cat_comp f binprod_0gpd_pr1, cat_comp f binprod_0gpd_pr2)).
    - intro f; reflexivity.
    - intros [f g]; reflexivity.
    - intros [f g]; reflexivity.
  Defined. (* data: an equivalence of types, computed with *)

End BinProd.

Example binprod_0gpd_pr1_pair (G H : ZeroGpd) (g : G) (h : H)
  : binprod_0gpd_pr1 G H (binprod_0gpd_pair G H g h) = g
  := idpath.

Definition Unit_0gpd : ZeroGpd := Build_ZeroGpd Unit _ _ _ _.

Global Instance is_terminal_unit_0gpd : IsWildTerminal Unit_0gpd
  := fun G => (Build_Fun01' (B := Unit_0gpd) (fun _ => tt) (fun _ _ _ => tt);
               fun g a => tt).

Example mor_terminal_unit_0gpd (G : ZeroGpd) (x : G)
  : (mor_terminal G Unit_0gpd : Fun01 G Unit_0gpd) x = tt
  := idpath.

(** * 3. Pullbacks *)

Section ZeroGpdPullback.

  Context {G H K : ZeroGpd} (g : hom G K) (h : hom H K).

  (** The objects carry a morphism between the two images; no 2-cells
      are assumed, so the morphisms are those of the two corners, induced
      from the product. *)
  Definition pullback_0gpd : ZeroGpd
    := @zerogpd_induced {x : G & {y : H & g x $== h y}} (binprod_0gpd G H)
         (fun '(x; (y; p)) => (x, y)).

  Definition pullback_0gpd_pr1 : hom pullback_0gpd G
    := cat_comp (zerogpd_induced_map _) (binprod_0gpd_pr1 G H).

  Definition pullback_0gpd_pr2 : hom pullback_0gpd H
    := cat_comp (zerogpd_induced_map _) (binprod_0gpd_pr2 G H).

  Definition pullback_0gpd_glue
    : cat_comp pullback_0gpd_pr1 g $== cat_comp pullback_0gpd_pr2 h
    := fun '(x; (y; p)) => p.

  Definition equiv_pullback_0gpd_corec {Z : ZeroGpd}
    : {f1 : hom Z G & {f2 : hom Z H & cat_comp f1 g $== cat_comp f2 h}}
        <~> hom Z pullback_0gpd.
  Proof.
    snapply Build_Equiv.
    { intros [f1 [f2 q]].
      exact (Build_Fun01' (B := pullback_0gpd) (fun z => (f1 z; (f2 z; q z)))
               (fun z z' p => (fmap f1 p, fmap f2 p))). }
    snapply Build_IsEquiv.
    - intro f.
      exact (cat_comp f pullback_0gpd_pr1; (cat_comp f pullback_0gpd_pr2;
               fun z => pullback_0gpd_glue (f z))).
    - intro f; reflexivity.
    - intros [f1 [f2 q]]; reflexivity.
    - intros [f1 [f2 q]]; reflexivity.
  Defined. (* data: an equivalence of types, computed with *)

  Definition pullback_0gpd_homotopic {Z : ZeroGpd} (j k : hom Z pullback_0gpd)
    (p1 : cat_comp j pullback_0gpd_pr1 $== cat_comp k pullback_0gpd_pr1)
    (p2 : cat_comp j pullback_0gpd_pr2 $== cat_comp k pullback_0gpd_pr2)
    : j $== k
    := fun z => (p1 z, p2 z).

End ZeroGpdPullback.

Example pullback_0gpd_pr1_apply {G H K : ZeroGpd} (g : hom G K) (h : hom H K)
  (x : G) (y : H) (p : g x $== h y)
  : pullback_0gpd_pr1 g h (x; (y; p)) = x
  := idpath.

Definition flip_pullback_0gpd {G H K : ZeroGpd} (g : hom G K) (h : hom H K)
  : hom (pullback_0gpd g h) (pullback_0gpd h g).
Proof.
  snapply (Build_Fun01' (A := pullback_0gpd g h) (B := pullback_0gpd h g)).
  - intros [x [y p]]; exact (y; (x; p^$)).
  - intros [x1 [y1 p1]] [x2 [y2 p2]] [q1 q2]; exact (q2, q1).
Defined. (* data: a 0-functor, computed with *)

Definition involutive_flip_pullback_0gpd {G H K : ZeroGpd} (g : hom G K) (h : hom H K)
  : cat_comp (flip_pullback_0gpd h g) (flip_pullback_0gpd g h) $== cat_id _.
Proof.
  intros [x [y p]]; exact (cat_id x, cat_id y).
Defined. (* data: a 2-cell of 0-groupoids, computed with *)

Definition cate_flip_pullback_0gpd {G H K : ZeroGpd} (g : hom G K) (h : hom H K)
  : pullback_0gpd g h $<~> pullback_0gpd h g
  := cate_adjointify (flip_pullback_0gpd g h) (flip_pullback_0gpd h g)
       (involutive_flip_pullback_0gpd g h) (involutive_flip_pullback_0gpd h g).
