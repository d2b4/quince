(** The wild 1-category of wild 0-groupoids. A 0-groupoid is a type
    with morphisms, identities, composites and reversals, and no laws;
    its morphisms are 0-functors, and a 2-cell between two of them is a
    transformation, with no naturality. Composition, identities and
    the unit and associativity laws hold pointwise by [cat_id], so
    [ZeroGpd] is a wild 1-category, and its equivalences are the
    bi-invertible 0-functors. An equivalence reflects morphisms, and
    the four moves across it are recorded. A 0-functor is bi-invertible
    exactly when it is split essentially surjective and reflects
    morphisms, [IsSurjInj] of [WildEquivGpd]; this form is often easier
    to prove. A map into a 0-groupoid induces a 0-groupoid on its
    domain.

    Composition is diagrammatic, as in section 7: [cat_comp F G] is the
    0-functor [F] then [G], [G o F], and a 2-cell [p] then [q] is
    [fun x => p x $@ q x].

    Re-proved from Coq-HoTT WildCat.ZeroGroupoid ([ZeroGpd],
    [zerogpd_graph], [is1cat_0gpd], [hasequivs_0gpd], [equiv_fun_0gpd],
    [isinj_equiv_0gpd], [isinj_isequiv_0gpd], the four [move*_0gpd]
    lemmas, [issurjinj_equiv_0gpd], [isequiv_0gpd_issurjinj],
    [zerogpd_induced], [zerogpd_induced_map]; the module names no
    author). The record's fields are named for [ZeroGpd], as
    [WildGraph]'s are; its graph structure is given directly rather
    than induced from [WildGraph], with the same hom-types. Products,
    the terminal 0-groupoid and pullbacks are in [WildZeroGpdLimits].

    Contents:
    1. The wild category of 0-groupoids
    2. Equivalences of 0-groupoids
    3. Equivalences are the injective essentially surjective functors
    4. Induced 0-groupoids

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.ZeroGroupoid (the wild category
    of 0-groupoids, its equivalences, induced 0-groupoids); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 333 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildOpposite WildEquiv
  WildEquivCore WildNatTrans WildFunctorCat WildEquivGpd.

Local Open Scope wild_scope.

(** * 1. The wild category of 0-groupoids *)

Record ZeroGpd := {
  zerogpd_carrier :> Type ;
  hom_zerogpd_carrier :: Hom zerogpd_carrier ;
  catid_zerogpd_carrier :: CatId zerogpd_carrier ;
  catcomp_zerogpd_carrier :: CatComp zerogpd_carrier ;
  is0gpd_zerogpd_carrier :: Is0Gpd zerogpd_carrier }.

(** A 0-groupoid has an underlying graph. *)
Definition zerogpd_graph (G : ZeroGpd) : WildGraph := Build_WildGraph G _.

Global Instance hom_0gpd : Hom ZeroGpd := fun G H => Fun01 G H.

Global Instance is2graph_0gpd : Is2Graph ZeroGpd
  := fun G H (F K : Fun01 G H) => F $=> K.

Global Instance catid_0gpd : CatId ZeroGpd := fun G => fun01_id.

Global Instance catcomp_0gpd : CatComp ZeroGpd
  := fun G H K (F : Fun01 G H) (L : Fun01 H K) => fun01_compose F L.

Global Instance is1cat_0gpd : Is1Cat ZeroGpd.
Proof.
  snapply Build_Is1Cat.
  - intros G H F; exact (trans_id (fun01_F F)).
  - intros G H F K L p q; exact (trans_comp p q).
  - intros G H F K p x; exact (p x)^$.
  - intros G H K L F F' p x; exact (fmap L (p x)).
  - intros G H K F L L' p x; exact (p (F x)).
  - intros G H K L F F' F'' x; exact (cat_id _).
  - intros G H K L F F' F'' x; exact (cat_id _).
  - intros G H F x; exact (cat_id _).
  - intros G H F x; exact (cat_id _).
Defined. (* data: a wild-category structure, computed with *)

Example cat_comp_0gpd_apply {G H K : ZeroGpd} (F : hom G H) (L : hom H K) (x : G)
  : (cat_comp F L : Fun01 G K) x = L (F x)
  := idpath.

Global Instance hasequivs_0gpd : HasEquivs ZeroGpd := cat_hasequivs ZeroGpd.

(** * 2. Equivalences of 0-groupoids *)

Definition equiv_fun_0gpd {G H : ZeroGpd} (f : G $<~> H) : G -> H
  := fun01_F (cate_fun f).

Example equiv_fun_0gpd_id (G : ZeroGpd) (x : G) : equiv_fun_0gpd (id_cate G) x = x
  := idpath.

Section Moves.

  Context {G H : ZeroGpd} (f : G $<~> H).

  (** An equivalence reflects morphisms. *)
  Definition isinj_equiv_0gpd {x y : G}
    (h : equiv_fun_0gpd f x $== equiv_fun_0gpd f y)
    : x $== y
    := (cate_issect f x)^$ $@ fmap (equiv_fun_0gpd f^-1$) h $@ cate_issect f y.

  Definition moveR_equiv_V_0gpd {x : H} {y : G} (p : x $== equiv_fun_0gpd f y)
    : equiv_fun_0gpd f^-1$ x $== y
    := fmap (equiv_fun_0gpd f^-1$) p $@ cate_issect f y.

  Definition moveL_equiv_V_0gpd {x : H} {y : G} (p : equiv_fun_0gpd f y $== x)
    : y $== equiv_fun_0gpd f^-1$ x
    := (cate_issect f y)^$ $@ fmap (equiv_fun_0gpd f^-1$) p.

  Definition moveR_equiv_M_0gpd {x : G} {y : H} (p : x $== equiv_fun_0gpd f^-1$ y)
    : equiv_fun_0gpd f x $== y
    := fmap (equiv_fun_0gpd f) p $@ cate_isretr f y.

  Definition moveL_equiv_M_0gpd {x : G} {y : H} (p : equiv_fun_0gpd f^-1$ y $== x)
    : y $== equiv_fun_0gpd f x
    := (cate_isretr f y)^$ $@ fmap (equiv_fun_0gpd f) p.

End Moves.

Definition isinj_isequiv_0gpd {G H : ZeroGpd} (f : hom G H) `{!Cat_IsBiInv f}
  {x y : G} (h : f x $== f y)
  : x $== y
  := isinj_equiv_0gpd (Build_Cat_BiInv _ _ _ _ _ _ _ _ f _) h.

(** * 3. Equivalences are the injective essentially surjective functors *)

Global Instance issurjinj_equiv_0gpd {G H : ZeroGpd} (f : G $<~> H)
  : IsSurjInj (equiv_fun_0gpd f)
  := {| esssurj_issurjinj := fun y => (equiv_fun_0gpd f^-1$ y; cate_isretr f y) ;
        essinj := fun x y h => isinj_equiv_0gpd f h |}.

Definition isequiv_0gpd_issurjinj {G H : ZeroGpd} (F : hom G H) `{!IsSurjInj F}
  : Cat_IsBiInv F
  := catie_adjointify F (Build_Fun01 (surjinj_inv F))
       (eisretr0gpd_inv F) (eissect0gpd_inv F).

(** * 4. Induced 0-groupoids *)

(** A map into a 0-groupoid makes its domain a 0-groupoid, with the
    morphisms of the images. *)
Definition zerogpd_induced {A : Type} {G : ZeroGpd} (f : A -> G) : ZeroGpd
  := Build_ZeroGpd A (hom_induced f) (catid_induced f) (catcomp_induced f)
       (is0gpd_induced f).

Definition zerogpd_induced_map {A : Type} {G : ZeroGpd} (f : A -> G)
  : hom (zerogpd_induced f) G
  := Build_Fun01' (A := zerogpd_induced f) f (fun a b g => g).

Example zerogpd_induced_hom {A : Type} {G : ZeroGpd} (f : A -> G) (a b : zerogpd_induced f)
  : hom a b = hom (f a) (f b)
  := idpath.
