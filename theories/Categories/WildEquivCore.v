(** The core of a wild category with equivalences, and bi-invertible
    morphisms. The core [core A] has the objects of [A] and its
    equivalences as morphisms, with the 2-cells of the underlying
    morphisms; it is a wild 1-groupoid with equivalences of its own.
    Initial objects are unique up to equivalence and so are terminal
    objects, and an object equivalent to an initial (terminal) one is
    initial (terminal). In any wild 1-category the bi-invertible
    morphisms, those with a left and a right inverse up to 2-cells,
    give a [HasEquivs] structure.

    Composition is diagrammatic, as in [WildEquiv]. The terminal
    statements are proved directly rather than from the initial ones in
    the opposite category.

    Re-proved from Coq-HoTT WildCat.Equiv ([core], [uncore],
    [isgraph_core], [is01cat_core], [is2graph_core], [is01cat_core_hom],
    [is0gpd_core_hom], [is0functor_core_postcomp],
    [is0functor_core_precomp], [is1cat_core], [is0gpd_core],
    [is1gpd_core], [hasequivs_core], [hasmorext_core], [cate_isinitial],
    [cate_isterminal], [isinitial_cate], [isterminal_cate],
    [Cat_IsBiInv], [Cat_BiInv], [cat_inverses_homotopic],
    [cat_eissect], [cat_hasequivs]; the module names no author).

    Contents:
    1. The core
    2. Initial and terminal objects up to equivalence
    3. Bi-invertible morphisms

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Equiv (the core, initial and
    terminal objects up to equivalence, bi-invertible morphisms); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 719 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildInitialTerminal WildStrong
  WildGroupoid WildEquiv WildEquivMove.

Local Open Scope wild_scope.

(** * 1. The core *)

Record core (A : Type) := { uncore : A }.
Arguments uncore {A} c.
Arguments Build_core {A} a : rename.

Section Core.

  Context {A : Type} `{HasEquivs A}.

  Global Instance hom_core : Hom (core A) := fun a b => uncore a $<~> uncore b.

  Global Instance catid_core : CatId (core A) := fun a => id_cate (uncore a).

  Global Instance catcomp_core : CatComp (core A) := fun a b c f g => compose_cate f g.

  Global Instance is2graph_core : Is2Graph (core A)
    := fun a b (f g : uncore a $<~> uncore b) => cate_fun f $== cate_fun g.

  Global Instance catid_core_hom (a b : core A) : CatId (hom a b)
    := fun f : uncore a $<~> uncore b =>
         @cat_id _ (is2graph_hom (uncore a) (uncore b)) (is1cat_hom_id _ _) (cate_fun f).

  Global Instance catcomp_core_hom (a b : core A) : CatComp (hom a b)
    := fun (f g h : uncore a $<~> uncore b) (p : cate_fun f $== cate_fun g)
         (q : cate_fun g $== cate_fun h) =>
         @cat_comp _ (is2graph_hom (uncore a) (uncore b)) (is1cat_hom_comp _ _) _ _ _ p q.

  Global Instance is0gpd_core_hom (a b : core A) : Is0Gpd (hom a b)
    := fun (f g : uncore a $<~> uncore b) (p : cate_fun f $== cate_fun g) =>
         @gpd_rev _ (is2graph_hom (uncore a) (uncore b)) _ _ (is0gpd_hom _ _) _ _ p.

  Global Instance is0functor_core_postcomp (a b c : core A) (h : hom b c)
    : Is0Functor (cat_postcomp a h)
    := fun (f g : uncore a $<~> uncore b) (p : cate_fun f $== cate_fun g) =>
         compose_cate_fun f h $@ (p $@R cate_fun h) $@ (compose_cate_fun g h)^$.

  Global Instance is0functor_core_precomp (a b c : core A) (h : hom a b)
    : Is0Functor (cat_precomp c h)
    := fun (f g : uncore b $<~> uncore c) (p : cate_fun f $== cate_fun g) =>
         compose_cate_fun h f $@ (cate_fun h $@L p) $@ (compose_cate_fun h g)^$.

  Global Instance is1cat_core : Is1Cat (core A).
  Proof.
    snapply Build_Is1Cat; try exact _.
    - intros a b c d f g h; exact (compose_cate_assoc f g h).
    - intros a b c d f g h; exact (compose_cate_assoc_opp f g h).
    - intros a b f; exact (compose_cate_idl f).
    - intros a b f; exact (compose_cate_idr f).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Global Instance is0gpd_core : Is0Gpd (core A)
    := fun a b (f : uncore a $<~> uncore b) => f^-1$.

  Global Instance is1gpd_core : Is1Gpd (core A).
  Proof.
    snapply Build_Is1Gpd.
    - intros a b f.
      exact (compose_cate_fun f f^-1$ $@ cate_issect f $@ (id_cate_fun _)^$).
    - intros a b f.
      exact (compose_cate_fun f^-1$ f $@ cate_isretr f $@ (id_cate_fun _)^$).
  Defined. (* data: a wild-category structure or cell, computed with *)

  (** Every morphism of the core is an equivalence. *)
  Global Instance hasequivs_core : HasEquivs (core A).
  Proof.
    snapply Build_HasEquivs.
    - exact (fun a b => hom a b).
    - exact (fun a b f => Unit).
    - exact (fun a b f => f).
    - exact (fun a b f => tt).
    - exact (fun a b f _ => f).
    - intros a b f fe; exact (cat_id (cate_fun f)).
    - exact (fun a b (f : uncore a $<~> uncore b) => f^-1$).
    - intros a b f.
      exact (compose_cate_fun f f^-1$ $@ cate_issect f $@ (id_cate_fun _)^$).
    - intros a b f.
      exact (compose_cate_fun f^-1$ f $@ cate_isretr f $@ (id_cate_fun _)^$).
    - exact (fun a b f g r s => tt).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Example uncore_build (a : A) : uncore (Build_core a) = a := idpath.

End Core.

Global Instance hasmorext_core {A : Type} `{HasEquivs A} `{!HasMorExt A}
  (H2 : forall (x y : core A) (f g : uncore x $<~> uncore y), IsEquiv (@ap _ _ cate_fun f g))
  : HasMorExt (core A).
Proof.
  intros x y f g.
  snapply isequiv_homotopic.
  - exact (@Hom_path _ _ _ (cate_fun f) (cate_fun g) o @ap _ _ cate_fun f g).
  - exact (@isequiv_compose _ _ _ _ (H2 x y f g) _
             (isequiv_hom_path (uncore x) (uncore y) (cate_fun f) (cate_fun g))).
  - intro p; by destruct p.
Defined. (* data: a wild-category structure or cell, computed with *)

(** * 2. Initial and terminal objects up to equivalence *)

Section InitialTerminal.

  Context {A : Type} `{HasEquivs A}.

  Definition cate_isinitial (x y : A) : IsWildInitial x -> IsWildInitial y -> x $<~> y
    := fun inx iny =>
         cate_adjointify (inx y).1 (iny x).1
           (((iny y).2 _)^$ $@ (iny y).2 (cat_id y))
           (((inx x).2 _)^$ $@ (inx x).2 (cat_id x)).

  Definition cate_isterminal (x y : A) : IsWildTerminal x -> IsWildTerminal y -> y $<~> x
    := fun tx ty =>
         cate_adjointify (tx y).1 (ty x).1
           (((tx x).2 _)^$ $@ (tx x).2 (cat_id x))
           (((ty y).2 _)^$ $@ (ty y).2 (cat_id y)).

  Definition isinitial_cate (x y : A) (f : x $<~> y) (inx : IsWildInitial x)
    : IsWildInitial y
    := fun z => (cat_comp (cate_fun f^-1$) (inx z).1;
                 fun g => (_ $@L (inx z).2 (cat_comp (cate_fun f) g)) $@ compose_V_hh f g).

  Definition isterminal_cate (x y : A) (f : y $<~> x) (tx : IsWildTerminal x)
    : IsWildTerminal y
    := fun z => (cat_comp (tx z).1 (cate_fun f^-1$);
                 fun g => ((tx z).2 (cat_comp g (cate_fun f)) $@R _) $@ compose_hh_V g f).

End InitialTerminal.

(** * 3. Bi-invertible morphisms *)

(** A right inverse [cat_equiv_inv] and a left inverse
    [cat_equiv_inv'], up to 2-cells. *)
Class Cat_IsBiInv {A : Type} `{Is1Cat A} {x y : A} (f : hom x y) := {
  cat_equiv_inv : hom y x ;
  cat_eisretr : cat_comp cat_equiv_inv f $== cat_id y ;
  cat_equiv_inv' : hom y x ;
  cat_eissect' : cat_comp f cat_equiv_inv' $== cat_id x }.

Arguments cat_equiv_inv {A _ _ _ _ _ x y} f {_}.
Arguments cat_eisretr {A _ _ _ _ _ x y} f {_}.
Arguments cat_equiv_inv' {A _ _ _ _ _ x y} f {_}.
Arguments cat_eissect' {A _ _ _ _ _ x y} f {_}.

Record Cat_BiInv (A : Type) `{Is1Cat A} (x y : A) := {
  cat_equiv_fun : hom x y ;
  cat_equiv_isequiv : Cat_IsBiInv cat_equiv_fun }.

Arguments cat_equiv_fun {A _ _ _ _ _ x y} _.
Arguments cat_equiv_isequiv {A _ _ _ _ _ x y} _.
Existing Instance cat_equiv_isequiv.

Definition cat_inverses_homotopic {A : Type} `{Is1Cat A} {x y : A} (f : hom x y)
  {bif : Cat_IsBiInv f}
  : cat_equiv_inv f $== cat_equiv_inv' f
  := (cat_idr _)^$ $@ (_ $@L (cat_eissect' f)^$) $@ cat_assoc _ f _
       $@ (cat_eisretr f $@R _) $@ cat_idl _.

Definition cat_eissect {A : Type} `{Is1Cat A} {x y : A} (f : hom x y) {bif : Cat_IsBiInv f}
  : cat_comp f (cat_equiv_inv f) $== cat_id x
  := (f $@L cat_inverses_homotopic f) $@ cat_eissect' f.

(** The bi-invertible morphisms are equivalences in any wild 1-category. *)
Definition cat_hasequivs (A : Type) `{Is1Cat A} : HasEquivs A.
Proof.
  snapply Build_HasEquivs.
  - exact (Cat_BiInv A).
  - exact (fun x y f => Cat_IsBiInv f).
  - exact (fun x y f => cat_equiv_fun f).
  - exact (fun x y f => cat_equiv_isequiv f).
  - exact (fun x y f fe => {| cat_equiv_fun := f ; cat_equiv_isequiv := fe |}).
  - intros x y f fe; exact (cat_id f).
  - exact (fun x y f => cat_equiv_inv (cat_equiv_fun f)).
  - intros x y f; exact (cat_eissect (cat_equiv_fun f)).
  - intros x y f; exact (cat_eisretr (cat_equiv_fun f)).
  - intros x y f g r s; exact (Build_Cat_IsBiInv _ _ _ _ _ _ x y f g r g s).
Defined. (* data: a wild-category structure or cell, computed with *)

Example cate_fun_cat_hasequivs {A : Type} `{Is1Cat A} {x y : A} (f : Cat_BiInv A x y)
  : @cate_fun A _ _ _ _ _ (cat_hasequivs A) x y f = cat_equiv_fun f
  := idpath.
