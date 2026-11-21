(** Equivalences in the wild categories of wild categories (a): an
    equivalence of the opposite is an equivalence the other way; the
    equivalences of the universe are the equivalences of types; those of
    a product are pairs of equivalences; those of an induced wild
    category are the equivalences between the images.

    Re-proved from Coq-HoTT WildCat.Equiv ([hasequivs_op],
    [isequiv_op]), WildCat.Universe ([hasequivs_type], [catie_isequiv]),
    WildCat.Prod ([hasequivs_prod], [isequivs_prod]) and WildCat.Induced
    ([hasequivs_induced]); the modules name no author. These are the
    instances wild categories (a) left for this node.

    Contents:
    1. Opposites
    2. The universe
    3. Products
    4. Induced wild categories

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Equiv, Universe, Prod, Induced
    (the `HasEquivs` instances); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 1267 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildStrong WildOpposite
  WildUniverse WildProd WildEquiv.

Local Open Scope wild_scope.

(** * 1. Opposites *)

Global Instance hasequivs_op {A : Type} `{HasEquivs A} : HasEquivs (wild_op A).
Proof.
  snapply Build_HasEquivs; unfold wild_op in *.
  - exact (fun a b : A => b $<~> a).
  - exact (fun (a b : A) (f : hom b a) => CatIsEquiv f).
  - exact (fun (a b : A) (f : b $<~> a) => cate_fun f).
  - exact (fun (a b : A) (f : b $<~> a) => cate_isequiv f).
  - exact (fun (a b : A) (f : hom b a) (fe : CatIsEquiv f) => @Build_CatEquiv A _ _ _ _ _ _ b a f fe).
  - exact (fun (a b : A) (f : hom b a) (fe : CatIsEquiv f) =>
             @cate_buildequiv_fun A _ _ _ _ _ _ b a f fe).
  - exact (fun (a b : A) (f : b $<~> a) => cate_fun f^-1$).
  - exact (fun (a b : A) (f : b $<~> a) => @cate_isretr A _ _ _ _ _ _ b a f).
  - exact (fun (a b : A) (f : b $<~> a) => @cate_issect A _ _ _ _ _ _ b a f).
  - exact (fun (a b : A) (f : hom b a) (g : hom a b) r s => @catie_adjointify A _ _ _ _ _ _ b a f g s r).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance isequiv_op {A : Type} `{HasEquivs A} {a b : A} (f : hom a b)
  {ief : CatIsEquiv f}
  : @CatIsEquiv (wild_op A) _ _ _ _ _ _ b a f
  := ief.

(** * 2. The universe *)

Global Instance hasequivs_type : HasEquivs Type.
Proof.
  snapply Build_HasEquivs.
  - exact Equiv.
  - exact (fun (A B : Type) (f : A -> B) => IsEquiv f).
  - exact (fun A B (f : A <~> B) => equiv_fun f).
  - exact (fun A B (f : A <~> B) => equiv_isequiv f).
  - exact (fun A B (f : A -> B) (fe : IsEquiv f) => Build_Equiv A B f fe).
  - intros A B f fe x; reflexivity.
  - exact (fun A B (f : A <~> B) => f^-1).
  - exact (fun A B (f : A <~> B) => eissect f).
  - exact (fun A B (f : A <~> B) => eisretr f).
  - exact (fun A B (f : A -> B) (g : B -> A) r s => isequiv_adjointify f g r s).
Defined. (* data: a wild-category structure or cell, computed with *)

Definition catie_isequiv {A B : Type} {f : hom A B} {fe : IsEquiv f} : CatIsEquiv f := fe.
#[export] Hint Immediate catie_isequiv : typeclass_instances.

Example cate_fun_type {A B : Type} (e : A <~> B) : cate_fun (A := Type) e = equiv_fun e
  := idpath.

(** * 3. Products *)

Global Instance hasequivs_prod {A B : Type} `{HasEquivs A} `{HasEquivs B} : HasEquivs (A * B).
Proof.
  snapply Build_HasEquivs.
  - exact (fun x y => (fst x $<~> fst y) * (snd x $<~> snd y)).
  - exact (fun x y f => CatIsEquiv (fst f) * CatIsEquiv (snd f)).
  - exact (fun x y f => (cate_fun (fst f), cate_fun (snd f))).
  - exact (fun x y f => (cate_isequiv (fst f), cate_isequiv (snd f))).
  - exact (fun x y f fe => (Build_CatEquiv (fst f) (fe := fst fe),
                            Build_CatEquiv (snd f) (fe := snd fe))).
  - exact (fun x y f fe => (cate_buildequiv_fun (fst f) (fe := fst fe),
                            cate_buildequiv_fun (snd f) (fe := snd fe))).
  - exact (fun x y f => (cate_fun (fst f)^-1$, cate_fun (snd f)^-1$)).
  - exact (fun x y f => (cate_issect (fst f), cate_issect (snd f))).
  - exact (fun x y f => (cate_isretr (fst f), cate_isretr (snd f))).
  - exact (fun x y f g r s => (catie_adjointify (fst f) (fst g) (fst r) (fst s),
                               catie_adjointify (snd f) (snd g) (snd r) (snd s))).
Defined. (* data: a wild-category structure or cell, computed with *)

Global Instance isequivs_prod {A B : Type} `{HasEquivs A} `{HasEquivs B}
  {a1 a2 : A} {b1 b2 : B} {f : hom a1 a2} {g : hom b1 b2}
  {ef : CatIsEquiv f} {eg : CatIsEquiv g}
  : @CatIsEquiv (A * B) _ _ _ _ _ _ (a1, b1) (a2, b2) (f, g)
  := (ef, eg).

(** * 4. Induced wild categories *)

Definition hasequivs_induced {A B : Type} (f : A -> B) `{HasEquivs B}
  : @HasEquivs A (hom_induced f) (is2graph_induced f) (catid_induced f) (catcomp_induced f)
      (is1cat_induced f).
Proof.
  snapply Build_HasEquivs.
  - exact (fun a1 a2 => f a1 $<~> f a2).
  - exact (fun a1 a2 (g : hom (f a1) (f a2)) => CatIsEquiv g).
  - exact (fun a1 a2 (g : f a1 $<~> f a2) => cate_fun g).
  - exact (fun a1 a2 (g : f a1 $<~> f a2) => cate_isequiv g).
  - exact (fun a1 a2 (g : hom (f a1) (f a2)) (ge : CatIsEquiv g) => Build_CatEquiv g).
  - exact (fun a1 a2 (g : hom (f a1) (f a2)) (ge : CatIsEquiv g) => cate_buildequiv_fun g).
  - exact (fun a1 a2 (g : f a1 $<~> f a2) => cate_fun g^-1$).
  - exact (fun a1 a2 (g : f a1 $<~> f a2) => cate_issect g).
  - exact (fun a1 a2 (g : f a1 $<~> f a2) => cate_isretr g).
  - exact (fun a1 a2 (g : hom (f a1) (f a2)) h r s => catie_adjointify g h r s).
Defined. (* data: a wild-category structure or cell, computed with *)
