(** Equivalences of wild 0-groupoids, and split essentially surjective
    0-functors. A 0-functor between 0-groupoids is split essentially
    surjective when every object of the codomain comes with an object
    of the domain and a morphism from its image; it is an equivalence,
    [IsSurjInj], when it also reflects morphisms, "surjective and
    injective" in the language of setoids. An equivalence has an
    inverse 0-functor, inverse to it up to transformations. Both
    notions are invariant under transformations, are closed under
    composites, cancel on either side against an equivalence, and so
    transfer across a square of functors commuting up to a
    transformation. On Σ-types over a fixed base, essential
    surjectivity holds exactly when it holds fibrewise, and fibrewise
    equivalences give an equivalence; the converse of the last is not
    stated, as in Coq-HoTT.
    [WildZeroGpd] shows that [IsSurjInj] is equivalent to bi-invertibility
    in the wild category of 0-groupoids.

    Composition is diagrammatic: [p $@ q] is [p] then [q], as in
    Coq-HoTT, and the composite 0-functor is [G o F].

    Re-proved from Coq-HoTT WildCat.EquivGpd ([SplEssSurj], [IsSurjInj],
    [surjinj_inv], [eisretr0gpd_inv], [eissect0gpd_inv],
    [isesssurj_transf], [issurjinj_transf], [isesssurj_compose],
    [issurjinj_compose], the cancellation lemmas, [isesssurj_iff_commsq],
    [issurjinj_iff_commsq], [isesssurj_iff_sigma], [issurjinj_sigma];
    the module names no author).

    Contents:
    1. Split essentially surjective functors and equivalences
    2. Invariance under transformations
    3. Composites and cancellation
    4. Commuting squares and Σ-types

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.EquivGpd; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 252 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildPiSigma
  WildNatTrans.

Local Open Scope wild_scope.

(** * 1. Split essentially surjective functors and equivalences *)

Class SplEssSurj {A B : Type} `{Is0Gpd A} `{Is0Gpd B} (F : A -> B) `{!Is0Functor F}
  := esssurj : forall b : B, {a : A & F a $== b}.

Arguments esssurj {A B _ _ _ _ _ _ _ _} F {_ _} b.

Class IsSurjInj {A B : Type} `{Is0Gpd A} `{Is0Gpd B} (F : A -> B) `{!Is0Functor F} := {
  esssurj_issurjinj :: SplEssSurj F ;
  essinj : forall x y : A, F x $== F y -> x $== y }.

Arguments essinj {A B _ _ _ _ _ _ _ _} F {_ _ x y} f.

Definition surjinj_inv {A B : Type} (F : A -> B) `{IsSurjInj A B F} : B -> A
  := fun b => (esssurj F b).1.

Global Instance is0functor_surjinj_inv {A B : Type} (F : A -> B) `{IsSurjInj A B F}
  : Is0Functor (surjinj_inv F)
  := fun x y f => essinj F ((esssurj F x).2 $@ f $@ ((esssurj F y).2)^$).

(** The inverse is inverse up to transformations, natural or not. *)
Definition eisretr0gpd_inv {A B : Type} (F : A -> B) `{IsSurjInj A B F}
  : F o surjinj_inv F $=> idmap
  := fun b => (esssurj F b).2.

Definition eissect0gpd_inv {A B : Type} (F : A -> B) `{IsSurjInj A B F}
  : surjinj_inv F o F $=> idmap
  := fun a => essinj F (eisretr0gpd_inv F (F a)).

(** The identity is an equivalence, its own inverse. *)
Global Instance issurjinj_idmap {A : Type} `{Is0Gpd A} : IsSurjInj (fun x : A => x)
  := {| esssurj_issurjinj := fun a => exist (fun x : A => x $== a) a (cat_id a) ; essinj := fun x y f => f |}.

Example surjinj_inv_idmap {A : Type} `{Is0Gpd A} (a : A)
  : surjinj_inv (fun x : A => x) a = a
  := idpath.

(** * 2. Invariance under transformations *)

Definition isesssurj_transf {A B : Type} {F G : A -> B} `{SplEssSurj A B F}
  `{!Is0Functor G} (alpha : G $=> F)
  : SplEssSurj G
  := fun b => ((esssurj F b).1; alpha _ $@ (esssurj F b).2).

Definition issurjinj_transf {A B : Type} {F G : A -> B} `{IsSurjInj A B F}
  `{!Is0Functor G} (alpha : G $=> F)
  : IsSurjInj G
  := {| esssurj_issurjinj := isesssurj_transf alpha ;
        essinj := fun x y f => essinj F ((alpha x)^$ $@ f $@ alpha y) |}.

(** * 3. Composites and cancellation *)

Section ComposeAndCancel.

  Context {A B C : Type} `{Is0Gpd A} `{Is0Gpd B} `{Is0Gpd C}
    (G : B -> C) (F : A -> B) `{!Is0Functor G, !Is0Functor F}.

  #[export] Instance isesssurj_compose `{!SplEssSurj G, !SplEssSurj F}
    : SplEssSurj (G o F)
    := fun c => ((esssurj F (esssurj G c).1).1;
                 fmap G (esssurj F (esssurj G c).1).2 $@ (esssurj G c).2).

  #[export] Instance issurjinj_compose `{!IsSurjInj G, !IsSurjInj F}
    : IsSurjInj (G o F)
    := {| esssurj_issurjinj := _ ;
          essinj := fun x y f => essinj F (essinj G f) |}.

  Definition cancelL_isesssurj `{!IsSurjInj G, !SplEssSurj (G o F)}
    : SplEssSurj F
    := fun b => ((esssurj (G o F) (G b)).1; essinj G (esssurj (G o F) (G b)).2).

  Definition iffL_isesssurj `{!IsSurjInj G}
    : SplEssSurj (G o F) <-> SplEssSurj F
    := (fun _ => cancelL_isesssurj, fun _ => isesssurj_compose).

  Definition cancelL_issurjinj `{!IsSurjInj G, !IsSurjInj (G o F)}
    : IsSurjInj F
    := {| esssurj_issurjinj := cancelL_isesssurj ;
          essinj := fun x y f => essinj (G o F) (fmap G f) |}.

  Definition iffL_issurjinj `{!IsSurjInj G}
    : IsSurjInj (G o F) <-> IsSurjInj F
    := (fun _ => cancelL_issurjinj, fun _ => issurjinj_compose).

  Definition cancelR_isesssurj `{!SplEssSurj (G o F)}
    : SplEssSurj G
    := fun c => (F (esssurj (G o F) c).1; (esssurj (G o F) c).2).

  Definition iffR_isesssurj `{!SplEssSurj F}
    : SplEssSurj (G o F) <-> SplEssSurj G
    := (fun _ => cancelR_isesssurj, fun _ => isesssurj_compose).

  Definition cancelR_issurjinj `{!IsSurjInj F, !IsSurjInj (G o F)}
    : IsSurjInj G.
  Proof.
    snapply Build_IsSurjInj.
    - exact cancelR_isesssurj.
    - intros x y f.
      pose (p := (esssurj F x).2); pose (q := (esssurj F y).2); cbn in p, q.
      refine (p^$ $@ _ $@ q).
      apply (fmap F), (essinj (G o F)).
      exact (fmap G p $@ f $@ fmap G q^$).
  Defined. (* data: a wild-category structure or cell, computed with *)

  Definition iffR_issurjinj `{!IsSurjInj F}
    : IsSurjInj (G o F) <-> IsSurjInj G
    := (fun _ => cancelR_issurjinj, fun _ => issurjinj_compose).

End ComposeAndCancel.

Example esssurj_compose_fst {A B C : Type} `{Is0Gpd A} `{Is0Gpd B} `{Is0Gpd C}
  (G : B -> C) (F : A -> B) `{!Is0Functor G, !Is0Functor F}
  `{!SplEssSurj G, !SplEssSurj F} (c : C)
  : (esssurj (G o F) c).1 = (esssurj F (esssurj G c).1).1
  := idpath.

(** * 4. Commuting squares and Σ-types *)

(** With [H] and [K] equivalences, [F] and [G] are essentially
    surjective, or equivalences, together. *)
Definition isesssurj_iff_commsq {A B C D : Type}
  {F : A -> B} {G : C -> D} {H : A -> C} {K : B -> D}
  `{Is0Gpd A} `{Is0Gpd B} `{Is0Gpd C} `{Is0Gpd D}
  `{!Is0Functor H, !IsSurjInj H} `{!Is0Functor K, !IsSurjInj K}
  `{!Is0Functor F} `{!Is0Functor G}
  (p : K o F $=> G o H)
  : SplEssSurj F <-> SplEssSurj G.
Proof.
  split; intros ?.
  - exact (cancelR_isesssurj G H
      (SplEssSurj0 := isesssurj_transf (F := K o F) (fun a => (p a)^$))).
  - exact (cancelL_isesssurj K F (SplEssSurj0 := isesssurj_transf (F := G o H) p)).
Defined. (* data: the witnesses are the essential surjections themselves *)

Definition issurjinj_iff_commsq {A B C D : Type}
  {F : A -> B} {G : C -> D} {H : A -> C} {K : B -> D}
  `{Is0Gpd A} `{Is0Gpd B} `{Is0Gpd C} `{Is0Gpd D}
  `{!Is0Functor H, !IsSurjInj H} `{!Is0Functor K, !IsSurjInj K}
  `{!Is0Functor F} `{!Is0Functor G}
  (p : K o F $=> G o H)
  : IsSurjInj F <-> IsSurjInj G.
Proof.
  split; intros ?.
  - exact (cancelR_issurjinj G H
      (IsSurjInj1 := issurjinj_transf (F := K o F) (fun a => (p a)^$))).
  - exact (cancelL_issurjinj K F (IsSurjInj1 := issurjinj_transf (F := G o H) p)).
Defined. (* data: the witnesses are the equivalence structures themselves *)

(** A fibrewise 0-functor over a fixed base is essentially surjective
    exactly when each fibre's is. *)
Definition isesssurj_iff_sigma {A : Type} (B C : A -> Type)
  `{forall a, Hom (B a)} `{!forall a, CatId (B a)} `{!forall a, CatComp (B a)}
  `{!forall a, Is0Gpd (B a)}
  `{forall a, Hom (C a)} `{!forall a, CatId (C a)} `{!forall a, CatComp (C a)}
  `{!forall a, Is0Gpd (C a)}
  (F : forall a, B a -> C a) `{!forall a, Is0Functor (F a)}
  : SplEssSurj (fun x : sig B => (x.1; F x.1 x.2) : sig C)
    <-> (forall a, SplEssSurj (F a)).
Proof.
  split.
  - intros fs a c.
    destruct (fs (a; c)) as [[a' b] [p q]]; cbn in *.
    destruct p; cbn in q.
    exact (b; q).
  - intros fs [a c].
    exact ((a; (esssurj (F a) c).1); (idpath; (esssurj (F a) c).2)).
Defined. (* data: the witnesses are the essential surjections themselves *)

Definition issurjinj_sigma {A : Type} (B C : A -> Type)
  `{forall a, Hom (B a)} `{!forall a, CatId (B a)} `{!forall a, CatComp (B a)}
  `{!forall a, Is0Gpd (B a)}
  `{forall a, Hom (C a)} `{!forall a, CatId (C a)} `{!forall a, CatComp (C a)}
  `{!forall a, Is0Gpd (C a)}
  (F : forall a, B a -> C a) `{!forall a, Is0Functor (F a)}
  `{!forall a, IsSurjInj (F a)}
  : IsSurjInj (fun x : sig B => (x.1; F x.1 x.2) : sig C).
Proof.
  snapply Build_IsSurjInj.
  - apply isesssurj_iff_sigma; exact _.
  - intros [a1 b1] [a2 b2] [p f]; cbn in *.
    destruct p; cbn in *.
    exact (idpath; essinj (F a1) f).
Defined. (* data: an equivalence structure, computed with *)
