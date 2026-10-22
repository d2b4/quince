(** Pullbacks in a wild 1-category. A commuting square with corner [pb]
    gives, for every object [z], a map of 0-groupoids from [hom z pb] to
    the pullback of 0-groupoids of [hom z a -> hom z c <- hom z b]; a
    pullback is a square for which every such map is an equivalence.
    From it come the corecursor, its two beta laws and its eta law, a
    builder, uniqueness up to equivalence, the flipped pullback,
    pullbacks in an induced wild category, pullbacks of types over a
    set, and pullbacks of 0-groupoids.

    Composition is diagrammatic, as in [WildCore]: Coq-HoTT's square
    [f $o pra $== g $o prb] is [cat_comp pra f $== cat_comp prb g] here.

    Re-proved from Coq-HoTT WildCat.Pullbacks ([cat_pb_corec_inv],
    [CatPullback], [cate_pb_corec_inv], [cat_pb_corec],
    [cat_pb_corec_beta_pr1], [cat_pb_corec_beta_pr2],
    [Build_CatPullback], [HasPullbacks], [compare_cat_pb],
    [compose_compare_cat_pb], [catie_compare_cat_pb],
    [flip_cat_pb_corec_inv], [flip_cat_pb], [flip_cat_pb_pr1_pr2],
    [flip_pullback_pr2_pr1], [cat_pb_induced], [haspullbacks_induced],
    [haspullbacks_type], [haspullbacks_0gpd]; the module names no
    author). [cat_pb_eta], maps into a pullback agreeing on both
    projections, is stated on its own here.

    Contents:
    1. Pullbacks
    2. Uniqueness and the flip
    3. Pullbacks in induced wild categories
    4. Pullbacks in Type and in ZeroGpd

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildStrong,
    WildOpposite, WildEquiv, WildEquivGpd, WildUniverse, WildFunctorCat,
    WildZeroGpd, WildZeroGpdLimits, WildYonedaZeroGpd; HoTT Basics,
    Types, Limits.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Limits.Pullback.
From Quince.Categories Require Import Category WildCore WildStrong WildOpposite WildEquiv
  WildEquivGpd WildUniverse WildFunctorCat WildZeroGpd WildZeroGpdLimits
  WildYonedaZeroGpd.

Local Open Scope wild_scope.

(** * 1. Pullbacks *)

Definition cat_pb_corec_inv {A : Type} `{Is1Cat A}
  {a b c : A} (f : hom a c) (g : hom b c)
  (pb : A) (pra : hom pb a) (prb : hom pb b) (glue : cat_comp pra f $== cat_comp prb g)
  (z : A)
  : hom (opyon_0gpd z pb)
      (pullback_0gpd (fmap (opyon_0gpd z) f) (fmap (opyon_0gpd z) g))
  := equiv_pullback_0gpd_corec (fmap (opyon_0gpd z) f) (fmap (opyon_0gpd z) g)
       (fmap (opyon_0gpd z) pra; (fmap (opyon_0gpd z) prb;
         fun h => cat_assoc_opp _ _ _ $@ (h $@L glue) $@ cat_assoc _ _ _)).

(** [Pullback] is the kernel's pullback of types, so this is
    [CatPullback], as in Coq-HoTT. *)
Class CatPullback {A : Type} `{Is1Cat A} {a b c : A} (f : hom a c) (g : hom b c)
  := Build_CatPullback' {
    cat_pb : A;
    cat_pb_pr1 : hom cat_pb a;
    cat_pb_pr2 : hom cat_pb b;
    cat_pb_glue : cat_comp cat_pb_pr1 f $== cat_comp cat_pb_pr2 g;
    cat_isequiv_cat_pullback_corec_inv
      : forall z : A, CatIsEquiv (cat_pb_corec_inv f g cat_pb cat_pb_pr1 cat_pb_pr2
                                   cat_pb_glue z) }.
Existing Instance cat_isequiv_cat_pullback_corec_inv.

Arguments Build_CatPullback' {A _ _ _ _ _ a b c} f g cat_pb cat_pb_pr1 cat_pb_pr2
  cat_pb_glue _.
Arguments cat_pb {A _ _ _ _ _ a b c} f g {_}.
Arguments cat_pb_pr1 {A _ _ _ _ _ a b c f g _}.
Arguments cat_pb_pr2 {A _ _ _ _ _ a b c f g _}.
Arguments cat_pb_glue {A _ _ _ _ _ a b c f g _}.

Section Corec.

  Context {A : Type} `{Is1Cat A} {a b c : A} (f : hom a c) (g : hom b c)
    `{pb : !CatPullback f g}.

  Definition cate_pb_corec_inv (z : A)
    : opyon_0gpd z (cat_pb f g)
        $<~> pullback_0gpd (fmap (opyon_0gpd z) f) (fmap (opyon_0gpd z) g)
    := Build_CatEquiv _.

  Definition cat_pb_corec {z : A} (h : hom z a) (k : hom z b)
    (p : cat_comp h f $== cat_comp k g)
    : hom z (cat_pb f g)
    := cate_fun (cate_pb_corec_inv z)^-1$ (h; (k; p)).

  Definition cat_pb_corec_beta_pr1 {z : A} (h : hom z a) (k : hom z b)
    (p : cat_comp h f $== cat_comp k g)
    : cat_comp (cat_pb_corec h k p) cat_pb_pr1 $== h
    := fst (cate_isretr (cate_pb_corec_inv z) (h; (k; p))).

  Definition cat_pb_corec_beta_pr2 {z : A} (h : hom z a) (k : hom z b)
    (p : cat_comp h f $== cat_comp k g)
    : cat_comp (cat_pb_corec h k p) cat_pb_pr2 $== k
    := snd (cate_isretr (cate_pb_corec_inv z) (h; (k; p))).

  Definition cat_pb_eta {z : A} (j k : hom z (cat_pb f g))
    (p1 : cat_comp j cat_pb_pr1 $== cat_comp k cat_pb_pr1)
    (p2 : cat_comp j cat_pb_pr2 $== cat_comp k cat_pb_pr2)
    : j $== k
    := isinj_equiv_0gpd (cate_pb_corec_inv z) (x := j) (y := k) (p1, p2).

End Corec.

(** A pullback from a corecursor with its beta laws and the uniqueness
    of maps agreeing on both projections. *)
Definition Build_CatPullback {A : Type} `{Is1Cat A} {a b c : A}
  (f : hom a c) (g : hom b c)
  (cat_pb : A) (cat_pb_pr1 : hom cat_pb a) (cat_pb_pr2 : hom cat_pb b)
  (cat_pb_glue : cat_comp cat_pb_pr1 f $== cat_comp cat_pb_pr2 g)
  (cat_pb_corec : forall z : A,
    pullback_0gpd (fmap (opyon_0gpd z) f) (fmap (opyon_0gpd z) g) -> hom z cat_pb)
  (cat_pb_beta_pr1 : forall z khp, cat_comp (cat_pb_corec z khp) cat_pb_pr1 $== khp.1)
  (cat_pb_beta_pr2 : forall z khp, cat_comp (cat_pb_corec z khp) cat_pb_pr2 $== khp.2.1)
  (cat_pb_eta : forall z (j k : hom z cat_pb),
    cat_comp j cat_pb_pr1 $== cat_comp k cat_pb_pr1 ->
    cat_comp j cat_pb_pr2 $== cat_comp k cat_pb_pr2 -> j $== k)
  : CatPullback f g.
Proof.
  snapply (Build_CatPullback' f g cat_pb cat_pb_pr1 cat_pb_pr2 cat_pb_glue).
  intro z.
  napply isequiv_0gpd_issurjinj.
  snapply Build_IsSurjInj.
  - intro khp.
    exact (cat_pb_corec z khp; (cat_pb_beta_pr1 z khp, cat_pb_beta_pr2 z khp)).
  - intros j k p.
    exact (cat_pb_eta z j k (fst p) (snd p)).
Defined. (* data: a pullback, computed with *)

Class HasPullbacks (A : Type) `{Is1Cat A}
  := has_pullbacks : forall {a b c : A} (f : hom a c) (g : hom b c), CatPullback f g.
Existing Instance has_pullbacks.

(** * 2. Uniqueness and the flip *)

Definition compare_cat_pb {A : Type} `{Is1Cat A} {a b c : A} {f : hom a c} {g : hom b c}
  (pb1 pb2 : CatPullback f g)
  : hom (@cat_pb A _ _ _ _ _ a b c f g pb1) (@cat_pb A _ _ _ _ _ a b c f g pb2)
  := cat_pb_corec f g (pb := pb2) (@cat_pb_pr1 A _ _ _ _ _ a b c f g pb1) (@cat_pb_pr2 A _ _ _ _ _ a b c f g pb1)
       (@cat_pb_glue A _ _ _ _ _ a b c f g pb1).

Definition compose_compare_cat_pb {A : Type} `{Is1Cat A} {a b c : A}
  {f : hom a c} {g : hom b c} (pb1 pb2 : CatPullback f g)
  : cat_comp (compare_cat_pb pb2 pb1) (compare_cat_pb pb1 pb2) $== cat_id _.
Proof.
  snapply (cat_pb_eta f g (pb := pb2)).
  - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_pb_corec_beta_pr1 f g _ _ _) $@ _).
    exact (cat_pb_corec_beta_pr1 f g _ _ _ $@ (cat_idl _)^$).
  - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_pb_corec_beta_pr2 f g _ _ _) $@ _).
    exact (cat_pb_corec_beta_pr2 f g _ _ _ $@ (cat_idl _)^$).
Defined. (* data: a 2-cell, computed with *)

Definition catie_compare_cat_pb {A : Type} `{HasEquivs A} {a b c : A}
  (f : hom a c) (g : hom b c) (pb1 pb2 : CatPullback f g)
  : CatIsEquiv (compare_cat_pb pb1 pb2)
  := catie_adjointify _ (compare_cat_pb pb2 pb1) (compose_compare_cat_pb pb1 pb2)
       (compose_compare_cat_pb pb2 pb1).

Definition flip_cat_pb_corec_inv {A : Type} `{Is1Cat A} {a b c : A}
  (f : hom a c) (g : hom b c)
  (pb : A) (pra : hom pb a) (prb : hom pb b) (glue : cat_comp pra f $== cat_comp prb g)
  (z : A)
  : cat_comp (cat_pb_corec_inv f g pb pra prb glue z) (cate_fun (cate_flip_pullback_0gpd _ _))
    $== cat_pb_corec_inv g f pb prb pra glue^$ z
  := fun h => (cat_id _, cat_id _).

Definition flip_cat_pb {A : Type} `{Is1Cat A} {a b c : A} (f : hom a c) (g : hom b c)
  (pb : CatPullback f g)
  : CatPullback g f
  := Build_CatPullback' g f (cat_pb f g) cat_pb_pr2 cat_pb_pr1 cat_pb_glue^$
       (fun z => catie_homotopic _ (flip_cat_pb_corec_inv f g _ _ _ _ z)).

Definition flip_cat_pb_pr1_pr2 {A : Type} `{Is1Cat A} {a b c : A}
  (f : hom a c) (g : hom b c) (pb : CatPullback f g)
  : @cat_pb_pr1 A _ _ _ _ _ b a c g f (flip_cat_pb f g pb) $== @cat_pb_pr2 A _ _ _ _ _ a b c f g pb
  := cat_id _.

Definition flip_pullback_pr2_pr1 {A : Type} `{Is1Cat A} {a b c : A}
  (f : hom a c) (g : hom b c) (pb : CatPullback f g)
  : @cat_pb_pr2 A _ _ _ _ _ b a c g f (flip_cat_pb f g pb) $== @cat_pb_pr1 A _ _ _ _ _ a b c f g pb
  := cat_id _.

(** * 3. Pullbacks in induced wild categories *)

(** If [A]'s structure is induced from [B]'s along [F], the pullback in
    [B] of [F f] and [F g] exists and its corner is [F q], then [q] is a
    pullback in [A]. *)
Definition cat_pb_induced {A B : Type} `{Is1Cat B} (F : A -> B)
  {a b c : A} (f : hom (F a) (F c)) (g : hom (F b) (F c))
  {p : CatPullback f g} (q : A) (h : F q = cat_pb f g)
  : @CatPullback A (hom_induced F) (is2graph_induced F) (catid_induced F)
      (catcomp_induced F) (is1cat_induced F) a b c f g.
Proof.
  destruct p as [pb pr1 pr2 glue iseq].
  cbn in h; destruct h.
  exact (@Build_CatPullback' A (hom_induced F) (is2graph_induced F) (catid_induced F)
           (catcomp_induced F) (is1cat_induced F) a b c f g q pr1 pr2 glue (iseq o F)).
Defined. (* data: a pullback, computed with *)

Definition haspullbacks_induced {A B : Type} `{HasPullbacks B} (F : A -> B)
  (K : forall (a b c : A) (f : hom (F a) (F c)) (g : hom (F b) (F c)),
    {q : A & F q = cat_pb f g})
  : @HasPullbacks A (hom_induced F) (is2graph_induced F) (catid_induced F)
      (catcomp_induced F) (is1cat_induced F)
  := fun a b c f g => cat_pb_induced F f g (K a b c f g).1 (K a b c f g).2.

(** * 4. Pullbacks in Type and in ZeroGpd *)

(** The pullback of types is a 1-categorical pullback when the corner
    is a set, so that its 2-cells, homotopies, need no coherence. *)
Global Instance haspullbacks_type {A B C : Type} `{IsHSet C}
  (f : hom (A := Type) A C) (g : hom (A := Type) B C)
  : CatPullback f g.
Proof.
  snapply (Build_CatPullback f g (Pullback f g) pullback_pr1 pullback_pr2).
  - exact (pullback_commsq f g).
  - intros Z khp; exact (pullback_corec_uncurried f g khp).
  - intros Z khp z; reflexivity.
  - intros Z khp z; reflexivity.
  - intros Z j k p1 p2.
    snapply (pullback_homotopic j k p1 p2).
    intro z; apply path_ishprop.
Defined. (* data: pullbacks of types, computed with *)

Example cat_pb_pr1_type {A B C : Type} `{IsHSet C} (f : A -> C) (g : B -> C)
  (x : Pullback f g)
  : @cat_pb_pr1 Type _ _ _ _ _ A B C f g (haspullbacks_type f g) x = x.1
  := idpath.

Global Instance haspullbacks_0gpd : HasPullbacks ZeroGpd.
Proof.
  intros G H K f g.
  snapply (Build_CatPullback f g (pullback_0gpd f g) (pullback_0gpd_pr1 f g)
             (pullback_0gpd_pr2 f g) (pullback_0gpd_glue f g)).
  - intros Z khp; exact (equiv_pullback_0gpd_corec f g khp).
  - intros Z khp z; exact (cat_id _).
  - intros Z khp z; exact (cat_id _).
  - exact (fun Z => pullback_0gpd_homotopic f g).
Defined. (* data: pullbacks of 0-groupoids, computed with *)
