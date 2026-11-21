(** Monoidal and symmetric monoidal wild 1-categories. The diagrams a
    tensor can carry, each as a class: an associator and left and right
    unitors, natural equivalences; the triangle and pentagon
    identities; a braiding, a natural transformation from the tensor to
    its flip, symmetric when it is its own inverse; and the two hexagon
    identities. A monoidal wild category is a 1-bifunctor with a unit,
    an associator, unitors, a triangle and a pentagon; a symmetric one
    adds a symmetric braiding and a hexagon. Then the associator's
    naturality in all three variables and in each, and the associator,
    unitors and braiding of the opposite category.

    Composition is diagrammatic, as in [WildCore]: Coq-HoTT's
    [g $o f] is [cat_comp f g] here, bracket for bracket, so the
    pentagon's [(h $o g) $o f] is [cat_comp f (cat_comp g h)]. A
    component of a natural equivalence is applied as a morphism through
    [cate_fun], written out, since the coercion leaves the instances of
    the composite unsolved in a class field.

    Re-proved from Coq-HoTT WildCat.Monoidal ([Associator],
    [Build_Associator], [LeftUnitor], [RightUnitor],
    [TriangleIdentity], [PentagonIdentity], [Braiding], [braid],
    [SymmetricBraiding], [HexagonIdentity],
    [HexagonIdentityInverseAssoc], [IsMonoidal], [IsSymmetricMonoidal],
    [associator_nat], [associator_nat_l], [associator_nat_m],
    [associator_nat_r], [associator_op], [associator_op'],
    [left_unitor_op], [right_unitor_op], [braiding_op], [braiding_op'];
    the module names no author). Coq-HoTT's [associator] is
    [wild_associator] and its naturality lemmas [wild_associator_nat]
    and so on, since [Categories.Monoidal] names the associator of a
    precategory. The associator is natural on [uncurry (uncurry _)]
    rather than on a pattern-matching function, so the functor
    instances are those of [WildBifunctorCompose]. Braidings and
    symmetric monoidal opposites are in [WildBraiding] and
    [WildSymmetricMonoidal], Kelly's coherences and monoidal functors in
    [WildMonoidalCoherence].

    Contents:
    1. Associators and unitors
    2. Triangle, pentagon, braiding and hexagons
    3. Monoidal and symmetric monoidal wild categories
    4. Naturality of the associator
    5. Opposites

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Monoidal (associators, unitors,
    triangle, pentagon, braidings, hexagons, monoidal and symmetric monoidal
    categories, naturality of the associator, opposites); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 692 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildOpposite WildProd
  WildEquiv WildEquivInstances WildBifunctor WildBifunctorCompose WildNatTrans
  WildNatEquiv.

Local Open Scope wild_scope.

(** * 1. Associators and unitors *)

Class Associator {A : Type} `{HasEquivs A}
  (F : A -> A -> A) `{!Is0Bifunctor F, !Is1Bifunctor F}
  := associator_uncurried
    : NatEquiv (uncurry (uncurry (fun a b c => F a (F b c))))
        (uncurry (uncurry (fun a b c => F (F a b) c))).

Definition wild_associator {A : Type} `{HasEquivs A} {F : A -> A -> A}
  `{!Is0Bifunctor F, !Is1Bifunctor F, !Associator F}
  : forall a b c, F a (F b c) $<~> F (F a b) c
  := fun a b c => associator_uncurried (a, b, c).

Definition Build_Associator {A : Type} `{HasEquivs A} (F : A -> A -> A)
  `{!Is0Bifunctor F, !Is1Bifunctor F}
  (associator : forall a b c, F a (F b c) $<~> F (F a b) c)
  (isnat_assoc : Is1Natural
    (uncurry (uncurry (fun a b c => F a (F b c))))
    (uncurry (uncurry (fun a b c => F (F a b) c)))
    (fun abc => cate_fun (associator (fst (fst abc)) (snd (fst abc)) (snd abc))))
  : Associator F
  := Build_NatEquiv _ _ (fun abc => associator (fst (fst abc)) (snd (fst abc)) (snd abc)).

Class LeftUnitor {A : Type} `{HasEquivs A}
  (F : A -> A -> A) `{!Is0Bifunctor F, !Is1Bifunctor F} (unit : A)
  := left_unitor : NatEquiv (F unit) idmap.
Arguments left_unitor {A _ _ _ _ _ _ F _ _ unit _}.

Class RightUnitor {A : Type} `{HasEquivs A}
  (F : A -> A -> A) `{!Is0Bifunctor F, !Is1Bifunctor F} (unit : A)
  := right_unitor : NatEquiv (flip F unit) idmap.
Arguments right_unitor {A _ _ _ _ _ _ F _ _ unit _}.

(** * 2. Triangle, pentagon, braiding and hexagons *)

Class TriangleIdentity {A : Type} `{HasEquivs A}
  (F : A -> A -> A) `{!Is0Bifunctor F, !Is1Bifunctor F, !Associator F}
  (unit : A) `{!LeftUnitor F unit, !RightUnitor F unit}
  := triangle_identity (a b : A)
    : fmap01 F a (cate_fun (left_unitor b))
      $== cat_comp (cate_fun (wild_associator a unit b))
            (fmap10 F (cate_fun (right_unitor a)) b).
Arguments triangle_identity {A _ _ _ _ _ _} F {_ _ _} unit {_ _ _}.

Class PentagonIdentity {A : Type} `{HasEquivs A}
  (F : A -> A -> A) `{!Is0Bifunctor F, !Is1Bifunctor F, !Associator F}
  := pentagon_identity (a b c d : A)
    : cat_comp (cate_fun (wild_associator a b (F c d)))
        (cate_fun (wild_associator (F a b) c d))
      $== cat_comp (fmap01 F a (cate_fun (wild_associator b c d)))
            (cat_comp (cate_fun (wild_associator a (F b c) d))
               (fmap10 F (cate_fun (wild_associator a b c)) d)).
Arguments pentagon_identity {A _ _ _ _ _ _} F {_ _ _ _}.

Class Braiding {A : Type} `{Is1Cat A}
  (F : A -> A -> A) `{!Is0Bifunctor F, !Is1Bifunctor F}
  := braid_uncurried : WildNatTrans (uncurry F) (uncurry (flip F)).

Definition braid {A : Type} `{Is1Cat A} {F : A -> A -> A}
  `{!Is0Bifunctor F, !Is1Bifunctor F, !Braiding F}
  : forall a b, hom (F a b) (F b a)
  := fun a b => braid_uncurried (a, b).

Class SymmetricBraiding {A : Type} `{Is1Cat A}
  (F : A -> A -> A) `{!Is0Bifunctor F, !Is1Bifunctor F} := {
  braiding_symmetricbraiding :: Braiding F ;
  braid_braid : forall a b : A, cat_comp (braid b a) (braid a b) $== cat_id (F b a) }.
Arguments braid_braid {A _ _ _ _ _ F _ _ _} a b.

Class HexagonIdentity {A : Type} `{HasEquivs A}
  (F : A -> A -> A)
  `{!Is0Bifunctor F, !Is1Bifunctor F, !Associator F, !Braiding F}
  := hexagon_identity (a b c : A)
    : cat_comp (fmap01 F b (braid c a))
        (cat_comp (cate_fun (wild_associator b a c)) (fmap10 F (braid b a) c))
      $== cat_comp (cate_fun (wild_associator b c a))
            (cat_comp (braid (F b c) a) (cate_fun (wild_associator a b c))).
Arguments hexagon_identity {A _ _ _ _ _ _} F {_ _ _ _ _}.

Class HexagonIdentityInverseAssoc {A : Type} `{HasEquivs A}
  (F : A -> A -> A)
  `{!Is0Bifunctor F, !Is1Bifunctor F, !Associator F, !Braiding F}
  := hexagon_identity_inv_assoc (a b c : A)
    : cat_comp (fmap10 F (braid a b) c)
        (cat_comp (cate_fun (wild_associator b a c)^-1$) (fmap01 F b (braid a c)))
      $== cat_comp (cate_fun (wild_associator a b c)^-1$)
            (cat_comp (braid a (F b c)) (cate_fun (wild_associator b c a)^-1$)).
Arguments hexagon_identity_inv_assoc {A _ _ _ _ _ _} F {_ _ _ _ _}.

(** * 3. Monoidal and symmetric monoidal wild categories *)

(** A tensor [cat_tensor], a 1-bifunctor, with a unit
    [cat_tensor_unit], an associator and unitors satisfying the
    triangle and pentagon identities. *)
Class IsMonoidal (A : Type) `{HasEquivs A}
  (cat_tensor : A -> A -> A) (cat_tensor_unit : A) := {
  is0bifunctor_cat_tensor :: Is0Bifunctor cat_tensor | 10 ;
  is1bifunctor_cat_tensor :: Is1Bifunctor cat_tensor | 10 ;
  cat_tensor_associator :: Associator cat_tensor ;
  cat_tensor_left_unitor :: LeftUnitor cat_tensor cat_tensor_unit ;
  cat_tensor_right_unitor :: RightUnitor cat_tensor cat_tensor_unit ;
  cat_tensor_triangle_identity :: TriangleIdentity cat_tensor cat_tensor_unit ;
  cat_tensor_pentagon_identity :: PentagonIdentity cat_tensor }.

(** A monoidal structure with a braiding that is its own inverse and
    satisfies the hexagon identity. *)
Class IsSymmetricMonoidal (A : Type) `{HasEquivs A}
  (cat_tensor : A -> A -> A) (cat_tensor_unit : A) := {
  issymmetricmonoidal_ismonoidal :: IsMonoidal A cat_tensor cat_tensor_unit ;
  cat_symm_tensor_braiding :: SymmetricBraiding cat_tensor ;
  cat_symm_tensor_hexagon :: HexagonIdentity cat_tensor }.

(** * 4. Naturality of the associator *)

Section Associator.

  Context {A : Type} `{HasEquivs A} {F : A -> A -> A}
    `{!Is0Bifunctor F, !Is1Bifunctor F, assoc : !Associator F}.

  Definition wild_associator_nat {x x' y y' z z' : A}
    (f : x $-> x') (g : y $-> y') (h : z $-> z')
    : cat_comp (fmap11 F f (fmap11 F g h)) (cate_fun (wild_associator x' y' z'))
      $== cat_comp (cate_fun (wild_associator x y z)) (fmap11 F (fmap11 F f g) h)
    := isnat assoc (a := (x, y, z)) (a' := (x', y', z')) (f, g, h).

  Definition wild_associator_nat_l {x x' : A} (f : x $-> x') (y z : A)
    : cat_comp (fmap10 F f (F y z)) (cate_fun (wild_associator x' y z))
      $== cat_comp (cate_fun (wild_associator x y z)) (fmap10 F (fmap10 F f y) z).
  Proof.
    refine ((_^$ $@R _) $@ wild_associator_nat f (cat_id _) (cat_id _) $@ (_ $@L _)).
    - exact (fmap12 _ _ (fmap11_id _ _ _) $@ fmap10_is_fmap11 _ _ _).
    - exact (fmap21 _ (fmap10_is_fmap11 _ _ _) _ $@ fmap10_is_fmap11 _ _ _).
  Defined. (* data: a 2-cell, computed with *)

  Definition wild_associator_nat_m (x : A) {y y' : A} (g : y $-> y') (z : A)
    : cat_comp (fmap01 F x (fmap10 F g z)) (cate_fun (wild_associator x y' z))
      $== cat_comp (cate_fun (wild_associator x y z)) (fmap10 F (fmap01 F x g) z).
  Proof.
    refine ((_^$ $@R _) $@ wild_associator_nat (cat_id _) g (cat_id _) $@ (_ $@L _)).
    - exact (fmap12 _ _ (fmap10_is_fmap11 _ _ _) $@ fmap01_is_fmap11 _ _ _).
    - exact (fmap21 _ (fmap01_is_fmap11 _ _ _) _ $@ fmap10_is_fmap11 _ _ _).
  Defined. (* data: a 2-cell, computed with *)

  Definition wild_associator_nat_r (x y : A) {z z' : A} (h : z $-> z')
    : cat_comp (fmap01 F x (fmap01 F y h)) (cate_fun (wild_associator x y z'))
      $== cat_comp (cate_fun (wild_associator x y z)) (fmap01 F (F x y) h).
  Proof.
    refine ((_^$ $@R _) $@ wild_associator_nat (cat_id _) (cat_id _) h $@ (_ $@L _)).
    - exact (fmap12 _ _ (fmap01_is_fmap11 _ _ _) $@ fmap01_is_fmap11 _ _ _).
    - exact (fmap21 _ (fmap11_id _ _ _) _ $@ fmap01_is_fmap11 _ _ _).
  Defined. (* data: a 2-cell, computed with *)

End Associator.

(** * 5. Opposites *)

Global Instance associator_op {A : Type} `{HasEquivs A} {F : A -> A -> A}
  `{!Is0Bifunctor F, !Is1Bifunctor F, assoc : !Associator F}
  : Associator (A := wild_op A) F
  := natequiv_inverse (natequiv_op assoc).

Definition associator_op' {A : Type} `{HasEquivs A} {F : A -> A -> A}
  `{!Is0Bifunctor F, !Is1Bifunctor F, assoc : !Associator (A := wild_op A) F}
  : Associator F.
Proof.
  pose (alpha := associator_op (A := wild_op A) (assoc := assoc)).
  unfold Associator.
  snapply Build_NatEquiv'.
  - exact (wild_nattrans_natequiv alpha).
  - exact (fun abc => cate_isequiv (alpha abc)).
Defined. (* data: a natural equivalence, computed with *)

Global Instance left_unitor_op {A : Type} `{HasEquivs A} {F : A -> A -> A} (unit : A)
  `{!Is0Bifunctor F, !Is1Bifunctor F, !LeftUnitor F unit}
  : LeftUnitor (A := wild_op A) F unit
  := natequiv_inverse (natequiv_op left_unitor).

Global Instance right_unitor_op {A : Type} `{HasEquivs A} {F : A -> A -> A} (unit : A)
  `{!Is0Bifunctor F, !Is1Bifunctor F, !RightUnitor F unit}
  : RightUnitor (A := wild_op A) F unit
  := natequiv_inverse (natequiv_op right_unitor).

Global Instance braiding_op {A : Type} `{HasEquivs A} {F : A -> A -> A}
  `{!Is0Bifunctor F, !Is1Bifunctor F, braid : !Braiding F}
  : Braiding (A := wild_op A) F
  := wild_nattrans_op (wild_nattrans_flip braid).

Definition braiding_op' {A : Type} `{HasEquivs A} {F : A -> A -> A}
  `{!Is0Bifunctor F, !Is1Bifunctor F, braid : !Braiding (A := wild_op A) F}
  : Braiding F
  := braiding_op (A := wild_op A) (braid := braid).

Example wild_associator_component {A : Type} `{HasEquivs A} {F : A -> A -> A}
  `{!Is0Bifunctor F, !Is1Bifunctor F, !Associator F} (a b c : A)
  : wild_associator (F := F) a b c = associator_uncurried (a, b, c)
  := idpath.

Example braid_op_component {A : Type} `{HasEquivs A} {F : A -> A -> A}
  `{!Is0Bifunctor F, !Is1Bifunctor F, !Braiding F} (a b : A)
  : braid (A := wild_op A) (F := F) a b = braid (F := F) b a
  := idpath.
