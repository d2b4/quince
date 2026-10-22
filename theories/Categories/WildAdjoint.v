(** Adjunctions of wild categories. An adjunction between 0-functors
    [F : C -> D] and [G : D -> C] of wild 1-categories is a family of
    equivalences of types [hom (F x) y <~> hom x (G y)], natural in
    [x] and in [y] as transformations between representable functors
    into types; it is the hom-set form, not the unit-counit form of
    section 7's [Adjunction], since the wild form is the one that
    arises. With morphism extensionality and 1-functors, the
    equivalences form natural equivalences in each variable and in both
    together, and they give the unit [x -> G (F x)], the counit
    [F (G y) -> y], natural, with the triangle identities up to 2-cells.
    An adjunction can also be built from a natural equivalence in one
    variable and naturality in the other.

    Composition is diagrammatic: a natural transformation's square,
    and the composite of transformations, are read left to right.

    Re-proved from Coq-HoTT WildCat.Adjoint ([Adjunction],
    [fun01_profunctor], [natequiv_adjunction_l],
    [natequiv_adjunction_r], [natequiv_adjunction], [adjunction_counit],
    [adjunction_unit], [triangle_helper1], [triangle_helper2],
    [adjunction_triangle1], [adjunction_triangle2],
    [Build_Adjunction_natequiv_nat_left],
    [Build_Adjunction_natequiv_nat_right]; the module names no author).
    [Adjunction] is [WildAdjunction], beside section 7's; Coq-HoTT's
    [adjunction_counit], the transformation [idmap $=> G o F], is
    [wild_adjunction_unit] here, and its [adjunction_unit] is
    [wild_adjunction_counit]. Adjunctions from a unit and counit, and
    their composites and invariance, are in [WildAdjointBuild].

    Contents:
    1. Adjunctions
    2. Natural equivalences of hom-types
    3. The unit, the counit and the triangle identities
    4. Adjunctions from natural equivalences

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildStrong,
    WildOpposite, WildProd, WildEquiv, WildEquivInstances, WildUniverse,
    WildNatTrans, WildNatEquiv, WildFunctorCat, WildYoneda; HoTT Basics,
    Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildStrong WildOpposite WildProd
  WildEquiv WildEquivInstances WildUniverse WildNatTrans WildNatEquiv WildFunctorCat
  WildYoneda.

Local Open Scope wild_scope.

(** * 1. Adjunctions *)

(** [yon y o F], with the functor instance through the opposites. *)
Definition is0functor_yon_compose {C D : Type} `{Hom C} `{Hom D} `{!CatComp D}
  (F : C -> D) `{!Is0Functor F} (y : D)
  : Is0Functor (A := wild_op C) (yon y o F)
  := @is0functor_compose (wild_op C) (wild_op D) Type _ _ _ F (is0functor_op F) (yon y) _.

Record WildAdjunction {C D : Type} (F : C -> D) (G : D -> C)
  `{Is1Cat C} `{Is1Cat D} `{!Is0Functor F, !Is0Functor G} := {
  equiv_adjunction : forall (x : C) (y : D), hom (F x) y <~> hom x (G y) ;
  is1natural_equiv_adjunction_l : forall y : D,
    Is1Natural (A := wild_op C) (yon y o F) (Is0Functor0 := is0functor_yon_compose F y)
      (yon (G y)) (fun x => equiv_fun (equiv_adjunction x y)) ;
  is1natural_equiv_adjunction_r : forall x : C,
    Is1Natural (opyon (F x)) (opyon x o G) (fun y => equiv_fun (equiv_adjunction x y)) }.

Arguments equiv_adjunction {C D F G _ _ _ _ _ _ _ _ _ _ _ _} _ x y.
Arguments is1natural_equiv_adjunction_l {C D F G _ _ _ _ _ _ _ _ _ _ _ _} _ y.
Arguments is1natural_equiv_adjunction_r {C D F G _ _ _ _ _ _ _ _ _ _ _ _} _ x.

(** A pair of 0-functors acting on the opposite in the first place. *)
Definition fun01_profunctor {A B C D : Type} `{Hom A} `{Hom B} `{Hom C} `{Hom D}
  (F : A -> B) (G : C -> D) `{!Is0Functor F, !Is0Functor G}
  : Fun01 (wild_op A * C) (wild_op B * D)
  := @Build_Fun01 _ _ _ _ (functor_prod F G)
       (@is0functor_prod_functor (wild_op A) (wild_op B) C D _ _ _ _ F G (is0functor_op F) _).

Example fun01_profunctor_apply {A B C D : Type} `{Hom A} `{Hom B} `{Hom C} `{Hom D}
  (F : A -> B) (G : C -> D) `{!Is0Functor F, !Is0Functor G} (a : A) (c : C)
  : fun01_profunctor F G (a, c) = (F a, G c)
  := idpath.

(** * 2. Natural equivalences of hom-types *)

Section AdjunctionData.

  Context {C D : Type} {F : C -> D} {G : D -> C} `{Is1Cat C} `{Is1Cat D}
    `{!HasMorExt C, !HasMorExt D}
    `{!Is0Functor F, !Is0Functor G, !Is1Functor F, !Is1Functor G}
    (adj : WildAdjunction F G).

  Definition natequiv_adjunction_l (y : D)
    : @NatEquiv (wild_op C) Type _ _ _ _ _ _ hasequivs_type (yon y o F) (yon (G y))
        (is0functor_yon_compose F y) (is0functor_yon (G y)).
  Proof.
    snapply Build_NatEquiv.
    - exact (fun x => equiv_adjunction adj x y).
    - exact (is1natural_equiv_adjunction_l adj y).
  Defined. (* data: a natural equivalence, computed with *)

  Definition natequiv_adjunction_r (x : C)
    : @NatEquiv D Type _ _ _ _ _ _ hasequivs_type (opyon (F x)) (opyon x o G) _ _.
  Proof.
    snapply Build_NatEquiv.
    - exact (equiv_adjunction adj x).
    - exact (is1natural_equiv_adjunction_r adj x).
  Defined. (* data: a natural equivalence, computed with *)

  (** Natural in both variables at once. *)
  Definition natequiv_adjunction
    : @NatEquiv (wild_op C * D) Type _ _ _ _ _ _ hasequivs_type
        (fun01_compose (fun01_profunctor F idmap) fun01_hom)
        (fun01_compose (fun01_profunctor idmap G) fun01_hom) _ _.
  Proof.
    snapply Build_NatEquiv.
    - intros [x y]; exact (equiv_adjunction adj x y).
    - snapply Build_Is1Natural.
      intros [a b] [a' b'] [f g] K; cbn in *; unfold wild_op in *.
      change (hom a' a) in f.
      change (equiv_adjunction adj a' b' (cat_comp (fmap F f) (cat_comp K g))
        = cat_comp f (cat_comp (equiv_adjunction adj a b K) (fmap G g))).
      exact (@isnat _ _ _ _ _ _ _ _ _ _ _ _ _ (is1natural_equiv_adjunction_l adj b')
               a a' f (cat_comp K g)
             @ ap (cat_comp f) (@isnat _ _ _ _ _ _ _ _ _ _ _ _ _
                 (is1natural_equiv_adjunction_r adj a) b b' g K)).
  Defined. (* data: a natural equivalence, computed with *)

  (** * 3. The unit, the counit and the triangle identities *)

  Definition wild_adjunction_unit : WildNatTrans (fun x : C => x) (G o F).
  Proof.
    snapply Build_WildNatTrans.
    - intro x; exact (equiv_adjunction adj x (F x) (cat_id (F x))).
    - snapply Build_Is1Natural.
      intros x x' f; cbn.
      refine (@Hom_path (hom x (G (F x'))) _ (is1cat_hom_id _ _) _ _ _).
      refine ((@isnat _ _ _ _ _ _ _ _ _ _ _ _ _ (is1natural_equiv_adjunction_l adj (F x'))
                 x' x f (cat_id (F x')))^ @ _).
      refine (ap (equiv_adjunction adj x (F x')) (path_mor (cat_idr _ $@ (cat_idl _)^$)) @ _).
      exact (@isnat _ _ _ _ _ _ _ _ _ _ _ _ _ (is1natural_equiv_adjunction_r adj x)
               (F x) (F x') (fmap F f) (cat_id (F x))).
  Defined. (* data: a natural transformation, computed with *)

  Definition wild_adjunction_counit : WildNatTrans (F o G) (fun y : D => y).
  Proof.
    snapply Build_WildNatTrans.
    - intro y; exact ((equiv_adjunction adj (G y) y)^-1 (cat_id (G y))).
    - snapply Build_Is1Natural.
      intros y y' f; cbn.
      refine (@Hom_path (hom (F (G y)) y') _ (is1cat_hom_id _ _) _ _ _).
      refine ((isnat_natequiv (natequiv_inverse (natequiv_adjunction_l y'))
                 (a := G y') (a' := G y) (fmap G f) (cat_id (G y')))^ @ _).
      refine (ap (equiv_adjunction adj (G y) y')^-1 (path_mor (cat_idr _ $@ (cat_idl _)^$)) @ _).
      exact (isnat_natequiv (natequiv_inverse (natequiv_adjunction_r (G y))) f (cat_id (G y))).
  Defined. (* data: a natural transformation, computed with *)

  (** The equivalence is postcomposition with [G] after the unit, and
      its inverse precomposition with [F] before the counit. *)
  Lemma triangle_helper1 (x : C) (y : D) (f : hom (F x) y)
    : equiv_adjunction adj x y f = cat_comp (wild_adjunction_unit x) (fmap G f).
  Proof.
    refine (ap (equiv_adjunction adj x y) (path_mor (cat_idl f))^ @ _).
    exact (@isnat _ _ _ _ _ _ _ _ _ _ _ _ _ (is1natural_equiv_adjunction_r adj x)
             (F x) y f (cat_id (F x))).
  Qed.

  Lemma triangle_helper2 (x : C) (y : D) (g : hom x (G y))
    : (equiv_adjunction adj x y)^-1 g = cat_comp (fmap F g) (wild_adjunction_counit y).
  Proof.
    refine (ap (equiv_adjunction adj x y)^-1 (path_mor (cat_idr g))^ @ _).
    exact (isnat_natequiv (natequiv_inverse (natequiv_adjunction_l y))
             (a := G y) (a' := x) g (cat_id (G y))).
  Qed.

  (** [F] applied to the unit, then the counit at [F], is the identity
      of [F]; the unit at [G], then [G] applied to the counit, is the
      identity of [G]. *)
  Definition wild_adjunction_triangle1
    : wild_nattrans_comp (wild_nattrans_postwhisker F wild_adjunction_unit)
        (wild_nattrans_prewhisker wild_adjunction_counit F)
      $=> wild_nattrans_id F.
  Proof.
    intro c.
    refine (@Hom_path (hom (F c) (F c)) _ (is1cat_hom_id _ _) _ _ _).
    exact ((triangle_helper2 c (F c) (wild_adjunction_unit c))^
           @ eissect (equiv_adjunction adj c (F c)) (cat_id (F c))).
  Defined. (* data: a family of 2-cells, computed with *)

  Definition wild_adjunction_triangle2
    : wild_nattrans_comp (wild_nattrans_prewhisker wild_adjunction_unit G)
        (wild_nattrans_postwhisker G wild_adjunction_counit)
      $=> wild_nattrans_id G.
  Proof.
    intro d.
    refine (@Hom_path (hom (G d) (G d)) _ (is1cat_hom_id _ _) _ _ _).
    exact ((triangle_helper1 (G d) d (wild_adjunction_counit d))^
           @ eisretr (equiv_adjunction adj (G d) d) (cat_id (G d))).
  Defined. (* data: a family of 2-cells, computed with *)

  Example wild_adjunction_unit_apply (x : C)
    : wild_adjunction_unit x = equiv_adjunction adj x (F x) (cat_id (F x))
    := idpath.

  Example wild_adjunction_counit_apply (y : D)
    : wild_adjunction_counit y = (equiv_adjunction adj (G y) y)^-1 (cat_id (G y))
    := idpath.

End AdjunctionData.

(** * 4. Adjunctions from natural equivalences *)

(** A natural equivalence in the second variable, natural in the first. *)
Definition Build_WildAdjunction_natequiv_nat_left {C D : Type} (F : C -> D) (G : D -> C)
  `{Is1Cat C} `{Is1Cat D} `{!Is0Functor F, !Is0Functor G}
  (e : forall x : C, @NatEquiv D Type _ _ _ _ _ _ hasequivs_type
         (opyon (F x)) (opyon x o G) _ _)
  (is1nat_e : forall y : D,
     Is1Natural (A := wild_op C) (yon y o F) (Is0Functor0 := is0functor_yon_compose F y)
       (yon (G y)) (fun x => cate_fun (e x y)))
  : WildAdjunction F G
  := Build_WildAdjunction C D F G _ _ _ _ _ _ _ _ _ _ _ _
       (fun x y => e x y) is1nat_e (fun x => is1natural_natequiv (e x)).

(** A natural equivalence in the first variable, natural in the second. *)
Definition Build_WildAdjunction_natequiv_nat_right {C D : Type} (F : C -> D) (G : D -> C)
  `{Is1Cat C} `{Is1Cat D} `{!Is0Functor F, !Is0Functor G}
  (e : forall y : D, @NatEquiv (wild_op C) Type _ _ _ _ _ _ hasequivs_type
         (yon y o F) (yon (G y)) (is0functor_yon_compose F y) (is0functor_yon (G y)))
  (is1nat_e : forall x : C,
     Is1Natural (opyon (F x)) (opyon x o G) (fun y => cate_fun (e y x)))
  : WildAdjunction F G
  := Build_WildAdjunction C D F G _ _ _ _ _ _ _ _ _ _ _ _
       (fun x y => e y x) (fun y => is1natural_natequiv (e y)) is1nat_e.
