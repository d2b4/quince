(** Building adjunctions of wild categories. A unit [idmap $=> G o F]
    and a counit [F o G $=> idmap], natural, with the two triangle
    identities up to 2-cells, give an adjunction when the categories
    have morphism extensionality: the hom-equivalence sends [f] to the
    unit then [G f], and its inverse sends [g] to [F g] then the
    counit. Adjunctions compose, and an adjunction transfers along a
    natural equivalence of either adjoint. Postcomposition with an
    adjoint pair of 1-functors is an adjoint pair between functor
    categories.

    Composition is diagrammatic: the triangle identities read
    [fmap F (unit x)] then [counit (F x)], and [unit (G y)] then
    [fmap G (counit y)].

    Re-proved from Coq-HoTT WildCat.Adjoint ([Build_Adjunction_unit_counit]
    with its local [γ], [is1natural_γ_l], [is1natural_γ_r],
    [adjunction_postcomp], [adjunction_compose],
    [adjunction_natequiv_left], [adjunction_natequiv_right]; the module
    names no author). The two naturality conditions of the
    hom-equivalence are proved directly, where Coq-HoTT passes through
    the Yoneda lemma.

    Contents:
    1. Adjunctions from a unit and a counit
    2. Composites and natural equivalences of adjoints

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildStrong,
    WildOpposite, WildProd, WildEquiv, WildEquivInstances, WildUniverse,
    WildNatTrans, WildNatEquiv, WildFunctorCat, WildYoneda, WildAdjoint;
    HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildStrong WildOpposite WildProd
  WildEquiv WildEquivInstances WildUniverse WildNatTrans WildNatEquiv WildFunctorCat
  WildYoneda WildAdjoint.

Local Open Scope wild_scope.

(** * 1. Adjunctions from a unit and a counit *)

Section UnitCounitAdjunction.

  Context {C D : Type} (F : C -> D) (G : D -> C) `{Is1Cat C} `{Is1Cat D}
    `{!Is0Functor F, !Is0Functor G, !Is1Functor F, !Is1Functor G}
    `{!HasMorExt C, !HasMorExt D}
    (eta : WildNatTrans (fun x : C => x) (G o F))
    (eps : WildNatTrans (F o G) (fun y : D => y))
    (t1 : wild_nattrans_comp (wild_nattrans_postwhisker F eta)
            (wild_nattrans_prewhisker eps F) $=> wild_nattrans_id F)
    (t2 : wild_nattrans_comp (wild_nattrans_prewhisker eta G)
            (wild_nattrans_postwhisker G eps) $=> wild_nattrans_id G).

  (** [f] goes to the unit then [G f]; [g] to [F g] then the counit. *)
  Definition equiv_unit_counit (a : C) (b : D) : hom (F a) b <~> hom a (G b).
  Proof.
    refine (equiv_adjointify (fun f => cat_comp (eta a) (fmap G f))
              (fun g => cat_comp (fmap F g) (eps b)) _ _).
    - intro g; apply path_mor; cbn.
      refine ((eta a $@L fmap_comp G (fmap F g) (eps b)) $@ _).
      refine (cat_assoc _ _ _ $@ _).
      refine (((isnat eta g)^$ $@R fmap G (eps b)) $@ _).
      refine (cat_assoc_opp g (eta (G b)) (fmap G (eps b)) $@ _).
      exact ((g $@L t2 b) $@ cat_idr g).
    - intro f; apply path_mor; cbn.
      refine ((fmap_comp F (eta a) (fmap G f) $@R eps b) $@ _).
      refine (cat_assoc_opp _ _ _ $@ _).
      refine ((fmap F (eta a) $@L isnat eps f) $@ _).
      refine (cat_assoc (fmap F (eta a)) (eps (F a)) f $@ _).
      exact ((t1 a $@R f) $@ cat_idl f).
  Defined. (* data: an equivalence of hom-types, computed with *)

  Definition is1natural_equiv_unit_counit_r (x : C)
    : Is1Natural (opyon (F x)) (opyon x o G) (fun y => equiv_fun (equiv_unit_counit x y)).
  Proof.
    snapply Build_Is1Natural.
    intros y y' g h; cbn.
    exact (path_mor ((eta x $@L fmap_comp G h g) $@ cat_assoc _ _ _)).
  Defined. (* data: a naturality witness, computed with *)

  Definition is1natural_equiv_unit_counit_l (y : D)
    : Is1Natural (A := wild_op C) (yon y o F) (Is0Functor0 := is0functor_yon_compose F y)
        (yon (G y)) (fun x => equiv_fun (equiv_unit_counit x y)).
  Proof.
    snapply Build_Is1Natural.
    intros x x' f h; cbn in *; unfold wild_op in *.
    change (hom x' x) in f; change (hom (F x) y) in h.
    apply path_mor.
    refine ((eta x' $@L fmap_comp G (fmap F f) h) $@ _).
    refine (cat_assoc _ _ _ $@ _).
    change (cat_comp (cat_comp (eta x') (fmap G (fmap F f))) (fmap G h)
      $== cat_comp f (cat_comp (eta x) (fmap G h))).
    pose proof (@isnat _ _ _ _ _ _ _ _ _ _ _ _ eta _ x' x f) as n; cbn in n.
    exact ((n^$ $@R fmap G h) $@ cat_assoc_opp f (eta x) (fmap G h)).
  Defined. (* data: a naturality witness, computed with *)

  Definition Build_WildAdjunction_unit_counit : WildAdjunction F G
    := Build_WildAdjunction C D F G _ _ _ _ _ _ _ _ _ _ _ _ equiv_unit_counit
         is1natural_equiv_unit_counit_l is1natural_equiv_unit_counit_r.

  Example equiv_unit_counit_apply (a : C) (b : D) (f : hom (F a) b)
    : equiv_adjunction Build_WildAdjunction_unit_counit a b f = cat_comp (eta a) (fmap G f)
    := idpath.

End UnitCounitAdjunction.

(** * 2. Composites and natural equivalences of adjoints *)

(** [F] then [F'] is left adjoint to [G'] then [G]. *)
Definition wild_adjunction_compose {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : A -> B) (G : B -> A) (F' : B -> C) (G' : C -> B)
  `{!Is0Functor F, !Is0Functor G, !Is0Functor F', !Is0Functor G'}
  (adj1 : WildAdjunction F G) (adj2 : WildAdjunction F' G')
  : WildAdjunction (F' o F) (G o G').
Proof.
  snapply Build_WildAdjunction.
  - intros x z.
    exact (equiv_compose' (equiv_adjunction adj1 x (G' z)) (equiv_adjunction adj2 (F x) z)).
  - intro z; snapply Build_Is1Natural.
    intros x x' f h; cbn in *; unfold wild_op in *.
    change (hom x' x) in f; change (hom (F' (F x)) z) in h.
    refine (ap (equiv_adjunction adj1 x' (G' z))
              (@isnat _ _ _ _ _ _ _ _ _ _ _ _ _ (is1natural_equiv_adjunction_l adj2 z)
                 (F x) (F x') (fmap F f) h) @ _).
    exact (@isnat _ _ _ _ _ _ _ _ _ _ _ _ _ (is1natural_equiv_adjunction_l adj1 (G' z))
             x x' f _).
  - intro x; snapply Build_Is1Natural.
    intros z z' g h; cbn in *.
    refine (ap (equiv_adjunction adj1 x (G' z'))
              (@isnat _ _ _ _ _ _ _ _ _ _ _ _ _ (is1natural_equiv_adjunction_r adj2 (F x))
                 z z' g h) @ _).
    exact (@isnat _ _ _ _ _ _ _ _ _ _ _ _ _ (is1natural_equiv_adjunction_r adj1 x)
             (G' z) (G' z') (fmap G' g) _).
Defined. (* data: an adjunction, computed with *)

(** An adjunction transfers along a natural equivalence of the left
    adjoint, precomposing with its components. *)
Definition wild_adjunction_natequiv_left {C D : Type} (F F' : C -> D) (G : D -> C)
  `{Is1Cat C} `{HasEquivs D} `{!HasMorExt D}
  `{!Is0Functor F, !Is0Functor F', !Is0Functor G}
  (e : NatEquiv F F') (adj : WildAdjunction F G)
  : WildAdjunction F' G.
Proof.
  snapply Build_WildAdjunction.
  - intros x y.
    exact (equiv_compose' (equiv_adjunction adj x y) (equiv_precompose_cat_equiv (e x))).
  - intro y; snapply Build_Is1Natural.
    intros x x' f h; cbn in *; unfold wild_op in *.
    change (hom x' x) in f; change (hom (F' x) y) in h.
    refine (ap (equiv_adjunction adj x' y) _ @ _).
    2: exact (@isnat _ _ _ _ _ _ _ _ _ _ _ _ _ (is1natural_equiv_adjunction_l adj y)
                x x' f (cat_comp (cate_fun (e x)) h)).
    apply path_mor; cbn.
    refine (cat_assoc _ _ _ $@ _).
    refine (((isnat_natequiv e f)^$ $@R h) $@ _).
    exact (cat_assoc_opp _ _ _).
  - intro x; snapply Build_Is1Natural.
    intros y y' g h; cbn in *.
    refine (ap (equiv_adjunction adj x y') (path_mor (cat_assoc _ _ _)) @ _).
    exact (@isnat _ _ _ _ _ _ _ _ _ _ _ _ _ (is1natural_equiv_adjunction_r adj x) y y' g _).
Defined. (* data: an adjunction, computed with *)

(** And along a natural equivalence of the right adjoint,
    postcomposing with its components. *)
Definition wild_adjunction_natequiv_right {C D : Type} (F : C -> D) (G G' : D -> C)
  `{HasEquivs C} `{Is1Cat D} `{!HasMorExt C}
  `{!Is0Functor F, !Is0Functor G, !Is0Functor G'}
  (e : NatEquiv G G') (adj : WildAdjunction F G)
  : WildAdjunction F G'.
Proof.
  snapply Build_WildAdjunction.
  - intros x y.
    exact (equiv_compose' (equiv_postcompose_cat_equiv (e y)) (equiv_adjunction adj x y)).
  - intro y; snapply Build_Is1Natural.
    intros x x' f h; cbn in *; unfold wild_op in *.
    change (hom x' x) in f; change (hom (F x) y) in h.
    refine (ap (fun k => cat_comp k (cate_fun (e y)))
              (@isnat _ _ _ _ _ _ _ _ _ _ _ _ _ (is1natural_equiv_adjunction_l adj y)
                 x x' f h) @ _).
    exact (path_mor (cat_assoc_opp _ _ _)).
  - intro x; snapply Build_Is1Natural.
    intros y y' g h; cbn in *.
    refine (ap (fun k => cat_comp k (cate_fun (e y')))
              (@isnat _ _ _ _ _ _ _ _ _ _ _ _ _ (is1natural_equiv_adjunction_r adj x)
                 y y' g h) @ _).
    apply path_mor.
    refine (cat_assoc_opp _ _ _ $@ _).
    refine ((_ $@L isnat_natequiv e g) $@ _).
    exact (cat_assoc _ _ _).
Defined. (* data: an adjunction, computed with *)

(** Postcomposition with an adjoint pair of 1-functors, between
    categories of 0-functors out of [J]; the unit and counit are those
    of the pair, whiskered. *)
Definition wild_adjunction_postcomp {C D : Type} (J : Type) `{Is1Cat C} `{Is1Cat D} `{Hom J}
  (F : Fun11 C D) (G : Fun11 D C)
  `{!HasMorExt C, !HasMorExt D, !HasMorExt (Fun01 J C), !HasMorExt (Fun01 J D)}
  (adj : WildAdjunction F G)
  : WildAdjunction (fun11_fun01_postcomp (A := J) F) (fun11_fun01_postcomp (A := J) G).
Proof.
  srapply Build_WildAdjunction_unit_counit; try exact _.
  - snapply Build_WildNatTrans.
    + intro K; exact (wild_nattrans_prewhisker (wild_adjunction_unit adj) K).
    + snapply Build_Is1Natural.
      intros K K' theta j; exact (isnat (wild_adjunction_unit adj) (theta j)).
  - snapply Build_WildNatTrans.
    + intro K; exact (wild_nattrans_prewhisker (wild_adjunction_counit adj) K).
    + snapply Build_Is1Natural.
      intros K K' theta j; exact (isnat (wild_adjunction_counit adj) (theta j)).
  - intros K j; exact (wild_adjunction_triangle1 adj (K j)).
  - intros K j; exact (wild_adjunction_triangle2 adj (K j)).
Defined. (* data: an adjunction, computed with *)

Example wild_adjunction_compose_apply {A B C : Type} `{Is1Cat A} `{Is1Cat B} `{Is1Cat C}
  (F : A -> B) (G : B -> A) (F' : B -> C) (G' : C -> B)
  `{!Is0Functor F, !Is0Functor G, !Is0Functor F', !Is0Functor G'}
  (adj1 : WildAdjunction F G) (adj2 : WildAdjunction F' G') (x : A) (z : C)
  (h : hom (F' (F x)) z)
  : equiv_adjunction (wild_adjunction_compose F G F' G' adj1 adj2) x z h
    = equiv_adjunction adj1 x (G' z) (equiv_adjunction adj2 (F x) z h)
  := idpath.
