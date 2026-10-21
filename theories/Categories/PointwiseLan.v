(** Pointwise left Kan extensions. For [J : A -> C] and [F : A -> D], a
    pointwise left Kan extension of [F] along [J] gives an object
    [Lan F x] for each [x] of [C] with injections
    [ι g : F a -> Lan F x] for [g : J a -> x], natural in [a]
    ([ι (J h · g) = F h · ι g]), such that every family
    [θ_a : (J a -> x) -> (F a -> d)] natural in the same way (a cocone)
    factors as [ι g · [θ] = θ_a g] through exactly one [[θ]]. Maps out
    of [Lan F x] are then equal when they agree after every injection.
    The extension is a functor [C -> D], sending [f] to
    [[g ↦ ι (g · f)]], and a left Kan extension, with unit [ι 1]. A
    natural [σ : F => F'] induces [Lan σ = [g ↦ σ · ι' g]],
    functorially.

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, section 3.1
    (page 12): the coend form of the left Kan extension, with [ι] and
    [[θ]] and their laws, and the functorial actions of [Lan_J] in both
    arguments. That this gives a left Kan extension is added.

    Contents:
    1. Cocones and pointwise left Kan extensions
    2. The functor and the left Kan extension
    3. The action on natural transformations

    Layer: Categories.
    Dependencies: Category, Functor, NaturalTransformation,
    FunctorCategory, Reflection, KanExtension; Hierarchy Operations,
    Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  Reflection KanExtension.

(** * 1. Cocones and pointwise left Kan extensions *)

Section Pointwise.

  Context {A C D : PreCategory} (J : Functor A C) (F : Functor A D).

  (** A family [θ_a : (J a -> x) -> (F a -> d)] natural in [a]. *)
  Record LanCocone (x : C) (d : D) := {
    lcc_map : forall a : A, hom (J a) x -> hom (F a) d ;
    lcc_natural : forall (a a' : A) (h : hom a a') (g : hom (J a') x),
      lcc_map a (cat_comp (fmor J h) g) = cat_comp (fmor F h) (lcc_map a' g) }.

  Arguments lcc_map {x d} _ a _.

  Record PointwiseLan := {
    plan_ob : C -> D ;
    plan_in : forall {a : A} {x : C}, hom (J a) x -> hom (F a) (plan_ob x) ;
    plan_in_natural : forall (a a' : A) (h : hom a a') (x : C) (g : hom (J a') x),
      plan_in (cat_comp (fmor J h) g) = cat_comp (fmor F h) (plan_in g) ;
    plan_ext : forall {x : C} {d : D}, LanCocone x d -> hom (plan_ob x) d ;
    plan_ext_in : forall (x : C) (d : D) (θ : LanCocone x d) (a : A) (g : hom (J a) x),
      cat_comp (plan_in g) (plan_ext θ) = lcc_map θ a g ;
    plan_ext_unique : forall (x : C) (d : D) (θ : LanCocone x d) (k : hom (plan_ob x) d),
      (forall (a : A) (g : hom (J a) x), cat_comp (plan_in g) k = lcc_map θ a g)
      -> k = plan_ext θ }.

  Arguments plan_in _ {a x} g.
  Arguments plan_ext _ {x d} θ.

  Context (L : PointwiseLan).

  (** Composing every injection with [k] is a cocone. *)
  Definition plan_cocone {x : C} {d : D} (k : hom (plan_ob L x) d) : LanCocone x d.
  Proof.
    srefine (Build_LanCocone x d (fun a g => cat_comp (plan_in L g) k) _).
    intros a a' h g. exact (ap (fun w => cat_comp w k) (plan_in_natural L a a' h x g) @ assoc' _ _ _).
  Defined. (* data: its maps are composites with the injections *)

  Example plan_cocone_map {x : C} {d : D} (k : hom (plan_ob L x) d) (a : A) (g : hom (J a) x)
    : lcc_map (plan_cocone k) a g = cat_comp (plan_in L g) k := idpath.

  Lemma plan_hom_ext {x : C} {d : D} (k k' : hom (plan_ob L x) d)
    (e : forall (a : A) (g : hom (J a) x), cat_comp (plan_in L g) k = cat_comp (plan_in L g) k')
    : k = k'.
  Proof.
    refine (plan_ext_unique L x d (plan_cocone k) k (fun a g => idpath) @ _).
    exact (plan_ext_unique L x d (plan_cocone k) k' (fun a g => (e a g)^))^.
  Qed.

  (** * 2. The functor and the left Kan extension *)

  Definition plan_fmor_cocone {x x' : C} (f : hom x x') : LanCocone x (plan_ob L x').
  Proof.
    srefine (Build_LanCocone x (plan_ob L x') (fun a g => plan_in L (cat_comp g f)) _).
    intros a a' h g. exact (ap (plan_in L) (assoc' _ _ _) @ plan_in_natural L a a' h x' _).
  Defined. (* data: the cocone the functor's action factors *)

  Definition plan_fmor {x x' : C} (f : hom x x') : hom (plan_ob L x) (plan_ob L x')
    := plan_ext L (plan_fmor_cocone f).

  Lemma plan_in_fmor {a : A} {x x' : C} (g : hom (J a) x) (f : hom x x')
    : cat_comp (plan_in L g) (plan_fmor f) = plan_in L (cat_comp g f).
  Proof. exact (plan_ext_in L x _ (plan_fmor_cocone f) a g). Qed.

  Definition plan_functor : Functor C D.
  Proof.
    snapply (Build_Functor C D (plan_ob L) (@plan_fmor)).
    - intro x. apply plan_hom_ext. intros a g.
      exact (plan_in_fmor g _ @ ap (plan_in L) (id_right g) @ (id_right _)^).
    - intros x x' x'' f f'. apply plan_hom_ext. intros a g.
      refine (plan_in_fmor g _ @ ap (plan_in L) (assoc _ _ _) @ _).
      refine ((plan_in_fmor _ f')^ @ _ @ assoc' _ _ _).
      exact (ap (fun w => cat_comp w _) (plan_in_fmor g f)^).
  Defined. (* data: the tensor of LanSkewMonoidal composes with it *)

  Example plan_functor_fmor {x x' : C} (f : hom x x')
    : fmor plan_functor f = plan_fmor f := idpath.

  Definition plan_unit : NatTrans F (functor_compose J plan_functor).
  Proof.
    srefine (Build_NatTrans A D F (functor_compose J plan_functor)
               (fun a => plan_in L (cat_id (J a))) _).
    intros a a' h.
    refine ((plan_in_natural L a a' h _ _)^ @ ap (plan_in L) (id_right _ @ (id_left _)^) @ _).
    exact (plan_in_fmor _ _)^.
  Defined. (* data: the unit of the left Kan extension *)

  Example plan_unit_component (a : A) : plan_unit a = plan_in L (cat_id (J a)) := idpath.

  Section Factor.

    Context `{Funext} {G : Functor C D} (s : NatTrans F (functor_compose J G)).

    Definition plan_factor_cocone (x : C) : LanCocone x (G x).
    Proof.
      srefine (Build_LanCocone x (G x) (fun a g => cat_comp (s a) (fmor G g)) _).
      intros a a' h g. cbn.
      refine (ap (cat_comp (s a)) (fmor_comp G _ _) @ assoc _ _ _ @ _ @ assoc' _ _ _).
      exact (ap (fun w => cat_comp w _) (nt_natural s h)^).
    Defined. (* data: the cocone the factorisation is induced by *)

    Definition plan_factor : NatTrans plan_functor G.
    Proof.
      srefine (Build_NatTrans C D plan_functor G (fun x => plan_ext L (plan_factor_cocone x)) _).
      intros x x' f. apply plan_hom_ext. intros a g.
      refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (plan_in_fmor g f) @ _).
      refine (plan_ext_in L _ _ _ a _ @ ap (cat_comp (s a)) (fmor_comp G g f) @ _).
      exact (assoc _ _ _ @ ap (fun w => cat_comp w _) (plan_ext_in L _ _ _ a g)^ @ assoc' _ _ _).
    Defined. (* data: the factorisation through the extension *)

    Lemma plan_factor_beta
      : cat_comp (A := functor_precategory A D)
          plan_unit (fmor (precompose J D) plan_factor) = s.
    Proof.
      apply path_nattrans. intro a.
      exact (plan_ext_in L _ _ _ a _ @ ap (cat_comp (s a)) (fmor_id G _) @ id_right _).
    Qed.

    Lemma plan_factor_unique (t : NatTrans plan_functor G)
      (e : cat_comp (A := functor_precategory A D)
             plan_unit (fmor (precompose J D) t) = s)
      : t = plan_factor.
    Proof.
      apply path_nattrans. intro x. apply plan_ext_unique. intros a g. cbn.
      refine (ap (fun w => cat_comp (plan_in L w) _) (id_left g)^ @ _).
      refine (ap (fun w => cat_comp w _) (plan_in_fmor _ g)^ @ assoc' _ _ _ @ _).
      refine (ap (cat_comp _) (nt_natural t g) @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w _) (ap (fun n : NatTrans F (functor_compose J G) => n a) e)).
    Qed.

  End Factor.

  (** A pointwise left Kan extension is a left Kan extension. *)
  Definition plan_leftkan `{Funext} : LeftKan J D F.
  Proof.
    snrefine (Build_Reflection (precompose J D) F plan_functor plan_unit _).
    intros G s. snrefine (Build_Contr _ (plan_factor s; plan_factor_beta s) _).
    intros [t e]. apply path_sigma_hprop. exact (plan_factor_unique s t e)^.
  Defined. (* data: its functor is the pointwise one *)

  Example plan_leftkan_functor `{Funext} : lan_functor J D plan_leftkan = plan_functor := idpath.

End Pointwise.

Arguments lcc_map {A C D J F x d} _ a _.
Arguments plan_ob {A C D J F} _ _.
Arguments plan_in {A C D J F} _ {a x} g.
Arguments plan_in_natural {A C D J F} _ {a a'} h {x} g.
Arguments plan_ext {A C D J F} _ {x d} θ.
Arguments plan_ext_in {A C D J F} _ {x d} θ {a} g.
Arguments plan_ext_unique {A C D J F} _ {x d} θ k _.
Arguments plan_hom_ext {A C D J F} L {x d} k k' e.
Arguments plan_fmor {A C D J F} L {x x'} f.
Arguments plan_in_fmor {A C D J F} L {a x x'} g f.
Arguments plan_functor {A C D J F} L.

(** * 3. The action on natural transformations *)

Section Map.

  Context {A C D : PreCategory} {J : Functor A C}.

  Definition plan_map_cocone {F F' : Functor A D} (L' : PointwiseLan J F') (σ : NatTrans F F')
    (x : C) : LanCocone J F x (plan_ob L' x).
  Proof.
    srefine (Build_LanCocone J F x (plan_ob L' x) (fun a g => cat_comp (σ a) (plan_in L' g)) _).
    intros a a' h g.
    refine (ap (cat_comp (σ a)) (plan_in_natural L' h g) @ assoc _ _ _ @ _ @ assoc' _ _ _).
    exact (ap (fun w => cat_comp w _) (nt_natural σ h)^).
  Defined. (* data: the cocone [Lan σ] factors *)

  (** [Lan σ] at [x]. *)
  Definition plan_map {F F' : Functor A D} (L : PointwiseLan J F) (L' : PointwiseLan J F')
    (σ : NatTrans F F') (x : C) : hom (plan_ob L x) (plan_ob L' x)
    := plan_ext L (plan_map_cocone L' σ x).

  Lemma plan_in_map {F F' : Functor A D} (L : PointwiseLan J F) (L' : PointwiseLan J F')
    (σ : NatTrans F F') {a : A} {x : C} (g : hom (J a) x)
    : cat_comp (plan_in L g) (plan_map L L' σ x) = cat_comp (σ a) (plan_in L' g).
  Proof. exact (plan_ext_in L _ g). Qed.

  Lemma plan_map_natural {F F' : Functor A D} (L : PointwiseLan J F) (L' : PointwiseLan J F')
    (σ : NatTrans F F') {x x' : C} (f : hom x x')
    : cat_comp (plan_fmor L f) (plan_map L L' σ x') = cat_comp (plan_map L L' σ x) (plan_fmor L' f).
  Proof.
    apply plan_hom_ext. intros a g.
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (plan_in_fmor L g f) @ plan_in_map L L' σ _ @ _).
    refine (ap (cat_comp _) (plan_in_fmor L' g f)^ @ assoc _ _ _ @ _ @ assoc' _ _ _).
    exact (ap (fun w => cat_comp w _) (plan_in_map L L' σ g)^).
  Qed.

  Lemma plan_map_id {F : Functor A D} (L : PointwiseLan J F) (x : C)
    : plan_map L L (nattrans_id F) x = cat_id (plan_ob L x).
  Proof.
    apply plan_hom_ext. intros a g.
    exact (plan_in_map L L _ g @ id_left _ @ (id_right _)^).
  Qed.

  Lemma plan_map_comp {F F' F'' : Functor A D} (L : PointwiseLan J F) (L' : PointwiseLan J F')
    (L'' : PointwiseLan J F'') (σ : NatTrans F F') (τ : NatTrans F' F'') (x : C)
    : plan_map L L'' (nattrans_comp σ τ) x = cat_comp (plan_map L L' σ x) (plan_map L' L'' τ x).
  Proof.
    apply plan_hom_ext. intros a g.
    refine (plan_in_map L L'' _ g @ assoc' _ _ _ @ (ap (cat_comp (σ a)) (plan_in_map L' L'' τ g))^ @ _).
    exact (assoc _ _ _ @ ap (fun w => cat_comp w _) (plan_in_map L L' σ g)^ @ assoc' _ _ _).
  Qed.

End Map.
