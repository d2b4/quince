(** The substitution tensor: for [J : A -> C] along which every
    [F : A -> C] has a pointwise left Kan extension, the functor
    precategory [[A, C]] is skew-monoidal with unit [J] and tensor
    [F ⊗ G = Lan F ∘ G]. Whiskering by [F] on the left is [Lan F]
    applied to a natural transformation, on the right [Lan σ]. The
    structure maps are induced on injections:
    [λ_G = λ ∘ G] with [ι g · λ = g] on [Lan J], [ρ_F = ι 1], and
    [α_{F,G,H} = α_{F,G} ∘ H] with [ι g · α_{F,G} = Lan F (ι g)]. Each
    law holds because two maps out of a pointwise extension agree when
    they agree after every injection. They are not isomorphisms in
    general, so [[A, C]] is skew-monoidal rather than monoidal.

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, section 3.2
    and Theorem 3.1 (pages 12-13); there [Lan_J] is a functor
    [[A, C] -> [C, C]] given in coend form, here each functor's
    pointwise extension of [PointwiseLan].

    Contents:
    1. The unitor and associator on the extensions
    2. The tensor, whiskerings and structure maps
    3. The laws
    4. The skew-monoidal functor precategory

    Layer: Categories.
    Dependencies: Category, Functor, NaturalTransformation,
    FunctorCategory, SkewMonoidal, PointwiseLan; Hierarchy Operations,
    Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  SkewMonoidal PointwiseLan.

Section LanSkew.

  Context `{fs : Funext} {A C : PreCategory} (J : Functor A C)
    (L : forall F : Functor A C, PointwiseLan J F).

  Local Notation Lan F := (plan_functor (L F)).

  (** [F ⊗ G = Lan F ∘ G]. *)
  Definition lan_tensor (F G : Functor A C) : Functor A C := functor_compose G (Lan F).

  Example lan_tensor_ob (F G : Functor A C) (a : A)
    : lan_tensor F G a = plan_ob (L F) (G a) := idpath.

  (** * 1. The unitor and associator on the extensions *)

  Definition lan_lunit_cocone (x : C) : LanCocone J J x x
    := Build_LanCocone J J x x (fun a g => g) (fun a a' h g => idpath).

  (** [λ : Lan J x -> x], with [ι g · λ = g]. *)
  Definition lan_lunit (x : C) : hom (plan_ob (L J) x) x := plan_ext (L J) (lan_lunit_cocone x).

  Lemma plan_in_lunit {a : A} {x : C} (g : hom (J a) x)
    : cat_comp (plan_in (L J) g) (lan_lunit x) = g.
  Proof. exact (plan_ext_in (L J) (lan_lunit_cocone x) g). Qed.

  Lemma lan_lunit_natural {x x' : C} (f : hom x x')
    : cat_comp (plan_fmor (L J) f) (lan_lunit x') = cat_comp (lan_lunit x) f.
  Proof.
    apply plan_hom_ext. intros a g.
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (plan_in_fmor (L J) g f) @ _).
    exact (plan_in_lunit _ @ ap (fun w => cat_comp w f) (plan_in_lunit g)^ @ assoc' _ _ _).
  Qed.

  Definition lan_assoc_cocone (F G : Functor A C) (x : C)
    : LanCocone J (lan_tensor F G) x (plan_ob (L F) (plan_ob (L G) x)).
  Proof.
    srefine (Build_LanCocone J (lan_tensor F G) x _
               (fun a g => plan_fmor (L F) (plan_in (L G) g)) _).
    intros a a' h g.
    exact (ap (plan_fmor (L F)) (plan_in_natural (L G) h g) @ fmor_comp (Lan F) _ _).
  Defined. (* data: the cocone the associator factors *)

  (** [α_{F,G} : Lan (F ⊗ G) x -> Lan F (Lan G x)], with
      [ι g · α = Lan F (ι g)]. *)
  Definition lan_assoc (F G : Functor A C) (x : C)
    : hom (plan_ob (L (lan_tensor F G)) x) (plan_ob (L F) (plan_ob (L G) x))
    := plan_ext (L (lan_tensor F G)) (lan_assoc_cocone F G x).

  Lemma plan_in_assoc (F G : Functor A C) {a : A} {x : C} (g : hom (J a) x)
    : cat_comp (plan_in (L (lan_tensor F G)) g) (lan_assoc F G x)
      = plan_fmor (L F) (plan_in (L G) g).
  Proof. exact (plan_ext_in (L (lan_tensor F G)) (lan_assoc_cocone F G x) g). Qed.

  Lemma lan_assoc_natural (F G : Functor A C) {x x' : C} (f : hom x x')
    : cat_comp (plan_fmor (L (lan_tensor F G)) f) (lan_assoc F G x')
      = cat_comp (lan_assoc F G x) (plan_fmor (L F) (plan_fmor (L G) f)).
  Proof.
    apply plan_hom_ext. intros a g.
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (plan_in_fmor _ g f) @ plan_in_assoc F G _ @ _).
    refine (ap (plan_fmor (L F)) (plan_in_fmor (L G) g f)^ @ fmor_comp (Lan F) _ _ @ _).
    exact (ap (fun w => cat_comp w _) (plan_in_assoc F G g)^ @ assoc' _ _ _).
  Qed.

  (** * 2. The tensor, whiskerings and structure maps *)

  Definition lan_lwhisker (F : Functor A C) {G G' : Functor A C} (τ : NatTrans G G')
    : NatTrans (lan_tensor F G) (lan_tensor F G')
    := post_whisker τ (Lan F).

  Definition lan_rwhisker {F F' : Functor A C} (G : Functor A C) (σ : NatTrans F F')
    : NatTrans (lan_tensor F G) (lan_tensor F' G).
  Proof.
    srefine (Build_NatTrans A C (lan_tensor F G) (lan_tensor F' G)
               (fun a => plan_map (L F) (L F') σ (G a)) _).
    intros a b h. exact (plan_map_natural (L F) (L F') σ (fmor G h)).
  Defined. (* data: the right whiskering of the skew-monoidal structure *)

  Example lan_rwhisker_component {F F' : Functor A C} (G : Functor A C) (σ : NatTrans F F') (a : A)
    : lan_rwhisker G σ a = plan_map (L F) (L F') σ (G a) := idpath.

  Definition lan_lunitor (G : Functor A C) : NatTrans (lan_tensor J G) G.
  Proof.
    srefine (Build_NatTrans A C (lan_tensor J G) G (fun a => lan_lunit (G a)) _).
    intros a b h. exact (lan_lunit_natural (fmor G h)).
  Defined. (* data: the left unitor of the skew-monoidal structure *)

  Example lan_lunitor_component (G : Functor A C) (a : A)
    : lan_lunitor G a = lan_lunit (G a) := idpath.

  (** [ρ_F = ι 1 : F -> Lan F ∘ J], the unit of the extension. *)
  Definition lan_runitor (F : Functor A C) : NatTrans F (lan_tensor F J) := plan_unit J F (L F).

  Example lan_runitor_component (F : Functor A C) (a : A)
    : lan_runitor F a = plan_in (L F) (cat_id (J a)) := idpath.

  Definition lan_associator (F G H : Functor A C)
    : NatTrans (lan_tensor (lan_tensor F G) H) (lan_tensor F (lan_tensor G H)).
  Proof.
    srefine (Build_NatTrans A C (lan_tensor (lan_tensor F G) H) (lan_tensor F (lan_tensor G H))
               (fun a => lan_assoc F G (H a)) _).
    intros a b h. exact (lan_assoc_natural F G (fmor H h)).
  Defined. (* data: the associator of the skew-monoidal structure *)

  Example lan_associator_component (F G H : Functor A C) (a : A)
    : lan_associator F G H a = lan_assoc F G (H a) := idpath.

  (** * 3. The laws *)

  Lemma lan_assoc_map_l {F F' : Functor A C} (G : Functor A C) (σ : NatTrans F F') (x : C)
    : cat_comp (lan_assoc F G x) (plan_map (L F) (L F') σ (plan_ob (L G) x))
      = cat_comp (plan_map (L (lan_tensor F G)) (L (lan_tensor F' G)) (lan_rwhisker G σ) x)
          (lan_assoc F' G x).
  Proof.
    apply plan_hom_ext. intros a g.
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (plan_in_assoc F G g) @ _).
    refine ((plan_map_natural (L F) (L F') σ _) @ _).
    refine (ap (cat_comp _) (plan_in_assoc F' G g)^ @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) (plan_in_map _ _ (lan_rwhisker G σ) g)^ @ assoc' _ _ _).
  Qed.

  Lemma lan_assoc_map_m (F : Functor A C) {G G' : Functor A C} (τ : NatTrans G G') (x : C)
    : cat_comp (lan_assoc F G x) (plan_fmor (L F) (plan_map (L G) (L G') τ x))
      = cat_comp (plan_map (L (lan_tensor F G)) (L (lan_tensor F G')) (lan_lwhisker F τ) x)
          (lan_assoc F G' x).
  Proof.
    apply plan_hom_ext. intros a g.
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (plan_in_assoc F G g) @ _).
    refine ((fmor_comp (Lan F) _ _)^ @ ap (plan_fmor (L F)) (plan_in_map _ _ τ g) @ _).
    refine (fmor_comp (Lan F) _ _ @ ap (cat_comp _) (plan_in_assoc F G' g)^ @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) (plan_in_map _ _ (lan_lwhisker F τ) g)^ @ assoc' _ _ _).
  Qed.

  Lemma lan_triangle_at (F : Functor A C) (x : C)
    : cat_comp (cat_comp (plan_map (L F) (L (lan_tensor F J)) (lan_runitor F) x) (lan_assoc F J x))
        (plan_fmor (L F) (lan_lunit x))
      = cat_id (plan_ob (L F) x).
  Proof.
    apply plan_hom_ext. intros a g.
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (assoc _ _ _) @ _).
    refine (ap (fun w => cat_comp (cat_comp w _) _) (plan_in_map _ _ (lan_runitor F) g) @ _).
    refine (ap (fun w => cat_comp w _) (assoc' _ _ _ @ ap (cat_comp _) (plan_in_assoc F J g)) @ _).
    refine (assoc' _ _ _ @ ap (cat_comp _) (fmor_comp (Lan F) _ _)^ @ _).
    refine (ap (fun w => cat_comp _ (plan_fmor (L F) w)) (plan_in_lunit g) @ _).
    exact (plan_in_fmor (L F) _ g @ ap (plan_in (L F)) (id_left g) @ (id_right _)^).
  Qed.

  Lemma lan_assoc_lunit_at (G : Functor A C) (x : C)
    : cat_comp (lan_assoc J G x) (lan_lunit (plan_ob (L G) x))
      = plan_map (L (lan_tensor J G)) (L G) (lan_lunitor G) x.
  Proof.
    apply plan_hom_ext. intros a g.
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (plan_in_assoc J G g) @ _).
    exact (lan_lunit_natural _ @ (plan_in_map _ _ (lan_lunitor G) g)^).
  Qed.

  Lemma lan_pentagon_at (F G H : Functor A C) (x : C)
    : cat_comp (cat_comp (plan_map (L (lan_tensor (lan_tensor F G) H))
                            (L (lan_tensor F (lan_tensor G H))) (lan_associator F G H) x)
                  (lan_assoc F (lan_tensor G H) x))
        (plan_fmor (L F) (lan_assoc G H x))
      = cat_comp (lan_assoc (lan_tensor F G) H x) (lan_assoc F G (plan_ob (L H) x)).
  Proof.
    apply plan_hom_ext. intros a g.
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (assoc _ _ _) @ _).
    refine (ap (fun w => cat_comp (cat_comp w _) _) (plan_in_map _ _ (lan_associator F G H) g) @ _).
    refine (ap (fun w => cat_comp w _) (assoc' _ _ _ @ ap (cat_comp _) (plan_in_assoc F _ g)) @ _).
    refine (assoc' _ _ _ @ ap (cat_comp _) (fmor_comp (Lan F) _ _)^ @ _).
    refine (ap (fun w => cat_comp _ (plan_fmor (L F) w)) (plan_in_assoc G H g) @ _).
    refine ((lan_assoc_natural F G _)^ @ _).
    exact (ap (fun w => cat_comp w _) (plan_in_assoc _ H g)^ @ assoc' _ _ _).
  Qed.

  (** * 4. The skew-monoidal functor precategory *)

  Definition lan_skewmonoidal_data : SkewMonoidalData (functor_precategory A C).
  Proof.
    snapply (Build_SkewMonoidalData (functor_precategory A C) lan_tensor
               (@lan_lwhisker) (@lan_rwhisker)).
    - intros F G. apply path_nattrans. intro a. exact (fmor_id (Lan F) _).
    - intros F G. apply path_nattrans. intro a. exact (plan_map_id (L F) _).
    - intros F G1 G2 G3 τ1 τ2. apply path_nattrans. intro a. exact (fmor_comp (Lan F) _ _).
    - intros F1 F2 F3 G σ1 σ2. apply path_nattrans. intro a. exact (plan_map_comp _ _ _ σ1 σ2 _).
    - intros F F' G G' σ τ. apply path_nattrans. intro a.
      exact (plan_map_natural (L F) (L F') σ (τ a))^.
    - exact J.
    - exact lan_lunitor.
    - exact lan_runitor.
    - exact lan_associator.
    - intros G G' τ. apply path_nattrans. intro a. exact (lan_lunit_natural (τ a)).
    - intros F F' σ. apply path_nattrans. intro a. exact (plan_in_map (L F) (L F') σ _)^.
    - intros F G H H' h. apply path_nattrans. intro a. exact (lan_assoc_natural F G (h a))^.
    - intros F F' G H σ. apply path_nattrans. intro a. exact (lan_assoc_map_l G σ (H a)).
    - intros F G G' H τ. apply path_nattrans. intro a. exact (lan_assoc_map_m F τ (H a)).
  Defined. (* data: lan_skewmonoidal carries it *)

  Definition lan_skewmonoidal : SkewMonoidal (functor_precategory A C).
  Proof.
    snapply (Build_SkewMonoidal (functor_precategory A C) lan_skewmonoidal_data).
    - apply path_nattrans. intro a. exact (plan_in_lunit _).
    - intros F G. apply path_nattrans. intro a. exact (lan_triangle_at F (G a)).
    - intros G H. apply path_nattrans. intro a. exact (lan_assoc_lunit_at G (H a)).
    - intros F G. apply path_nattrans. intro a. exact (plan_in_assoc F G _).
    - intros F G H K. apply path_nattrans. intro a. exact (lan_pentagon_at F G H (K a)).
  Defined. (* data: RelativeSkewMonoid's skew-monoids live in it *)

  Example lan_skewmonoidal_tensor (F G : Functor A C)
    : sk_tensor lan_skewmonoidal F G = functor_compose G (plan_functor (L F)) := idpath.

  Example lan_skewmonoidal_unit : sk_unit lan_skewmonoidal = J := idpath.

End LanSkew.
