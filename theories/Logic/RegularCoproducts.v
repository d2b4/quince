(** Regular categories from left adjoints to substitution. A choice,
    for every morphism [u : a -> c], of a left adjoint [∐_u] to
    substitution [u^*] on subobjects ([SubCoproducts]) gives images:
    the image of [u] is [∐_u ⊤] ([image_of_coproducts],
    [images_of_coproducts]). Two such choices agree up to mutual [≤]
    ([sub_coprod_unique]), so [∐_u] is the existential quantifier of
    those images ([sub_coprod_exists]), and the images of [∃]'s
    coproducts are the images one started from
    ([image_coproducts_of_images]). When [∐] satisfies Beck-Chevalley
    ([SubCoproductsBC]) the images are stable
    ([stable_images_of_coproducts]), so a category with a terminal
    object and pullbacks is regular ([regular_of_coproducts]); a
    regular category's [∃] satisfies it ([coproducts_bc_of_regular]).
    With binary products, left adjoints along the first projections
    [c × a -> c] alone give every [∐_u], as [∐_π] after composition
    with the graph [⟨u, id⟩ : a ↣ c × a] ([graph_mor],
    [ismonic_graph], [subcoproducts_of_simple]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Theorem 4.4.4 and its proof, pp. 258-260: the
    step (iii) ⇒ (i), "Given a morphism u: I → J, define the image of
    u as: m(u) = (Im(u) ↣ J) = ∐_u(⊤) = ∐_u(id_I)", "If also u = n ∘ f
    with n monic, then id_I ≤ u^*(n) and thus, by transposition,
    m(u) = ∐_u(id_I) ≤ n. Stability follows from the Beck-Chevalley
    condition"; and the adjunction of (iv) ⇒ (iii), "Coproducts along
    an arbitrary map u: I → J are obtained by writing
    u = π ∘ ⟨u, id⟩: I ↣ J × I → J as composite of a mono and a
    Cartesian projection". Differences: the fibrations of (iii) and
    (iv) are given in indexed form, as a family of monotone maps
    between the preorders of [Logic/Subobject], unquotiented; Frobenius,
    part of Jacobs's (iii), is not used by (iii) ⇒ (i) and is not
    assumed; finite limits are a terminal object and chosen pullbacks.
    The fibred parts (ii), (iv) and (v), and Beck-Chevalley in
    (iv) ⇒ (iii), are not here.

    Contents:
    1. Left adjoints to substitution
    2. Images from left adjoints
    3. Stability from Beck-Chevalley
    4. Coproducts along projections

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Notations.
From Quince.Categories Require Import Category MonicEpi Terminal BinProduct.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectImage SubobjectExists
  SubobjectStable RegularCategory SubobjectMonic.
Local Open Scope hierarchy_scope.

(** * 1. Left adjoints to substitution *)

(** For every morphism [u], a map [∐_u] on subobjects with
    [∐_u S ≤ T] exactly when [S ≤ u^*T]. *)
Definition SubCoproducts {C : PreCategory} (PB : Pullbacks C) : Type
  := forall (a c : C) (u : hom a c),
       {E : Subobject a -> Subobject c
        & forall (S : Subobject a) (T : Subobject c), E S ≤ T <-> S ≤ sub_pull PB u T}.

Section Coproducts.

  Context {C : PreCategory} {PB : Pullbacks C} (Σ : SubCoproducts PB).

  Definition sub_coprod {a c : C} (u : hom a c) (S : Subobject a) : Subobject c
    := (Σ a c u).1 S.

  Definition sub_coprod_adj {a c : C} (u : hom a c) (S : Subobject a) (T : Subobject c)
    : sub_coprod u S ≤ T <-> S ≤ sub_pull PB u T
    := (Σ a c u).2 S T.

  Lemma sub_coprod_unit {a c : C} (u : hom a c) (S : Subobject a)
    : S ≤ sub_pull PB u (sub_coprod u S).
  Proof. exact (fst (sub_coprod_adj u S _) (sub_le_refl _)). Qed.

  Lemma sub_coprod_counit {a c : C} (u : hom a c) (T : Subobject c)
    : sub_coprod u (sub_pull PB u T) ≤ T.
  Proof. exact (snd (sub_coprod_adj u _ T) (sub_le_refl _)). Qed.

  Lemma sub_coprod_mono {a c : C} (u : hom a c) {S S' : Subobject a}
    : S ≤ S' -> sub_coprod u S ≤ sub_coprod u S'.
  Proof.
    intros s. apply (snd (sub_coprod_adj u S _)).
    exact (sub_le_trans s (sub_coprod_unit u S')).
  Qed.

End Coproducts.

Example sub_coprod_unfold {C : PreCategory} {PB : Pullbacks C} (Σ : SubCoproducts PB)
  {a c : C} (u : hom a c) (S : Subobject a) : sub_coprod Σ u S = (Σ a c u).1 S := idpath.

(** Chosen images give left adjoints: [∃_u] ([sub_exists_adj]). *)
Definition subcoproducts_of_images {C : PreCategory} (PB : Pullbacks C) (IM : Images C)
  : SubCoproducts PB
  := fun a c u => (sub_exists IM u; sub_exists_adj PB IM u).

Example subcoproducts_of_images_coprod {C : PreCategory} (PB : Pullbacks C) (IM : Images C)
  {a c : C} (u : hom a c) (S : Subobject a)
  : sub_coprod (subcoproducts_of_images PB IM) u S = sub_exists IM u S := idpath.

(** Left adjoints are unique up to mutual [≤]. *)
Lemma sub_coprod_unique {C : PreCategory} {PB : Pullbacks C} (Σ Σ' : SubCoproducts PB)
  {a c : C} (u : hom a c) (S : Subobject a) : sub_coprod Σ u S ≤ sub_coprod Σ' u S.
Proof. apply (snd (sub_coprod_adj Σ u S _)). exact (sub_coprod_unit Σ' u S). Qed.

(** * 2. Images from left adjoints *)

(** [u] factors through [S] exactly when [⊤ ≤ u^*S]. *)
Lemma factors_iff_top_le_pull {C : PreCategory} (PB : Pullbacks C) {a c : C} (u : hom a c)
  (S : Subobject c) : FactorsThrough u S <-> sub_top a ≤ sub_pull PB u S.
Proof.
  split.
  - intros f. exact (factors_pull PB u (factors_path f (id_left u)^)).
  - intros t. exact (factors_path (pull_factors PB u t) (id_left u)).
Qed.

Section Images.

  Context {C : PreCategory} {PB : Pullbacks C} (Σ : SubCoproducts PB).

  (** The image of [u] is [∐_u ⊤]: [u] factors through it by the
      unit, and below every [S] that [u] factors through by
      transposition. *)
  Definition image_of_coproducts {a c : C} (u : hom a c) : ImageOf u
    := Build_ImageOf (sub_coprod Σ u (sub_top a))
         (snd (factors_iff_top_le_pull PB u _) (sub_coprod_unit Σ u (sub_top a)))
         (fun S f => snd (sub_coprod_adj Σ u _ S) (fst (factors_iff_top_le_pull PB u S) f)).

  Definition images_of_coproducts : Images C := fun a c u => image_of_coproducts u.

  (** So [∐_u] is the existential quantifier of these images. *)
  Theorem sub_coprod_exists {a c : C} (u : hom a c) (S : Subobject a)
    : (sub_coprod Σ u S ≤ sub_exists images_of_coproducts u S)
      * (sub_exists images_of_coproducts u S ≤ sub_coprod Σ u S).
  Proof.
    exact (sub_coprod_unique Σ (subcoproducts_of_images PB images_of_coproducts) u S,
           sub_coprod_unique (subcoproducts_of_images PB images_of_coproducts) Σ u S).
  Qed.

End Images.

Example images_of_coproducts_sub {C : PreCategory} {PB : Pullbacks C} (Σ : SubCoproducts PB)
  {a c : C} (u : hom a c)
  : im_sub (images_of_coproducts Σ a c u) = sub_coprod Σ u (sub_top a) := idpath.

(** Starting from chosen images, the images of their [∃] are the same
    subobjects up to mutual [≤]. *)
Theorem image_coproducts_of_images {C : PreCategory} (PB : Pullbacks C) (IM : Images C)
  {a c : C} (u : hom a c)
  : (im_sub (images_of_coproducts (subcoproducts_of_images PB IM) a c u) ≤ im_sub (IM a c u))
    * (im_sub (IM a c u) ≤ im_sub (images_of_coproducts (subcoproducts_of_images PB IM) a c u)).
Proof. exact (image_unique _ _). Qed.

(** * 3. Stability from Beck-Chevalley *)

(** Beck-Chevalley for [∐], the inequality that does not hold in
    general, for the chosen pullback of [u] along [w]. *)
Definition SubCoproductsBC {C : PreCategory} {PB : Pullbacks C} (Σ : SubCoproducts PB) : Type
  := forall (l i j : C) (w : hom l j) (u : hom i j) (S : Subobject i),
       sub_pull PB w (sub_coprod Σ u S)
       ≤ sub_coprod Σ (pb_pr1 (PB _ _ _ w u)) (sub_pull PB (pb_pr2 (PB _ _ _ w u)) S).

Example subcoproductsbc_unfold {C : PreCategory} {PB : Pullbacks C} (Σ : SubCoproducts PB)
  (bc : SubCoproductsBC Σ) {l i j : C} (w : hom l j) (u : hom i j)
  : sub_pull PB w (sub_coprod Σ u (sub_top i))
    ≤ sub_coprod Σ (pb_pr1 (PB _ _ _ w u)) (sub_pull PB (pb_pr2 (PB _ _ _ w u)) (sub_top i))
  := bc l i j w u (sub_top i).

(** [w^*(∐_u ⊤) ≤ ∐_{w^*u}(t^*⊤) ≤ ∐_{w^*u} ⊤]. *)
Theorem stable_images_of_coproducts {C : PreCategory} {PB : Pullbacks C} (Σ : SubCoproducts PB)
  (bc : SubCoproductsBC Σ) : StableImages PB (images_of_coproducts Σ).
Proof.
  intros l i j w u.
  refine (sub_le_trans (bc l i j w u (sub_top i)) _).
  exact (sub_coprod_mono Σ _ (sub_le_top _)).
Qed.

(** Theorem 4.4.4, (iii) ⇒ (i). *)
Definition regular_of_coproducts {C : PreCategory} {z : C} (tz : IsTerminal z)
  {PB : Pullbacks C} (Σ : SubCoproducts PB) (bc : SubCoproductsBC Σ) : IsRegular C
  := Build_IsRegular z tz PB (images_of_coproducts Σ) (stable_images_of_coproducts Σ bc).

Example regular_of_coproducts_images {C : PreCategory} {z : C} (tz : IsTerminal z)
  {PB : Pullbacks C} (Σ : SubCoproducts PB) (bc : SubCoproductsBC Σ)
  : reg_images (regular_of_coproducts tz Σ bc) = images_of_coproducts Σ := idpath.

(** And (i) ⇒ (iii)'s Beck-Chevalley, for [∃]. *)
Theorem coproducts_bc_of_regular {C : PreCategory} (R : IsRegular C)
  : SubCoproductsBC (subcoproducts_of_images (reg_pullbacks R) (reg_images R)).
Proof. intros l i j w u S. exact (fst (regular_beck_chevalley R w u S)). Qed.

(** In sets. *)
Example hset_regular_of_coproducts `{Funext}
  : IsRegular hset_precategory
  := regular_of_coproducts (reg_isterminal hset_regular)
       (subcoproducts_of_images hset_pullbacks hset_images)
       (coproducts_bc_of_regular hset_regular).

(** * 4. Coproducts along projections *)

(** Substitution along equal morphisms. *)
Lemma sub_pull_path_le {C : PreCategory} (PB : Pullbacks C) {a c : C} {h h' : hom a c}
  (p : h = h') (S : Subobject c) : sub_pull PB h S ≤ sub_pull PB h' S.
Proof. destruct p. exact (sub_le_refl _). Qed.

Section Simple.

  Context {C : PreCategory} (PB : Pullbacks C) (BP : forall a b : C, BinProduct a b).

  (** Left adjoints along the first projections [c × a -> c]. *)
  Definition SimpleCoproducts : Type
    := forall (c a : C),
         {E : Subobject (bp_ob (BP c a)) -> Subobject c
          & forall (S : Subobject (bp_ob (BP c a))) (T : Subobject c),
              E S ≤ T <-> S ≤ sub_pull PB (bp_pr1 (BP c a)) T}.

  (** The graph [⟨u, id⟩ : a -> c × a] of [u]. *)
  Definition graph_mor {a c : C} (u : hom a c) : hom a (bp_ob (BP c a))
    := bp_pair (BP c a) u (cat_id a).

  Lemma ismonic_graph {a c : C} (u : hom a c) : IsMonic (graph_mor u).
  Proof.
    apply (ismonic_cancel _ (bp_pr2 (BP c a))).
    unfold graph_mor. rewrite bp_pair_pr2. exact (ismonic_id a).
  Qed.

  (** [∐_u S] is [∐_π ⟨u, id⟩∘S]: [∐_π (⟨u, id⟩∘S) ≤ T] iff
      [⟨u, id⟩∘S ≤ π^*T] iff [S ≤ ⟨u, id⟩^*π^*T] iff [S ≤ u^*T]. *)
  Definition subcoproducts_of_simple (Π : SimpleCoproducts) : SubCoproducts PB.
  Proof.
    intros a c u.
    exists (fun S => (Π c a).1 (sub_postcomp (graph_mor u) (ismonic_graph u) S)).
    intros S T.
    pose (gp := bp_pair_pr1 (BP c a) u (cat_id a) : cat_comp (graph_mor u) (bp_pr1 (BP c a)) = u).
    refine (iff_compose ((Π c a).2 _ T) _).
    refine (iff_compose (sub_postcomp_adj PB (graph_mor u) (ismonic_graph u) S _) _).
    split.
    - intros s. refine (sub_le_trans s _).
      refine (sub_le_trans (snd (sub_pull_comp PB (graph_mor u) (bp_pr1 (BP c a)) T)) _).
      exact (sub_pull_path_le PB gp T).
    - intros s. refine (sub_le_trans s _).
      refine (sub_le_trans (sub_pull_path_le PB gp^ T) _).
      exact (fst (sub_pull_comp PB (graph_mor u) (bp_pr1 (BP c a)) T)).
  Defined. (* data: the map [∐_u], which [subcoproducts_of_simple_coprod] computes *)

End Simple.

Example graph_mor_pr2 {C : PreCategory} (BP : forall a b : C, BinProduct a b) {a c : C}
  (u : hom a c) : cat_comp (graph_mor BP u) (bp_pr2 (BP c a)) = cat_id a
  := bp_pair_pr2 (BP c a) u (cat_id a).

Example subcoproducts_of_simple_coprod {C : PreCategory} (PB : Pullbacks C)
  (BP : forall a b : C, BinProduct a b) (Π : SimpleCoproducts PB BP) {a c : C}
  (u : hom a c) (S : Subobject a)
  : sub_coprod (subcoproducts_of_simple PB BP Π) u S
    = (Π c a).1 (sub_postcomp (graph_mor BP u) (ismonic_graph BP u) S) := idpath.
