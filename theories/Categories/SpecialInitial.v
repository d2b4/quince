(** The initial-object lemma of the special adjoint functor theorem. A
    family [k] of objects is coseparating when morphisms into any
    object are told apart by their composites into the members. A
    well-powering gives each object a family of monomorphisms, indexed
    by a type no larger than the hom-types, of which every monomorphism
    into it is merely isomorphic to one. In a complete category with
    both, the intersection [i] of all the subobjects of the product [p]
    of [k] is initial. A map [i -> c] exists, merely, through the
    pullback along [p -> ∏_{(j, h : c -> k j)} k j] of the monic map
    [c -> ∏_{(j, h)} k j]; and there is at most one, since the
    equalizer of two maps [i -> c] is a subobject of [p] that [i]
    lies below, which makes that equalizer split.

    Original, following Riehl, Category Theory in Context, 2nd ed.,
    author's PDF, Lemma 4.7.11, printed p. 179, with "every collection
    of subobjects has an intersection" given by completeness and a
    well-powering, as on that page. Riehl's uniqueness argues by
    minimality; here the equalizer splits directly, with no excluded
    middle, and the mere existence becomes the centre of a proposition,
    with no choice.

    Contents:
    1. Coseparating families and well-powerings
    2. The intersection of all subobjects of the product
    3. The intersection is initial

    Layer: Categories.
    Dependencies: Category, Iso, Diagram, Equalizer, MonicEpi, Terminal,
    Continuity, WeaklyInitial, LimitMonic; Combinatorics Graph; Hierarchy
    Operations, Notations; HoTT Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Category Iso Diagram Equalizer MonicEpi Terminal Continuity
  WeaklyInitial LimitMonic.

(** * 1. Coseparating families and well-powerings *)

Definition IsCoseparating {C : PreCategory} {I : Type} (k : I -> C) : Type
  := forall (x y : C) (f g : hom x y),
     (forall (i : I) (h : hom y (k i)), cat_comp f h = cat_comp g h) -> f = g.

(** The empty family is coseparating in a precategory whose hom-types
    are propositions. *)
Example iscoseparating_hprop_hom {C : PreCategory} (hp : forall x y : C, IsHProp (hom x y))
  : IsCoseparating (C := C) (Empty_rec : Empty -> C)
  := fun x y f g _ => path_ishprop f g.

Record SubobjectFamily@{uo uh +} {C : PreCategory@{uo uh}} (c : C) := {
  sub_index : Type@{uh} ;
  sub_ob : sub_index -> C ;
  sub_arrow : forall t, hom (sub_ob t) c ;
  sub_monic : forall t, IsMonic (sub_arrow t) ;
  sub_all : forall (a : C) (m : hom a c), IsMonic m ->
    merely {t : sub_index & {u : Iso a (sub_ob t) & cat_comp (iso_mor u) (sub_arrow t) = m}} }.

Arguments sub_index {C c} _.
Arguments sub_ob {C c} _ _.
Arguments sub_arrow {C c} _ _.
Arguments sub_monic {C c} _ _.
Arguments sub_all {C c} _ _ _ _.

Section Special.

  Universes uo uh.

  Context {C : PreCategory@{uo uh}}.

  Definition WellPowering : Type := forall c : C, SubobjectFamily@{uo uh _} c.

  (** The shape of a product: the index type, and no edges. *)
  Definition product_graph (I : Type@{uh}) : PreGraph@{uh uh}
    := Build_PreGraph I (fun _ _ => Empty).

  Example product_graph_edge (I : Type@{uh}) (i j : I) : edge (product_graph I) i j = Empty
    := idpath.

  Definition product_diagram {I : Type@{uh}} (k : I -> C) : Diagram (product_graph I) C
    := Build_Diagram (product_graph I) C k (fun _ _ e => Empty_rec e).

  Example product_diagram_dob {I : Type@{uh}} (k : I -> C) (i : I)
    : dob (product_diagram k) i = k i := idpath.

  (** A family of morphisms out of one object, a cone over a product. *)
  Definition product_cone {I : Type@{uh}} (k : I -> C) {z : C} (h : forall i, hom z (k i))
    : Cone (product_diagram k) z
    := Build_Cone _ C (product_diagram k) z h (fun _ _ e => Empty_rec e).

  Example product_cone_mor {I : Type@{uh}} (k : I -> C) {z : C} (h : forall i, hom z (k i))
    (i : I) : cone_mor (product_cone k h) i = h i := idpath.

  Context (lim : HasLimits C) (W : WellPowering) {I : Type@{uh}} (k : I -> C)
    (cs : IsCoseparating k).

  (** * 2. The intersection of all subobjects of the product *)

  Local Notation LP := (lim _ (product_diagram k)).

  Definition saft_product : C := lim_ob LP.

  Example saft_product_unfold : saft_product = lim_ob LP := idpath.

  Local Notation S := (W saft_product).
  Local Notation LM := (lim _ (wide_cospan (sub_ob S) (sub_arrow S))).

  Definition saft_meet : C := lim_ob LM.

  Example saft_meet_unfold : saft_meet = lim_ob LM := idpath.

  Local Notation iota := (cone_mor (lim_cone LM) None).

  Lemma ismonic_saft_meet : IsMonic iota.
  Proof. exact (ismonic_wide_pullback _ _ (sub_monic S) LM). Qed.

  (** The intersection lies below every subobject of the product. *)
  Lemma saft_meet_below (a : C) (m : hom a saft_product) (mm : IsMonic m)
    : merely {u : hom saft_meet a & cat_comp u m = iota}.
  Proof.
    refine (Trunc_functor (-1) _ (sub_all S a m mm)).
    intros [t [u e]].
    exists (cat_comp (cone_mor (lim_cone LM) (Some t)) (iso_inv (iso_is_iso u))).
    refine (assoc' _ _ _ @ ap (cat_comp _) (ap (cat_comp _) e^ @ assoc _ _ _) @ _).
    refine (ap (fun w => cat_comp _ (cat_comp w _)) (iso_retr (iso_is_iso u)) @ _).
    refine (ap (cat_comp _) (id_left _) @ _).
    exact (cone_comm (lim_cone LM) (u := Some t) (v := None) tt).
  Qed.

  (** * 3. The intersection is initial *)

  Lemma hom_saft_meet_hprop (c : C) : IsHProp (hom saft_meet c).
  Proof.
    apply hprop_allpath. intros f g.
    pose (E := equalizer_of_limit (lim _ (parallel_diagram f g))).
    pose (e := eq_arrow E).
    assert (me : IsMonic (cat_comp e iota)).
    { exact (ismonic_comp _ _ (ismonic_equalizer (eq_is E)) ismonic_saft_meet). }
    pose proof (saft_meet_below _ _ me) as w. strip_truncations. destruct w as [u q].
    assert (r : cat_comp u e = cat_id saft_meet).
    { apply ismonic_saft_meet. exact (assoc' _ _ _ @ q @ (id_left _)^). }
    refine ((id_left f)^ @ ap (fun y => cat_comp y f) r^ @ assoc' _ _ _ @ _).
    refine (ap (cat_comp u) (fst (eq_is E)) @ assoc _ _ _ @ _).
    exact (ap (fun y => cat_comp y g) r @ id_left g).
  Qed.

  (** The family of all maps from [c] into the members. *)
  Definition cosep_diagram (c : C) : Diagram (product_graph {j : I & hom c (k j)}) C
    := product_diagram (fun jh : {j : I & hom c (k j)} => k jh.1).

  Definition cosep_cone (c : C) : Cone (cosep_diagram c) c
    := product_cone (fun jh : {j : I & hom c (k j)} => k jh.1) (fun jh => jh.2).

  Example cosep_cone_mor (c : C) (jh : {j : I & hom c (k j)})
    : cone_mor (cosep_cone c) jh = jh.2 := idpath.

  Local Notation LC c := (lim _ (cosep_diagram c)).

  Lemma ismonic_cosep_map (c : C) : IsMonic (lim_arrow (LC c) (cosep_cone c)).
  Proof.
    intros z u v p. apply cs. intros j h.
    refine (ap (cat_comp u) (lim_arrow_comm (LC c) (cosep_cone c) (j; h))^ @ assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) p @ assoc' _ _ _ @ _).
    exact (ap (cat_comp v) (lim_arrow_comm (LC c) (cosep_cone c) (j; h))).
  Qed.

  (** The product's projections, reindexed by the maps from [c]. *)
  Definition saft_reindex (c : C) : hom saft_product (lim_ob (LC c))
    := lim_arrow (LC c)
         (product_cone (fun jh : {j : I & hom c (k j)} => k jh.1)
            (fun jh => cone_mor (lim_cone LP) jh.1)).

  Lemma saft_reindex_comm (c : C) (jh : {j : I & hom c (k j)})
    : cat_comp (saft_reindex c) (cone_mor (lim_cone (LC c)) jh) = cone_mor (lim_cone LP) jh.1.
  Proof. exact (lim_arrow_comm (LC c) _ jh). Qed.

  Theorem isinitial_saft_meet : IsInitial saft_meet.
  Proof.
    intro c. pose proof (hom_saft_meet_hprop c) as hp. apply (contr_inhabited_hprop _).
    pose (PB := lim _ (cospan_diagram (saft_reindex c) (lim_arrow (LC c) (cosep_cone c)))).
    pose proof (ismonic_pullback (ispullback_limit _ _ PB) (ismonic_cosep_map c)) as m.
    pose proof (saft_meet_below _ _ m) as w. strip_truncations. destruct w as [u _].
    exact (cat_comp u (cone_mor (lim_cone PB) (Some false))).
  Qed.

End Special.
