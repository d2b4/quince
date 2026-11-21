(** Exponentials from power objects: a topos is cartesian closed. For
    objects [a] and [c], a morphism [R : x -> P (a × c)] is a relation,
    and its slice at [y : a] is [{w | (y, w) ∈ R}] in [P c]
    ([rel_slice]); a relation is determined by its slices
    ([rel_slice_inj]). The relations whose every slice is a singleton
    are the pullback of the name of the top predicate along
    [single_valued : P (a × c) -> P a]; this pullback is the exponential
    [c^a] ([topos_exp_ob]). Its evaluation sends [(R, y)] to the element
    of the slice, the factor of the slice map through the monic [{·}_c]
    ([topos_eval]). The lift of [f : x × a -> c] is the pullback lift of
    the graph of [f] ([exp_lift]); it is unique because a relation is
    determined by its slices ([topos_isexponential]). Hence every
    topos is cartesian closed ([topos_cartesian_closed]).

    Adapted from UniMath CategoryTheory.ElementaryTopos, lines 252-557
    ([v], [u], [name_true], [G0], [ev], [h], [g], [universality],
    [Exponentials_from_Topos]; the file names no author), into the
    Coq-HoTT foundation. UniMath works in a topos and gives the
    exponential as a coreflection; here the terminal object, products,
    classifier, power objects and pullbacks are assumed, and the
    universal property is the contractible lift of
    [Categories/Exponential]. The products are oriented as in
    [Categories/Exponential], with the exponential and the power object
    on the left, so relations are
    subobjects of [a × c] rather than [c × b]. UniMath proves
    uniqueness by transposing across its power-object isomorphisms;
    here it is [rel_slice_inj], from the injectivity of transposition
    and the inverse of the associator of [Categories/CartesianMonoidal].

    Contents:
    1. Slices of relations
    2. The exponential and its evaluation
    3. The universal property
    4. Toposes are cartesian closed
    5. Examples

    Layer: Logic.

    Provenance: UniMath; module UniMath.CategoryTheory.ElementaryTopos (lines
    252-557: `v`, `u`, `name_true`, `G0`, `ev`, `h`, `g`, `universality`,
    `Exponentials_from_Topos`); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 557 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Terminal Exponential
  CartesianClosed Monoidal CartesianMonoidal.
From Quince.Logic Require Import Subobject SubobjectClassifier PowerObject ElementaryTopos
  SingletonMap.

Section Exponentials.

  Context {C : PreCategory} {z : C} {tz : IsTerminal z} {P : BinProducts C}
    {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O) (PB : Pullbacks C).

  Local Notation bang a := (@center _ (tz a)).
  Local Notation tru := (sc_true O).
  Local Notation M := (cartesian_monoidal P z tz).

  (** * 1. Slices of relations *)

  (** UniMath's [v]: [(R, y) ↦ {w | (y, w) ∈ R}]. *)
  Definition rel_slice (a c : C) : hom (prod_ob P (cp_ob Pw (prod_ob P a c)) a) (cp_ob Pw c)
    := cp_lam Pw (cat_comp (cart_associator P _ a c) (cp_mem Pw (prod_ob P a c))).

  Lemma rel_slice_natural {x a c : C} (R : hom x (cp_ob Pw (prod_ob P a c)))
    : cat_comp (bp_map P R (cat_id a)) (rel_slice a c)
      = cp_lam Pw (cat_comp (cart_associator P x a c)
                     (cat_comp (bp_map P R (cat_id _)) (cp_mem Pw (prod_ob P a c)))).
  Proof.
    unfold rel_slice. refine (cp_lam_natural Pw _ _ @ ap (cp_lam Pw) _).
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (associator_nat_r M a c R)^ @ assoc' _ _ _).
  Qed.

  (** A relation is determined by its slices. *)
  Lemma rel_slice_inj {x a c : C} (R R' : hom x (cp_ob Pw (prod_ob P a c)))
    : cat_comp (bp_map P R (cat_id a)) (rel_slice a c)
      = cat_comp (bp_map P R' (cat_id a)) (rel_slice a c) -> R = R'.
  Proof.
    intro e. rewrite !rel_slice_natural in e. apply (cp_lam_inj Pw) in e.
    refine (cp_unique Pw R _ idpath @ ap (cp_lam Pw) _ @ (cp_unique Pw R' _ idpath)^).
    refine ((id_left _)^ @ ap (fun w => cat_comp w _) (associator_retr M x a c)^ @ _).
    refine (assoc' _ _ _ @ ap (cat_comp _) e @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) (associator_retr M x a c) @ id_left _).
  Qed.

  (** UniMath's [u]: [R ↦ {y | the slice of R at y is a singleton}]. *)
  Definition single_valued (a c : C) : hom (cp_ob Pw (prod_ob P a c)) (cp_ob Pw a)
    := cp_lam Pw (cat_comp (rel_slice a c) (singleton_pred Pw c)).

  Lemma single_valued_natural {x a c : C} (R : hom x (cp_ob Pw (prod_ob P a c)))
    : cat_comp R (single_valued a c)
      = cp_lam Pw (cat_comp (cat_comp (bp_map P R (cat_id a)) (rel_slice a c))
                     (singleton_pred Pw c)).
  Proof. exact (cp_lam_natural Pw _ _ @ ap (cp_lam Pw) (assoc _ _ _)). Qed.

  (** UniMath's [name_true]: the name of the top predicate. *)
  Definition name_true (a : C) : hom z (cp_ob Pw a) := cp_name Pw (cat_comp (bang a) tru).

  Lemma bang_name_true (x a : C)
    : cat_comp (bang x) (name_true a) = cp_lam Pw (cat_comp (bang (prod_ob P x a)) tru).
  Proof.
    unfold name_true, cp_name. refine (cp_lam_natural Pw _ _ @ ap (cp_lam Pw) _).
    exact (assoc _ _ _ @ assoc _ _ _ @ ap (fun w => cat_comp w tru) (bang_unique (tz := tz) _ _)).
  Qed.

  (** * 2. The exponential and its evaluation *)

  (** UniMath's [G0]: the single-valued relations, the pullback of
      [name_true] along [single_valued]. *)
  Definition exp_pb (a c : C) : PullbackOf (single_valued a c) (name_true a)
    := PB _ _ _ (single_valued a c) (name_true a).

  Definition topos_exp_ob (a c : C) : C := pb_ob (exp_pb a c).

  Definition exp_graph (a c : C) : hom (topos_exp_ob a c) (cp_ob Pw (prod_ob P a c))
    := pb_pr1 (exp_pb a c).

  (** UniMath's [ev_aux]. *)
  Lemma exp_graph_single (a c : C)
    : cat_comp (cat_comp (bp_map P (exp_graph a c) (cat_id a)) (rel_slice a c))
        (singleton_pred Pw c)
      = cat_comp (bang _) tru.
  Proof.
    apply (cp_lam_inj Pw).
    refine ((single_valued_natural _)^ @ pb_square (exp_pb a c) @ _ @ bang_name_true _ a).
    exact (ap (fun w => cat_comp w _) (bang_unique (tz := tz) _ _)).
  Qed.

  (** UniMath's [ev]: each slice of a single-valued relation is a
      singleton, so the slice map factors through [{·}_c]. *)
  Definition topos_eval (a c : C) : hom (prod_ob P (topos_exp_ob a c) a) c
    := (sc_char_factor O (singleton_sub Pw c) _ (exp_graph_single a c)).1.

  (** UniMath's [ev_tri]. *)
  Lemma topos_eval_singleton (a c : C)
    : cat_comp (topos_eval a c) (cp_singleton Pw c)
      = cat_comp (bp_map P (exp_graph a c) (cat_id a)) (rel_slice a c).
  Proof. exact (sc_char_factor O (singleton_sub Pw c) _ (exp_graph_single a c)).2. Qed.

  (** * 3. The universal property *)

  Section Lift.

    Context {a c x : C} (f : hom (prod_ob P x a) c).

    (** UniMath's [h]: the graph of [f], [(x, (y, w)) ↦ δ (f (x, y), w)]. *)
    Definition graph_rel : hom x (cp_ob Pw (prod_ob P a c))
      := cp_lam Pw (cat_comp (cart_associator_inv P x a c)
                      (cat_comp (bp_map P f (cat_id c)) (kronecker_delta (P := P) (O := O) c))).

    (** UniMath's [h_sq]. *)
    Lemma graph_rel_slice
      : cat_comp (bp_map P graph_rel (cat_id a)) (rel_slice a c) = cat_comp f (cp_singleton Pw c).
    Proof.
      refine (rel_slice_natural _ @ ap (cp_lam Pw) _ @ (cp_lam_natural Pw _ _)^).
      refine (ap (cat_comp _) (cp_beta Pw _) @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w _) (associator_sect M x a c) @ id_left _).
    Qed.

    (** UniMath's [g_aux]. *)
    Lemma graph_rel_single
      : cat_comp graph_rel (single_valued a c) = cat_comp (bang x) (name_true a).
    Proof.
      refine (single_valued_natural _ @ _ @ (bang_name_true x a)^).
      refine (ap (fun w => cp_lam Pw (cat_comp w _)) graph_rel_slice @ ap (cp_lam Pw) _).
      refine ((assoc _ _ _)^ @ ap (cat_comp f) (singleton_pred_singleton Pw c) @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w tru) (bang_unique (tz := tz) _ _)).
    Qed.

    (** UniMath's [g]. *)
    Definition exp_lift : hom x (topos_exp_ob a c)
      := pb_lift (exp_pb a c) graph_rel (bang x) graph_rel_single.

    (** UniMath's [g_tri]. *)
    Lemma exp_lift_beta : cat_comp (bp_map P exp_lift (cat_id a)) (topos_eval a c) = f.
    Proof.
      apply (cp_singleton_monic Pw c).
      refine ((assoc _ _ _)^ @ ap (cat_comp _) (topos_eval_singleton a c) @ assoc _ _ _ @ _
              @ graph_rel_slice).
      refine (ap (fun w => cat_comp w _) _).
      refine ((bp_map_comp P _ _ _ _)^ @ ap011 (bp_map P) (pb_lift_pr1 _ _ _ _) (id_left _)).
    Qed.

    Lemma exp_lift_unique (g : hom x (topos_exp_ob a c))
      : cat_comp (bp_map P g (cat_id a)) (topos_eval a c) = f -> g = exp_lift.
    Proof.
      intro e. apply (pb_hom_unique (exp_pb a c)); [| exact (bang_unique (tz := tz) _ _)].
      refine (_ @ (pb_lift_pr1 _ _ _ _)^). apply rel_slice_inj.
      refine (ap (fun w => cat_comp w _)
                (ap (bp_map P (cat_comp g _)) (id_left _)^ @ bp_map_comp P _ _ _ _) @ _).
      refine (assoc' _ _ _ @ ap (cat_comp _) (topos_eval_singleton a c)^ @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w _) e @ graph_rel_slice^).
    Qed.

  End Lift.

  Theorem topos_isexponential (a c : C) : IsExponential P (topos_eval a c).
  Proof.
    intros x f. apply (Build_Contr _ (exp_lift f; exp_lift_beta f)).
    intros [g e]. apply path_sigma_hprop. exact (exp_lift_unique f g e)^.
  Qed.

  Definition topos_exponential (a c : C) : Exponential P a c
    := Build_Exponential P a c (topos_exp_ob a c) (topos_eval a c) (topos_isexponential a c).

  Definition classifier_exponentials : Exponentials P := topos_exponential.

End Exponentials.

(** * 4. Toposes are cartesian closed *)

(** UniMath's [Exponentials_from_Topos]. *)
Definition topos_exponentials {C : PreCategory} (E : Topos C) : Exponentials (topos_prods E)
  := classifier_exponentials (topos_powers E) (topos_pullbacks E).

Definition topos_cartesian_closed {C : PreCategory} (E : Topos C) : CartesianClosed C
  := Build_CartesianClosed C _ (topos_isterminal E) (topos_prods E) (topos_exponentials E).

(** * 5. Examples *)

Example rel_slice_unfold {C : PreCategory} {z : C} {tz : IsTerminal z} {P : BinProducts C}
  {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O) (a c : C)
  : rel_slice Pw a c = cp_lam Pw (cat_comp (cart_associator P _ a c) (cp_mem Pw (prod_ob P a c)))
  := idpath.

Example single_valued_unfold {C : PreCategory} {z : C} {tz : IsTerminal z} {P : BinProducts C}
  {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O) (a c : C)
  : single_valued Pw a c = cp_lam Pw (cat_comp (rel_slice Pw a c) (singleton_pred Pw c))
  := idpath.

Example graph_rel_unfold {C : PreCategory} {z : C} {tz : IsTerminal z} {P : BinProducts C}
  {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O) {a c x : C}
  (f : hom (prod_ob P x a) c)
  : graph_rel Pw f
    = cp_lam Pw (cat_comp (cart_associator_inv P x a c)
                   (cat_comp (bp_map P f (cat_id c)) (kronecker_delta (P := P) (O := O) c)))
  := idpath.

Example exp_lift_unfold {C : PreCategory} {z : C} {tz : IsTerminal z} {P : BinProducts C}
  {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O) (PB : Pullbacks C) {a c x : C}
  (f : hom (prod_ob P x a) c)
  : exp_lift Pw PB f = pb_lift (exp_pb Pw PB a c) (graph_rel Pw f) (@center _ (tz x))
                         (graph_rel_single Pw f)
  := idpath.

Example topos_eval_unfold {C : PreCategory} {z : C} {tz : IsTerminal z} {P : BinProducts C}
  {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O) (PB : Pullbacks C) (a c : C)
  : topos_eval Pw PB a c
    = (sc_char_factor O (singleton_sub Pw c) _ (exp_graph_single Pw PB a c)).1
  := idpath.

Example topos_cartesian_closed_exp_ob {C : PreCategory} (E : Topos C) (a c : C)
  : exp_ob (ccc_exps C (topos_cartesian_closed E) a c)
    = pb_ob (topos_pullbacks E _ _ _ (single_valued (topos_powers E) a c)
               (name_true (topos_powers E) a))
  := idpath.

(** In sets, the name of the top predicate on [b] is the predicate
    constantly [true]. *)
Example hset_name_true `{Univalence} `{PropResizing} (b : HSet) (y : b)
  : name_true (topos_powers hset_topos) b tt y = sc_true (topos_classifier hset_topos) tt
  := idpath.
