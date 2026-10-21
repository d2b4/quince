(** The fibres of a representable natural transformation are pullbacks
    of presheaves. For [f : Y -> X] on [C], [x] in [X c] and [(D, p, y)]
    with [y] over [x[p]], the condition of [NaturalModel], that
    [u ↦ (u · p, y[u])] is an equivalence at each [d], holds exactly
    when the square of [yD -> Y] (the element [y]), [yp : yD -> yc],
    [x : yc -> X] and [f] is a pullback in the precategory of
    presheaves.

    Original, following Awodey, "Natural models of homotopy type
    theory", arXiv 1406.3219v4, Definition 1 and square (1), page 2,
    where elements are identified with maps from representables by the
    Yoneda lemma. One direction applies the pullback to the
    representable [yd]; the other builds the map into [yD] pointwise by
    pairing.

    Contents:
    1. The square
    2. Pointwise fibres are pullbacks
    3. Pullbacks are pointwise fibres

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, NaturalTransformation,
    FunctorCategory, Equalizer, Presheaf, Yoneda; TypeTheory CwF,
    NaturalModel; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  Equalizer Presheaf Yoneda.
From Quince.TypeTheory Require Import CwF NaturalModel.

Section Pullback.

  Context `{Funext} {C : PreCategory} {Y X : Functor (opposite C) hset_precategory}
    (f : NatTrans Y X) {c D : C} (x : X c) (p : hom D c) (y : Y D)
    (e : f D y = ty_subst X p x).

  Local Notation P := (presheaf_precategory C).

  (** * 1. The square *)

  (** [x ∘ ys = f ∘ y'] for [y'] over [x[s]]. *)
  Lemma yoneda_square {d : C} (s : hom d c) (y' : Y d) (e' : f d y' = ty_subst X s x)
    : cat_comp (A := P) (yoneda_mor C s) (yoneda_inv C X c x)
      = cat_comp (A := P) (yoneda_inv C Y d y') f.
  Proof.
    apply path_nattrans. intro d'. apply path_forall. intro g. exact (repn_over f s y' e' g)^.
  Qed.

  Definition IsFibrePullback : Type
    := IsPullback (C := P) (yoneda_inv C X c x) f (yoneda_mor C p) (yoneda_inv C Y D y).

  (** * 2. Pointwise fibres are pullbacks *)

  Section FromPointwise.

    Context (E : forall d : C, IsEquiv (repn_map f p y e d)) {F : P} (h : hom F (yoneda_obj C c))
      (k : hom F Y) (comm : cat_comp h (yoneda_inv C X c x) = cat_comp k f).

    Definition pb_over {d : C} (z : F d) : f d (k d z) = ty_subst X (h d z) x
      := (ap10 (ap (fun t : NatTrans F X => t d) comm) z)^.

    Definition pb_map_component (d : C) (z : F d) : hom d D
      := fibre_pair p y e E (h d z) (k d z) (pb_over z).

    Lemma pb_map_natural {d d' : C} (g : hom d' d) (z : F d)
      : cat_comp g (pb_map_component d z) = pb_map_component d' (fmor F g z).
    Proof.
      apply fibre_pair_unique.
      - refine (assoc' g _ _ @ ap (cat_comp g) (fibre_proj_pair _ _ _ _ _ _ _) @ _).
        exact (ap10 (nt_natural h g) z)^.
      - refine (ty_subst_comp Y _ _ _ @ ap (ty_subst Y g) (fibre_el_pair _ _ _ _ _ _ _) @ _).
        exact (ap10 (nt_natural k g) z)^.
    Qed.

    Definition pb_map : NatTrans F (yoneda_obj C D).
    Proof.
      snapply (Build_NatTrans _ _ F (yoneda_obj C D) pb_map_component).
      intros d d' g. apply path_forall. intro z. exact (pb_map_natural g z)^.
    Defined. (* data: the map into the fibre, by pairing *)

    Example pb_map_at {d : C} (z : F d)
      : pb_map d z = fibre_pair p y e E (h d z) (k d z) (pb_over z) := idpath.

    Lemma pb_map_proj : cat_comp (A := P) pb_map (yoneda_mor C p) = h.
    Proof.
      apply path_nattrans. intro d. apply path_forall. intro z. exact (fibre_proj_pair _ _ _ _ _ _ _).
    Qed.

    Lemma pb_map_el : cat_comp (A := P) pb_map (yoneda_inv C Y D y) = k.
    Proof.
      apply path_nattrans. intro d. apply path_forall. intro z. exact (fibre_el_pair _ _ _ _ _ _ _).
    Qed.

    Lemma pb_map_unique (u : hom F (yoneda_obj C D)) (h1 : cat_comp (A := P) u (yoneda_mor C p) = h)
      (h2 : cat_comp (A := P) u (yoneda_inv C Y D y) = k)
      : u = pb_map.
    Proof.
      apply path_nattrans. intro d. apply path_forall. intro z. apply fibre_pair_unique.
      - exact (ap10 (ap (fun t : NatTrans F (yoneda_obj C c) => t d) h1) z).
      - exact (ap10 (ap (fun t : NatTrans F Y => t d) h2) z).
    Qed.

  End FromPointwise.

  Theorem fibre_pullback (E : forall d : C, IsEquiv (repn_map f p y e d)) : IsFibrePullback.
  Proof.
    split.
    - exact (yoneda_square p y e).
    - intros F h k comm. snapply Build_Contr.
      + exact (pb_map E h k comm; (pb_map_proj E h k comm, pb_map_el E h k comm)).
      + intros [u [h1 h2]]. apply path_sigma_hprop. exact (pb_map_unique E h k comm u h1 h2)^.
  Qed.

  (** * 3. Pullbacks are pointwise fibres *)

  Section FromPullback.

    Context (pb : IsFibrePullback) (d : C).

    Definition pb_center (w : repn_fiber f x d) : hom (A := P) (yoneda_obj C d) (yoneda_obj C D)
      := (@center _ (snd pb (yoneda_obj C d) (yoneda_mor C w.1) (yoneda_inv C Y d w.2.1)
                       (yoneda_square w.1 w.2.1 w.2.2))).1.

    Definition pb_pair (w : repn_fiber f x d) : hom d D := pb_center w d (cat_id d).

    Lemma pb_pair_map (w : repn_fiber f x d) : repn_map f p y e d (pb_pair w) = w.
    Proof.
      pose (z := @center _ (snd pb (yoneda_obj C d) (yoneda_mor C w.1) (yoneda_inv C Y d w.2.1)
                              (yoneda_square w.1 w.2.1 w.2.2))).
      apply path_repn_fiber; cbn.
      - exact (ap10 (ap (fun t : NatTrans (C := opposite C) _ _ => t d) (fst z.2)) (cat_id d) @ id_left _).
      - exact (ap10 (ap (fun t : NatTrans (C := opposite C) _ _ => t d) (snd z.2)) (cat_id d) @ ty_subst_id Y _).
    Qed.

    Lemma pb_pair_of_map (v : hom d D) : pb_pair (repn_map f p y e d v) = v.
    Proof.
      unfold pb_pair, pb_center.
      set (W := repn_map f p y e d v).
      assert (h1 : cat_comp (A := P) (yoneda_mor C v) (yoneda_mor C p) = yoneda_mor C W.1).
      { apply path_nattrans. intro d'. apply path_forall. intro g. exact (assoc' g v p). }
      assert (h2 : cat_comp (A := P) (yoneda_mor C v) (yoneda_inv C Y D y) = yoneda_inv C Y d W.2.1).
      { apply path_nattrans. intro d'. apply path_forall. intro g. exact (ty_subst_comp Y g v y). }
      refine (_ @ id_left v).
      exact (ap (fun u : NatTrans (C := opposite C) (yoneda_obj C d) (yoneda_obj C D) => u d (cat_id d))
               (ap pr1 (contr (yoneda_mor C v; (h1, h2))))).
    Qed.

  End FromPullback.

  Theorem pullback_fibre (pb : IsFibrePullback) (d : C) : IsEquiv (repn_map f p y e d).
  Proof. exact (isequiv_adjointify _ (pb_pair pb d) (pb_pair_map pb d) (pb_pair_of_map pb d)). Qed.

End Pullback.

(** The fibres of a representability structure, and so of a natural
    model, are pullbacks. *)
Corollary repn_fibre_pullback `{Funext} {C : PreCategory} {Y X : Functor (opposite C) hset_precategory}
  {f : NatTrans Y X} (r : Representability f) (c : C) (x : X c)
  : IsFibrePullback f x (repn_proj r c x) (repn_el r c x).
Proof. exact (fibre_pullback f x _ _ _ (repn_equiv r c x)). Qed.
