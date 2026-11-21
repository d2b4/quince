(** Exponential objects. Over a choice of binary products, morphisms
    [f : a -> a'] and [g : b -> b'] give [f × g] on the products, with
    [⟨f, g⟩ · (h × k) = ⟨f · h, g · k⟩], and [c ↦ c × a] is a functor.
    An exponential of [b] by [a] is an object [e] with an evaluation
    [e × a -> b] through which every [f : c × a -> b] factors as
    [(h × 1) · ev] for a unique [h : c -> e].
    The factor is the currying [λ f]; it satisfies the beta and eta laws
    and [g · λ f = λ ((g × 1) · f)], [λ ev] is the identity, being an
    exponential is a proposition under Funext, and two exponentials of
    the same objects are isomorphic. The binary products of sets, the
    choice every file over sets uses, are [binproducts_hset].

    Translated from UniMath CategoryTheory.Exponentials ([exp], and
    the forms with the exponent on the right of the product, [c × a],
    as here: [exp_eval_alt], [exp_lam_alt], [exp_beta_alt],
    [exp_eta_alt], [exp_lam_natural_alt]; upstream's [exp_eval],
    [exp_lam], [exp_beta], [exp_eta], [exp_lam_natural] take [a × c];
    Anders Mörtberg, Ralph Matthes) and CategoryTheory.Limits.BinProducts
    ([BinProductOfArrows], [BinProductOfArrows_comp],
    [BinProductOfArrows_id], [postcompWithBinProductArrow]) into the
    Coq-HoTT foundation; reproved with the exponential given by its
    universal property rather than as a left adjoint, the adjunction
    following in CartesianClosed.

    Contents:
    1. The product of morphisms and the product functor
    2. Exponentials and currying
    3. Uniqueness up to isomorphism

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Exponentials; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1207 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Iso Functor BinProduct.

(** A choice of binary products of all pairs of objects. *)
Definition BinProducts (C : PreCategory) : Type := forall a b : C, BinProduct a b.

(** The binary products of sets, the cartesian products. *)
Section Sets.

  Context `{Funext}.

  Definition binproducts_hset : BinProducts hset_precategory := binproduct_hset.

  Example binproducts_hset_ob (A B : HSet) : bp_ob (binproducts_hset A B) = prod_hset A B
    := idpath.

End Sets.

Section Exponentials.

  Context {C : PreCategory} (P : BinProducts C).

  (** * 1. The product of morphisms and the product functor *)

  Definition prod_ob (a b : C) : C := bp_ob (P a b).

  Example prod_ob_unfold (a b : C) : prod_ob a b = bp_ob (P a b) := idpath.

  Definition bp_map {a a' b b' : C} (f : hom a a') (g : hom b b')
    : hom (prod_ob a b) (prod_ob a' b')
    := bp_pair (P a' b') (cat_comp (bp_pr1 (P a b)) f) (cat_comp (bp_pr2 (P a b)) g).

  Example bp_map_unfold {a a' b b' : C} (f : hom a a') (g : hom b b')
    : bp_map f g = bp_pair (P a' b') (cat_comp (bp_pr1 (P a b)) f) (cat_comp (bp_pr2 (P a b)) g)
    := idpath.

  Lemma bp_map_pr1 {a a' b b' : C} (f : hom a a') (g : hom b b')
    : cat_comp (bp_map f g) (bp_pr1 (P a' b')) = cat_comp (bp_pr1 (P a b)) f.
  Proof. exact (bp_pair_pr1 _ _ _). Qed.

  Lemma bp_map_pr2 {a a' b b' : C} (f : hom a a') (g : hom b b')
    : cat_comp (bp_map f g) (bp_pr2 (P a' b')) = cat_comp (bp_pr2 (P a b)) g.
  Proof. exact (bp_pair_pr2 _ _ _). Qed.

  Lemma bp_map_id (a b : C) : bp_map (cat_id a) (cat_id b) = cat_id (prod_ob a b).
  Proof.
    apply (bp_unique (P a b)).
    - exact (bp_map_pr1 _ _ @ id_right _ @ (id_left _)^).
    - exact (bp_map_pr2 _ _ @ id_right _ @ (id_left _)^).
  Qed.

  Lemma bp_map_comp {a a' a'' b b' b'' : C} (f : hom a a') (f' : hom a' a'')
    (g : hom b b') (g' : hom b' b'')
    : bp_map (cat_comp f f') (cat_comp g g') = cat_comp (bp_map f g) (bp_map f' g').
  Proof.
    apply (bp_unique (P a'' b'')).
    - exact (bp_map_pr1 _ _ @ assoc _ _ _ @ ap (fun w => cat_comp w f') (bp_map_pr1 f g)^
             @ assoc' _ _ _ @ ap (cat_comp _) (bp_map_pr1 f' g')^ @ assoc _ _ _).
    - exact (bp_map_pr2 _ _ @ assoc _ _ _ @ ap (fun w => cat_comp w g') (bp_map_pr2 f g)^
             @ assoc' _ _ _ @ ap (cat_comp _) (bp_map_pr2 f' g')^ @ assoc _ _ _).
  Qed.

  (** [⟨f, g⟩ · (h × k) = ⟨f · h, g · k⟩]; UniMath's [postcompWithBinProductArrow]. *)
  Lemma bp_pair_bp_map {a a' b b' c : C} (f : hom c a) (g : hom c b) (h : hom a a') (k : hom b b')
    : cat_comp (bp_pair (P a b) f g) (bp_map h k) = bp_pair (P a' b') (cat_comp f h) (cat_comp g k).
  Proof.
    apply bp_unique.
    - refine (assoc' _ _ _ @ ap (cat_comp _) (bp_map_pr1 h k) @ _ @ (bp_pair_pr1 _ _ _)^).
      exact (assoc _ _ _ @ ap (fun w => cat_comp w h) (bp_pair_pr1 _ f g)).
    - refine (assoc' _ _ _ @ ap (cat_comp _) (bp_map_pr2 h k) @ _ @ (bp_pair_pr2 _ _ _)^).
      exact (assoc _ _ _ @ ap (fun w => cat_comp w k) (bp_pair_pr2 _ f g)).
  Qed.

  (** The functor [c ↦ c × a]. *)
  Definition prod_functor (a : C) : Functor C C
    := Build_Functor C C (fun c => prod_ob c a) (fun c d f => bp_map f (cat_id a))
         (fun c => bp_map_id c a)
         (fun c d e f g => ap (bp_map (cat_comp f g)) (id_left (cat_id a))^
                           @ bp_map_comp f g (cat_id a) (cat_id a)).

  Example prod_functor_fmor (a c d : C) (f : hom c d)
    : fmor (prod_functor a) f = bp_map f (cat_id a) := idpath.

  (** * 2. Exponentials and currying *)

  Definition IsExponential {a b e : C} (ev : hom (prod_ob e a) b) : Type
    := forall (c : C) (f : hom (prod_ob c a) b),
       Contr {h : hom c e & cat_comp (bp_map h (cat_id a)) ev = f}.

  Global Instance ishprop_isexponential `{Funext} {a b e : C} (ev : hom (prod_ob e a) b)
    : IsHProp (IsExponential ev).
  Proof. unfold IsExponential. exact _. Qed.

  Record Exponential (a b : C) := {
    exp_ob : C ;
    exp_eval : hom (prod_ob exp_ob a) b ;
    exp_is : IsExponential exp_eval }.

  Section Currying.

    Context {a b : C} (E : Exponential a b).

    Definition exp_lam {c : C} (f : hom (prod_ob c a) b) : hom c (exp_ob _ _ E)
      := (@center _ (exp_is _ _ E c f)).1.

    Example exp_lam_unfold {c : C} (f : hom (prod_ob c a) b)
      : exp_lam f = (@center _ (exp_is _ _ E c f)).1 := idpath.

    Lemma exp_beta {c : C} (f : hom (prod_ob c a) b)
      : cat_comp (bp_map (exp_lam f) (cat_id a)) (exp_eval _ _ E) = f.
    Proof. exact (@center _ (exp_is _ _ E c f)).2. Qed.

    Lemma exp_unique {c : C} (h : hom c (exp_ob _ _ E)) (f : hom (prod_ob c a) b)
      : cat_comp (bp_map h (cat_id a)) (exp_eval _ _ E) = f -> h = exp_lam f.
    Proof. intro e. exact (ap pr1 (@path_contr _ (exp_is _ _ E c f) (h; e) _)). Qed.

    Lemma exp_eta {c : C} (h : hom c (exp_ob _ _ E))
      : exp_lam (cat_comp (bp_map h (cat_id a)) (exp_eval _ _ E)) = h.
    Proof. exact (exp_unique h _ idpath)^. Qed.

    Lemma exp_lam_eval : exp_lam (exp_eval _ _ E) = cat_id (exp_ob _ _ E).
    Proof.
      symmetry. apply exp_unique.
      exact (ap (fun w => cat_comp w _) (bp_map_id _ a) @ id_left _).
    Qed.

    Lemma exp_lam_natural {c d : C} (g : hom d c) (f : hom (prod_ob c a) b)
      : cat_comp g (exp_lam f) = exp_lam (cat_comp (bp_map g (cat_id a)) f).
    Proof.
      apply exp_unique.
      refine (ap (fun w => cat_comp w _) (ap (bp_map _) (id_left (cat_id a))^
                                          @ bp_map_comp g (exp_lam f) _ _) @ _).
      exact (assoc' _ _ _ @ ap (cat_comp _) (exp_beta f)).
    Qed.

  End Currying.

  (** * 3. Uniqueness up to isomorphism *)

  Definition iso_exponential {a b : C} (E F : Exponential a b)
    : Iso (exp_ob _ _ E) (exp_ob _ _ F).
  Proof.
    refine (Build_Iso C _ _ (exp_lam F (exp_eval _ _ E))
              (Build_IsIso C _ _ _ (exp_lam E (exp_eval _ _ F)) _ _)).
    - exact (exp_lam_natural E _ _ @ ap (exp_lam E) (exp_beta F _) @ exp_lam_eval E).
    - exact (exp_lam_natural F _ _ @ ap (exp_lam F) (exp_beta E _) @ exp_lam_eval F).
  Defined. (* data: its value is computed with *)

  Example iso_exponential_mor {a b : C} (E F : Exponential a b)
    : iso_mor (iso_exponential E F) = exp_lam F (exp_eval _ _ E) := idpath.

End Exponentials.

Arguments exp_ob {C P a b} _.
Arguments exp_eval {C P a b} _.
Arguments exp_is {C P a b} _.
Arguments exp_lam {C P a b} E {c} f.
Arguments exp_beta {C P a b} E {c} f.
Arguments exp_unique {C P a b} E {c} h f _.
Arguments exp_eta {C P a b} E {c} h.
Arguments exp_lam_eval {C P a b} E.
Arguments exp_lam_natural {C P a b} E {c d} g f.
