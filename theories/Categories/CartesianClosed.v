(** Cartesian closed precategories. Given exponentials of all pairs of
    objects, [b ↦ a ⇒ b] is a functor, sending [g] to the currying of
    [ev · g], and it is right adjoint to [- × a], with unit the
    currying of identities and counit the evaluations. Conversely, a
    right adjoint [G] to [- × a] makes [G b], with the counit at [b], an
    exponential of [b] by [a]. A cartesian closed precategory has a
    terminal object, binary products and exponentials; under Funext,
    sets with the cartesian product and function sets are one.

    Translated from UniMath CategoryTheory.Exponentials
    ([is_exponentiable], [Exponentials], [exp_mor]; Anders Mörtberg,
    Ralph Matthes) and CategoryTheory.Categories.HSET.Structures
    ([exponential_functor], [Exponentials_HSET]; Benedikt Ahrens, Anders
    Mörtberg) into the Coq-HoTT foundation; reproved from the universal
    property of Exponential, the adjunction built from it and back.
    The product here is [- × a], upstream's [constprod_functor2],
    where [is_exponentiable] asks [a × -] for a right adjoint; and
    [Exponentials] asks an exponential of every pair, not a right
    adjoint for every [a].

    Contents:
    1. The exponential functor and the adjunction
    2. Exponentials from a right adjoint
    3. Cartesian closed precategories and sets

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Exponentials; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1207 upstream lines; reproved.

    Provenance: UniMath; module
    UniMath.CategoryTheory.Categories.HSET.Structures; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 636 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Adjunction Terminal
  BinProduct Exponential.

(** Exponentials of all pairs of objects. *)
Definition Exponentials {C : PreCategory} (P : BinProducts C) : Type
  := forall a b : C, Exponential P a b.

(** * 1. The exponential functor and the adjunction *)

Section ExpFunctor.

  Context {C : PreCategory} {P : BinProducts C} (X : Exponentials P) (a : C).

  Definition exp_fmor {b b' : C} (g : hom b b') : hom (exp_ob (X a b)) (exp_ob (X a b'))
    := exp_lam (X a b') (cat_comp (exp_eval (X a b)) g).

  Example exp_fmor_unfold {b b' : C} (g : hom b b')
    : exp_fmor g = exp_lam (X a b') (cat_comp (exp_eval (X a b)) g) := idpath.

  Definition exp_functor : Functor C C.
  Proof.
    snapply (Build_Functor C C (fun b => exp_ob (X a b)) (fun b b' g => exp_fmor g)).
    - intro b. exact (ap (exp_lam _) (id_right _) @ exp_lam_eval _).
    - intros b b' b'' g g'.
      change (exp_lam (X a b'') (cat_comp (exp_eval (X a b)) (cat_comp g g'))
              = cat_comp (exp_fmor g) (exp_lam (X a b'') (cat_comp (exp_eval (X a b')) g'))).
      refine (_ @ (exp_lam_natural _ _ _)^). apply ap.
      refine (assoc _ _ _ @ _ @ assoc' _ _ _).
      exact (ap (fun w => cat_comp w g') (exp_beta (X a b') (cat_comp (exp_eval (X a b)) g))^).
  Defined. (* data: its value is computed with *)

  Definition exp_unit
    : NatTrans (functor_identity C) (functor_compose (prod_functor P a) exp_functor).
  Proof.
    snapply (Build_NatTrans C C (functor_identity C) (functor_compose (prod_functor P a) exp_functor)
               (fun c => exp_lam (X a (prod_ob P c a)) (@cat_id C _ (cat_idm C) (prod_ob P c a)))).
    intros c d f.
    change (cat_comp f (exp_lam (X a (prod_ob P d a)) (cat_id _))
            = cat_comp (exp_lam (X a (prod_ob P c a)) (cat_id _)) (exp_fmor (bp_map P f (cat_id a)))).
    refine (exp_lam_natural _ _ _ @ _ @ (exp_lam_natural _ _ _)^). apply ap.
    refine (id_right _ @ (id_left _)^ @ _ @ assoc' _ _ _).
    exact (ap (fun w => cat_comp w _) (exp_beta (X a (prod_ob P c a)) (cat_id _))^).
  Defined. (* data: its value is computed with *)

  Definition exp_counit
    : NatTrans (functor_compose exp_functor (prod_functor P a)) (functor_identity C)
    := Build_NatTrans C C (functor_compose exp_functor (prod_functor P a)) (functor_identity C)
         (fun b => exp_eval (X a b)) (fun b b' g => exp_beta (X a b') _).

  Definition exp_adjunction : Adjunction (prod_functor P a) exp_functor.
  Proof.
    snapply (Build_Adjunction C C _ _ exp_unit exp_counit).
    - intro c. exact (exp_beta _ _).
    - intro b. change (cat_comp (exp_lam (X a (prod_ob P (exp_ob (X a b)) a)) (cat_id _))
                         (exp_fmor (exp_eval (X a b))) = cat_id _).
      refine (exp_lam_natural _ _ _ @ _ @ exp_lam_eval (X a b)). apply ap.
      exact (assoc _ _ _ @ ap (fun w => cat_comp w _) (exp_beta _ _) @ id_left _).
  Defined. (* data: its value is computed with *)

  Example exp_adjunction_counit (b : C) : adj_counit exp_adjunction b = exp_eval (X a b)
    := idpath.

End ExpFunctor.

(** * 2. Exponentials from a right adjoint *)

Definition exponential_of_adjunction {C : PreCategory} {P : BinProducts C} {a : C}
  {G : Functor C C} (A : Adjunction (prod_functor P a) G) (b : C) : Exponential P a b
  := Build_Exponential P a b (G b) (adj_counit A b)
       (fun c f => @contr_map_isequiv _ _ (adj_left A) (isequiv_inverse (adj_hom_equiv A c b)) f).

Example exponential_of_adjunction_ob {C : PreCategory} {P : BinProducts C} {a : C}
  {G : Functor C C} (A : Adjunction (prod_functor P a) G) (b : C)
  : exp_ob (exponential_of_adjunction A b) = G b := idpath.

(** * 3. Cartesian closed precategories and sets *)

Record CartesianClosed (C : PreCategory) := {
  ccc_terminal : C ;
  ccc_isterminal : IsTerminal ccc_terminal ;
  ccc_prods : BinProducts C ;
  ccc_exps : Exponentials ccc_prods }.

Section Sets.

  Context `{Funext}.

  Lemma bp_map_hset {A A' B B' : HSet} (f : A -> A') (g : B -> B')
    : bp_map binproducts_hset (a := A) (b := B) f g = fun x => (f (fst x), g (snd x)).
  Proof.
    apply (bp_unique (binproduct_hset A' B')).
    - exact (bp_map_pr1 binproducts_hset (a := A) (b := B) f g).
    - exact (bp_map_pr2 binproducts_hset (a := A) (b := B) f g).
  Qed.

  Definition fun_hset (A B : HSet) : HSet := Build_HSet (A -> B).

  Definition eval_hset (A B : HSet) : (A -> B) * A -> B := fun p => fst p (snd p).

  Example eval_hset_pair (A B : HSet) (h : A -> B) (x : A) : eval_hset A B (h, x) = h x := idpath.

  Lemma isexponential_hset (A B : HSet)
    : IsExponential binproducts_hset (a := A) (b := B) (e := fun_hset A B) (eval_hset A B).
  Proof.
    intros c f.
    refine (contr_equiv' {h : c -> A -> B & equiv_uncurry c A B h = f} _).
    refine (equiv_functor_sigma_id (fun h => equiv_concat_l _ f)).
    exact (ap (fun w => @cat_comp hset_precategory _ _ _ _ _ w (eval_hset A B))
              (bp_map_hset (B := A) h (cat_id A))).
  Defined. (* data: the exponential, whose transpose exp_lam_hset reduces *)

  Definition exponential_hset (A B : HSet) : Exponential binproducts_hset A B
    := Build_Exponential binproducts_hset A B (fun_hset A B) (eval_hset A B) (isexponential_hset A B).

  Example exp_lam_hset (A B c : HSet) (f : c * A -> B) (x : c) (y : A)
    : exp_lam (exponential_hset A B) (c := c) f x y = f (x, y) := idpath.

  Definition cartesian_closed_hset : CartesianClosed hset_precategory
    := Build_CartesianClosed hset_precategory unit_hset isterminal_unit binproducts_hset exponential_hset.

End Sets.
