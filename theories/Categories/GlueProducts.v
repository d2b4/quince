(** Binary products of the glued category over sets. Let [S] have
    binary products [PS] and let [F : S -> Set] preserve them: [F] of a
    product, with [F] of its projections, is a product of sets
    ([PreservesBinProducts]). Then the elements of [F Γ] and [F Δ] pair
    to an element of [F (Γ × Δ)] ([fpair]), and the glued category of
    [Glue] has binary products: the product of [(X, Γ, x)] and
    [(Y, Δ, y)] is [(X × Y, Γ × Δ, fpair (x, y))] ([glue_binproducts]),
    computed pointwise.

    Original, after Fiore, "Semantic analysis of normalisation by
    evaluation for typed lambda calculus", PPDP 2002, author's copy,
    section II.2, page 7: the product [(P × Q, r, A × B)], [r] through
    [⟨ς⟩(A) × ⟨ς⟩(B) ≅ ⟨ς⟩(A × B)], for presheaves and a functor
    preserving limits; here sets, the presheaves on one object, and a
    functor preserving binary products.

    Contents:
    1. Preserved products
    2. The product of two glued objects
    3. Binary products

    Layer: Categories.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Comma BinProduct
  Exponential Glue.

(** * 1. Preserved products *)

(** [F] sends the products of [PS] to products. *)
Definition PreservesBinProducts {S M : PreCategory} (F : Functor S M) (PS : BinProducts S) : Type
  := forall a b : S, IsBinProduct (fmor F (bp_pr1 (PS a b))) (fmor F (bp_pr2 (PS a b))).

Section GlueProducts.

  Context `{Funext} {S : PreCategory} (F : Functor S hset_precategory) (PS : BinProducts S)
    (hF : PreservesBinProducts F PS).

  Local Notation G := (glue_cat F).
  Local Notation pr1S a b := (bp_pr1 (PS a b)).
  Local Notation pr2S a b := (bp_pr2 (PS a b)).

  (** [F (a × b)] as a product of sets. *)
  Definition fbinproduct (a b : S) : BinProduct (F a) (F b)
    := Build_BinProduct _ _ _ (F (prod_ob PS a b)) (fmor F (pr1S a b)) (fmor F (pr2S a b)) (hF a b).

  (** The element of [F (a × b)] of a pair. *)
  Definition fpair (a b : S) : F a * F b -> F (prod_ob PS a b)
    := bp_pair (fbinproduct a b) (c := prod_hset (F a) (F b)) fst snd.

  Lemma fpair_pr1 {a b : S} (u : F a) (v : F b) : fmor F (pr1S a b) (fpair a b (u, v)) = u.
  Proof. exact (ap10 (bp_pair_pr1 (fbinproduct a b) (c := prod_hset (F a) (F b)) fst snd) (u, v)). Qed.

  Lemma fpair_pr2 {a b : S} (u : F a) (v : F b) : fmor F (pr2S a b) (fpair a b (u, v)) = v.
  Proof. exact (ap10 (bp_pair_pr2 (fbinproduct a b) (c := prod_hset (F a) (F b)) fst snd) (u, v)). Qed.

  (** Every element of [F (a × b)] is the pair of its projections. *)
  Lemma fpair_eta {a b : S} (z : F (prod_ob PS a b))
    : fpair a b (fmor F (pr1S a b) z, fmor F (pr2S a b) z) = z.
  Proof.
    refine (ap10 (bp_unique (fbinproduct a b) (c := F (prod_ob PS a b))
                    (fun z => fpair a b (fmor F (pr1S a b) z, fmor F (pr2S a b) z)) idmap _ _) z).
    - apply path_forall. intro w. exact (fpair_pr1 _ _).
    - apply path_forall. intro w. exact (fpair_pr2 _ _).
  Qed.

  (** Two elements of [F (a × b)] with the same projections are equal. *)
  Lemma fpair_ext {a b : S} (z z' : F (prod_ob PS a b))
    : fmor F (pr1S a b) z = fmor F (pr1S a b) z' -> fmor F (pr2S a b) z = fmor F (pr2S a b) z'
      -> z = z'.
  Proof.
    intros e1 e2. exact ((fpair_eta z)^ @ ap011 (fun u v => fpair a b (u, v)) e1 e2 @ fpair_eta z').
  Qed.

  (** [F] of [f × g] acts on pairs componentwise. *)
  Lemma fpair_map {a a' b b' : S} (f : hom a a') (g : hom b b') (u : F a) (v : F b)
    : fmor F (bp_map PS f g) (fpair a b (u, v)) = fpair a' b' (fmor F f u, fmor F g v).
  Proof.
    apply fpair_ext.
    - refine ((ap10 (fmor_comp F _ _) _)^ @ ap (fun w => fmor F w _) (bp_map_pr1 PS f g) @ _).
      exact (ap10 (fmor_comp F _ _) _ @ ap (fmor F f) (fpair_pr1 u v) @ (fpair_pr1 _ _)^).
    - refine ((ap10 (fmor_comp F _ _) _)^ @ ap (fun w => fmor F w _) (bp_map_pr2 PS f g) @ _).
      exact (ap10 (fmor_comp F _ _) _ @ ap (fmor F g) (fpair_pr2 u v) @ (fpair_pr2 _ _)^).
  Qed.

  (** * 2. The product of two glued objects *)

  Definition glue_prod (A B : G) : G
    := (prod_hset A.1 B.1;
        (prod_ob PS A.2.1 B.2.1; fun p => fpair A.2.1 B.2.1 (A.2.2 (fst p), B.2.2 (snd p)))).

  Example glue_prod_pair (A B : G) (p : A.1 * B.1)
    : (glue_prod A B).2.2 p = fpair A.2.1 B.2.1 (A.2.2 (fst p), B.2.2 (snd p)) := idpath.

  Definition glue_pr1 (A B : G) : hom (glue_prod A B) A
    := ((fst, pr1S A.2.1 B.2.1); path_forall _ _ (fun p => (fpair_pr1 _ _)^)).

  Definition glue_pr2 (A B : G) : hom (glue_prod A B) B
    := ((snd, pr2S A.2.1 B.2.1); path_forall _ _ (fun p => (fpair_pr2 _ _)^)).

  (** The pair of two glued morphisms, pointwise on sets. *)
  Definition glue_pair {A B C : G} (f : hom C A) (g : hom C B) : hom C (glue_prod A B).
  Proof.
    refine ((fun c => (fst f.1 c, fst g.1 c), bp_pair (PS A.2.1 B.2.1) (snd f.1) (snd g.1)); _).
    apply path_forall. intro c. symmetry. apply fpair_ext; cbn.
    - exact ((ap10 (fmor_comp F _ _) _)^ @ ap (fun w => fmor F w (C.2.2 c)) (bp_pair_pr1 _ _ _)
               @ (ap10 f.2 c)^ @ (fpair_pr1 _ _)^).
    - exact ((ap10 (fmor_comp F _ _) _)^ @ ap (fun w => fmor F w (C.2.2 c)) (bp_pair_pr2 _ _ _)
               @ (ap10 g.2 c)^ @ (fpair_pr2 _ _)^).
  Defined. (* data: the pairing, whose two components compute *)

  Example glue_pair_set {A B C : G} (f : hom C A) (g : hom C B) (c : C.1)
    : fst (glue_pair f g).1 c = (fst f.1 c, fst g.1 c) := idpath.

  (** * 3. Binary products *)

  Lemma glue_pair_unique {A B C : G} (f : hom C A) (g : hom C B) (h : hom C (glue_prod A B))
    (e1 : cat_comp h (glue_pr1 A B) = f) (e2 : cat_comp h (glue_pr2 A B) = g)
    : glue_pair f g = h.
  Proof.
    destruct e1, e2. apply path_comma_mor. apply path_prod'; cbn.
    - apply path_forall. intro c. reflexivity.
    - symmetry. apply bp_unique; [exact (bp_pair_pr1 _ _ _)^ | exact (bp_pair_pr2 _ _ _)^].
  Qed.

  Lemma isbinproduct_glue (A B : G) : IsBinProduct (glue_pr1 A B) (glue_pr2 A B).
  Proof.
    intros C f g. snapply Build_Contr.
    - refine (glue_pair f g; _). split.
      + apply path_comma_mor. exact (path_prod' idpath (bp_pair_pr1 _ _ _)).
      + apply path_comma_mor. exact (path_prod' idpath (bp_pair_pr2 _ _ _)).
    - intros [h [e1 e2]]. apply path_sigma_hprop. exact (glue_pair_unique f g h e1 e2).
  Defined. (* data: the product, whose pairing [glue_pair] computes *)

  Definition glue_binproducts : BinProducts G
    := fun A B => Build_BinProduct _ _ _ (glue_prod A B) (glue_pr1 A B) (glue_pr2 A B)
                    (isbinproduct_glue A B).

  Example glue_binproducts_pair {A B C : G} (f : hom C A) (g : hom C B)
    : bp_pair (glue_binproducts A B) f g = glue_pair f g := idpath.

End GlueProducts.
