(** Binary products and coproducts. Projections [p1 : p -> a] and
    [p2 : p -> b] make [p] a product when, for every pair of morphisms
    into [a] and [b], the morphisms into [p] composing to them form a
    contractible type; injections make a coproduct dually. Both are
    propositions under Funext. A product determines its pairing, which
    commutes with precomposition, any two products of the same objects are isomorphic, an object
    isomorphic to a product is one ([isbinproduct_iso], original), and
    in the precategory of sets the cartesian product and the sum are a
    product and a coproduct.

    Translated from UniMath CategoryTheory.Limits.BinProducts
    ([isBinProduct], [BinProduct], [BinProductArrow],
    [precompWithBinProductArrow]; Benedikt Ahrens,
    Ralph Matthes, Anders Mörtberg, Tomi Pannila, Langston Barrett),
    CategoryTheory.Limits.BinCoproducts ([isBinCoproduct]; the same
    authors and Kobe Wullaert) and CategoryTheory.Categories.HSET.Limits,
    Colimits (the products and coproducts of sets) into the Coq-HoTT
    foundation; records with named projections in place of sigma
    types, the universal properties the kernel's [Contr].

    Contents:
    1. Binary products
    2. Uniqueness up to isomorphism
    3. Binary coproducts
    4. Sets

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Limits.BinProducts,
    BinCoproducts, Categories.HSET.Limits, Colimits (products and sums of
    sets); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 4324 upstream
    lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Iso.

(** * 1. Binary products *)

Definition IsBinProduct {C : PreCategory} {a b p : C} (p1 : hom p a) (p2 : hom p b) : Type
  := forall (c : C) (f : hom c a) (g : hom c b),
     Contr {h : hom c p & prod (cat_comp h p1 = f) (cat_comp h p2 = g)}.

Global Instance ishprop_isbinproduct `{Funext} {C : PreCategory} {a b p : C}
  (p1 : hom p a) (p2 : hom p b) : IsHProp (IsBinProduct p1 p2).
Proof. unfold IsBinProduct. exact _. Qed.

Record BinProduct {C : PreCategory} (a b : C) := {
  bp_ob : C ;
  bp_pr1 : hom bp_ob a ;
  bp_pr2 : hom bp_ob b ;
  bp_is : IsBinProduct bp_pr1 bp_pr2 }.

Arguments bp_ob {C a b} _.
Arguments bp_pr1 {C a b} _.
Arguments bp_pr2 {C a b} _.
Arguments bp_is {C a b} _.

Section Pairing.

  Context {C : PreCategory} {a b : C} (P : BinProduct a b).

  Definition bp_pair {c : C} (f : hom c a) (g : hom c b) : hom c (bp_ob P)
    := (@center _ (bp_is P c f g)).1.

  Lemma bp_pair_pr1 {c : C} (f : hom c a) (g : hom c b) : cat_comp (bp_pair f g) (bp_pr1 P) = f.
  Proof. exact (fst (@center _ (bp_is P c f g)).2). Qed.

  Lemma bp_pair_pr2 {c : C} (f : hom c a) (g : hom c b) : cat_comp (bp_pair f g) (bp_pr2 P) = g.
  Proof. exact (snd (@center _ (bp_is P c f g)).2). Qed.

  (** Morphisms into a product agreeing after both projections agree. *)
  Lemma bp_unique {c : C} (h h' : hom c (bp_ob P))
    : cat_comp h (bp_pr1 P) = cat_comp h' (bp_pr1 P)
      -> cat_comp h (bp_pr2 P) = cat_comp h' (bp_pr2 P) -> h = h'.
  Proof.
    intros e1 e2.
    exact (ap pr1 (@path_contr _ (bp_is P c _ _) (h; (e1, e2)) (h'; (idpath, idpath)))).
  Qed.

  (** [h · ⟨f, g⟩ = ⟨h · f, h · g⟩]; UniMath's [precompWithBinProductArrow]. *)
  Lemma bp_pair_precomp {c d : C} (h : hom d c) (f : hom c a) (g : hom c b)
    : cat_comp h (bp_pair f g) = bp_pair (cat_comp h f) (cat_comp h g).
  Proof.
    apply bp_unique.
    - exact (assoc' _ _ _ @ ap (cat_comp h) (bp_pair_pr1 f g) @ (bp_pair_pr1 _ _)^).
    - exact (assoc' _ _ _ @ ap (cat_comp h) (bp_pair_pr2 f g) @ (bp_pair_pr2 _ _)^).
  Qed.

End Pairing.

(** * 2. Uniqueness up to isomorphism *)

(** An object isomorphic to a product is a product, with the
    projections composed with the isomorphism. *)
Lemma isbinproduct_iso {C : PreCategory} {a b p q : C} {p1 : hom p a} {p2 : hom p b}
  (hp : IsBinProduct p1 p2) (i : hom q p) (hi : IsIso i)
  : IsBinProduct (cat_comp i p1) (cat_comp i p2).
Proof.
  intros c f g.
  pose (j := iso_inv hi).
  (* [k · i] is a cone over [p] whenever [k] is one over [q]. *)
  pose (cone := fun (k : hom c q) (e1 : cat_comp k (cat_comp i p1) = f)
                  (e2 : cat_comp k (cat_comp i p2) = g)
                => (cat_comp k i; (assoc' _ _ _ @ e1, assoc' _ _ _ @ e2))
                   : {h : hom c p & prod (cat_comp h p1 = f) (cat_comp h p2 = g)}).
  (* [h · j · i = h]. *)
  assert (ji : forall h : hom c p, cat_comp (cat_comp h j) i = h).
  { intro h. exact (assoc' _ _ _ @ ap (cat_comp h) (iso_retr hi) @ id_right h). }
  pose (h := @center _ (hp c f g)).
  snapply Build_Contr.
  - exists (cat_comp h.1 j). split.
    + exact (assoc _ _ _ @ ap (fun w => cat_comp w p1) (ji h.1) @ fst h.2).
    + exact (assoc _ _ _ @ ap (fun w => cat_comp w p2) (ji h.1) @ snd h.2).
  - intros [k [e1 e2]].
    apply path_sigma_hprop. cbn.
    refine (ap (fun w => cat_comp w j) (ap pr1 (contr (cone k e1 e2))) @ _).
    exact (assoc' _ _ _ @ ap (cat_comp k) (iso_sect hi) @ id_right k).
Qed.

Definition iso_binproduct {C : PreCategory} {a b : C} (P Q : BinProduct a b)
  : Iso (bp_ob P) (bp_ob Q).
Proof.
  refine (Build_Iso C _ _ (bp_pair Q (bp_pr1 P) (bp_pr2 P))
            (Build_IsIso C _ _ _ (bp_pair P (bp_pr1 Q) (bp_pr2 Q)) _ _)).
  - apply (bp_unique P).
    + refine (assoc' _ _ _ @ ap (cat_comp _) (bp_pair_pr1 P _ _) @ bp_pair_pr1 Q _ _ @ _).
      exact (id_left _)^.
    + refine (assoc' _ _ _ @ ap (cat_comp _) (bp_pair_pr2 P _ _) @ bp_pair_pr2 Q _ _ @ _).
      exact (id_left _)^.
  - apply (bp_unique Q).
    + refine (assoc' _ _ _ @ ap (cat_comp _) (bp_pair_pr1 Q _ _) @ bp_pair_pr1 P _ _ @ _).
      exact (id_left _)^.
    + refine (assoc' _ _ _ @ ap (cat_comp _) (bp_pair_pr2 Q _ _) @ bp_pair_pr2 P _ _ @ _).
      exact (id_left _)^.
Defined. (* data: its value is computed with *)

(** * 3. Binary coproducts *)

Definition IsBinCoproduct {C : PreCategory} {a b q : C} (i1 : hom a q) (i2 : hom b q) : Type
  := forall (c : C) (f : hom a c) (g : hom b c),
     Contr {h : hom q c & prod (cat_comp i1 h = f) (cat_comp i2 h = g)}.

Global Instance ishprop_isbincoproduct `{Funext} {C : PreCategory} {a b q : C}
  (i1 : hom a q) (i2 : hom b q) : IsHProp (IsBinCoproduct i1 i2).
Proof. unfold IsBinCoproduct. exact _. Qed.

Record BinCoproduct {C : PreCategory} (a b : C) := {
  bc_ob : C ;
  bc_in1 : hom a bc_ob ;
  bc_in2 : hom b bc_ob ;
  bc_is : IsBinCoproduct bc_in1 bc_in2 }.

(** * 4. Sets *)

Section Sets.

  Context `{Funext}.

  Definition prod_hset (A B : HSet) : HSet := Build_HSet (A * B).
  Definition sum_hset (A B : HSet) : HSet := Build_HSet (A + B).

  Lemma isbinproduct_hset (A B : HSet)
    : IsBinProduct (C := hset_precategory) (p := prod_hset A B) (fst : A * B -> A) snd.
  Proof.
    intros c f g.
    exact (@contr_equiv' {h : c -> A * B & (fun x => fst (h x), fun x => snd (h x))
                                              = ((f : c -> A), (g : c -> B))} _
             (equiv_functor_sigma_id (fun h => equiv_inverse (equiv_path_prod _ _)))
             (@contr_map_isequiv _ _ _ (@isequiv_inverse _ _ _
                                          (isequiv_prod_coind (fun _ : c => A) (fun _ => B))) (f, g))).
  Qed.

  Lemma isbincoproduct_hset (A B : HSet)
    : IsBinCoproduct (C := hset_precategory) (q := sum_hset A B) (inl : A -> A + B) inr.
  Proof.
    intros c f g.
    exact (@contr_equiv' {h : A + B -> c & (fun a => h (inl a), fun b => h (inr b))
                                              = ((f : A -> c), (g : B -> c))} _
             (equiv_functor_sigma_id (fun h => equiv_inverse (equiv_path_prod _ _)))
             (@contr_map_isequiv _ _ _ (@isequiv_inverse _ _ _ (isequiv_sum_ind (fun _ : A + B => c)))
                (f, g))).
  Qed.

  Definition binproduct_hset (A B : HSet) : BinProduct (C := hset_precategory) A B
    := Build_BinProduct hset_precategory A B (prod_hset A B) fst snd (isbinproduct_hset A B).

  Example bp_pair_hset (A B c : HSet) (f : c -> A) (g : c -> B) (x : c)
    : fst (bp_pair (binproduct_hset A B) (c := c) f g x) = f x.
  Proof. exact (ap10 (bp_pair_pr1 (binproduct_hset A B) (c := c) f g) x). Qed.

End Sets.
