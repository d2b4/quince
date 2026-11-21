(** Algebras of an endofunctor and Lambek's lemma. An algebra of
    [F : C -> C] is an object [A] with a morphism [F A -> A]; a morphism
    of algebras is a morphism of carriers commuting with the structure
    maps. Commuting is a path in a set of morphisms, so two algebra
    morphisms are equal when their underlying morphisms are, and the
    algebras form a precategory.

    Lambek's lemma: the structure map of an initial algebra [F I -> I]
    is an isomorphism. Its inverse is the unique algebra morphism from
    [I] to the algebra [F (F I) -> F I]; the composite [I -> F I -> I] is
    an algebra endomorphism of [I], so the identity by initiality, and
    the other composite is [F] of it.

    In sets, the natural numbers with zero and successor are the initial
    algebra of [X ↦ 1 + X]: the morphism to another algebra is the fold,
    by recursion. Lambek's inverse is then the predecessor with its case
    of zero, and it computes.

    Translated from UniMath CategoryTheory.FunctorAlgebras (sections
    Algebra_Definition, [algebra_mor_eq], [category_FunctorAlg],
    Lambeks_lemma); Benedikt Ahrens, Anders Mörtberg and others; into the
    Coq-HoTT foundation; records with named projections in place of
    displayed categories. The natural numbers as an initial algebra
    follow the same file's section Nats, over sets rather than a
    category with coproducts.

    Contents:
    1. Algebras and their morphisms
    2. The precategory of algebras
    3. Lambek's lemma
    4. The natural numbers in sets

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.FunctorAlgebras
    (Algebra_Definition, Lambeks_lemma; section Nats in sets); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 813 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Categories Require Import Category Iso Functor Terminal.

(** * 1. Algebras and their morphisms *)

Section Algebra.

  Context {C : PreCategory} (F : Functor C C).

  Record FunctorAlg := {
    alg_carrier : C ;
    alg_map : hom (F alg_carrier) alg_carrier }.

  Definition IsAlgebraMor (X Y : FunctorAlg) (f : hom (alg_carrier X) (alg_carrier Y)) : Type
    := cat_comp (alg_map X) f = cat_comp (fmor F f) (alg_map Y).

  Definition AlgebraMor (X Y : FunctorAlg) : Type
    := {f : hom (alg_carrier X) (alg_carrier Y) & IsAlgebraMor X Y f}.

  Definition path_algebramor {X Y : FunctorAlg} (f g : AlgebraMor X Y) (e : f.1 = g.1) : f = g
    := path_sigma_hprop f g e.

  Definition algebramor_id (X : FunctorAlg) : AlgebraMor X X.
  Proof.
    refine (cat_id _; _).
    exact (id_right _ @ (id_left _)^ @ ap (fun w => cat_comp w _) (fmor_id F _)^).
  Defined. (* data: the identity morphism of the precategory *)

  Example algebramor_id_mor (X : FunctorAlg) : (algebramor_id X).1 = cat_id (alg_carrier X)
    := idpath.

  Definition algebramor_comp {X Y Z : FunctorAlg} (f : AlgebraMor X Y) (g : AlgebraMor Y Z)
    : AlgebraMor X Z.
  Proof.
    refine (cat_comp f.1 g.1; _).
    unfold IsAlgebraMor.
    refine (assoc _ _ _ @ ap (fun w => cat_comp w g.1) f.2 @ assoc' _ _ _ @ _).
    refine (ap (cat_comp _) g.2 @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) (fmor_comp F _ _)^).
  Defined. (* data: the composition of the precategory *)

  Example algebramor_comp_mor {X Y Z : FunctorAlg} (f : AlgebraMor X Y) (g : AlgebraMor Y Z)
    : (algebramor_comp f g).1 = cat_comp f.1 g.1
    := idpath.

  (** * 2. The precategory of algebras *)

  #[local] Instance hom_algebra : Hom FunctorAlg := AlgebraMor.
  #[local] Instance catid_algebra : CatId FunctorAlg := algebramor_id.
  #[local] Instance catcomp_algebra : CatComp FunctorAlg := @algebramor_comp.

  #[local] Instance isprecategory_algebra : IsPreCategory FunctorAlg.
  Proof.
    snapply Build_IsPreCategory.
    - intros X Y. unfold hom, hom_algebra, AlgebraMor. exact _.
    - intros X Y f. apply path_algebramor. exact (id_left _).
    - intros X Y f. apply path_algebramor. exact (id_right _).
    - intros W X Y Z f g h. apply path_algebramor. exact (assoc _ _ _).
  Qed.

  Definition functoralg_precategory : PreCategory := Build_PreCategory FunctorAlg _ _ _ _.

  Example algebra_precategory_comp {X Y Z : FunctorAlg} (f : AlgebraMor X Y) (g : AlgebraMor Y Z)
    : (@cat_comp functoralg_precategory _ _ X Y Z f g).1 = cat_comp f.1 g.1
    := idpath.

  (** * 3. Lambek's lemma *)

  Section Lambek.

    Context {I : FunctorAlg} (hI : IsInitial (C := functoralg_precategory) I).

    (** [F (F I) -> F I]. *)
    Local Definition lambek_algebra : FunctorAlg
      := Build_FunctorAlg (F (alg_carrier I)) (fmor F (alg_map I)).

    (** The structure map of [I], a morphism of algebras into [I]. *)
    Local Definition lambek_map : AlgebraMor lambek_algebra I := (alg_map I; idpath).

    Local Definition lambek_mor : AlgebraMor I lambek_algebra := @center _ (hI lambek_algebra).

    Definition lambek_inv : hom (alg_carrier I) (F (alg_carrier I)) := lambek_mor.1.

    Lemma lambek_retr : cat_comp lambek_inv (alg_map I) = cat_id (alg_carrier I).
    Proof.
      exact (ap pr1 (@path_contr _ (hI I)
                       (algebramor_comp lambek_mor lambek_map)
                       (algebramor_id I))).
    Qed.

    Lemma lambek_sect : cat_comp (alg_map I) lambek_inv = cat_id (F (alg_carrier I)).
    Proof.
      refine (lambek_mor.2 @ _); cbn.
      exact ((fmor_comp F _ _)^ @ ap (fmor F) lambek_retr @ fmor_id F _).
    Qed.

    (** Lambek's lemma: [F I -> I] is an isomorphism. *)
    Theorem lambek : IsIso (alg_map I).
    Proof. exact (Build_IsIso C _ _ _ lambek_inv lambek_sect lambek_retr).
    Defined. (* computes: the Example lambek_nat_pred reduces through its inverse *)

  End Lambek.

End Algebra.

Arguments alg_carrier {C F} _.
Arguments alg_map {C F} _.

(** * 4. The natural numbers in sets *)

Section Nat.

  Context `{Funext}.

  (** [X ↦ 1 + X] on sets. *)
  Definition maybe_functor : Functor hset_precategory hset_precategory.
  Proof.
    snapply (Build_Functor hset_precategory hset_precategory
               (fun X => Build_HSet (Unit + X)) (fun X Y f => functor_sum idmap f)).
    - exact _.
    - intro X. apply path_forall. intros [u | x]; reflexivity.
    - intros X Y Z f g. apply path_forall. intros [u | x]; reflexivity.
  Defined. (* data: the Examples of this section apply it *)

  Definition nat_hset : HSet := Build_HSet nat.

  Definition nat_algebra : FunctorAlg maybe_functor
    := Build_FunctorAlg maybe_functor nat_hset (fun x : Unit + nat => match x with
                                                    | inl _ => O
                                                    | inr n => S n
                                                    end).

  (** The fold of [nat] into an algebra. *)
  Definition nat_fold (Y : FunctorAlg maybe_functor) : nat -> alg_carrier Y
    := fix fold n := match n with
                     | O => alg_map Y (inl tt)
                     | S n => alg_map Y (inr (fold n))
                     end.

  Definition nat_fold_mor (Y : FunctorAlg maybe_functor) : AlgebraMor maybe_functor nat_algebra Y.
  Proof.
    refine (nat_fold Y; _).
    apply path_forall. intros [[] | n]; reflexivity.
  Defined. (* data: the fold, which the Examples compute *)

  (** Every algebra morphism out of [nat] is the fold. *)
  Lemma nat_fold_unique (Y : FunctorAlg maybe_functor) (g : AlgebraMor maybe_functor nat_algebra Y)
    : nat_fold_mor Y = g.
  Proof.
    apply path_algebramor. apply path_forall. intro n.
    induction n as [|n IH].
    - exact (ap10 g.2 (inl tt))^.
    - exact (ap (fun y => alg_map Y (inr y)) IH @ (ap10 g.2 (inr n))^).
  Qed.

  Definition isinitial_nat_algebra
    : IsInitial (C := functoralg_precategory maybe_functor) nat_algebra
    := fun Y => Build_Contr _ (nat_fold_mor Y) (nat_fold_unique Y).

  (** Parity as a fold into [Bool]. *)
  Example nat_fold_parity
    : nat_fold (Build_FunctorAlg maybe_functor (Build_HSet Bool)
                  (fun x => match x with inl _ => false | inr b => negb b end)) 3 = true
    := idpath.

  (** Lambek's inverse is the predecessor. *)
  Example lambek_nat_pred : iso_inv (lambek maybe_functor isinitial_nat_algebra) 3%nat = inr 2%nat
    := idpath.

End Nat.
