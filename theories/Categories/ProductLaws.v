(** The laws of the product of precategories, each as a pair of
    functors inverse to each other up to paths of functors, so an
    isomorphism in the precategory of precategories: [C × D ≅ D × C],
    [A × (B × C) ≅ (A × B) × C], [C × 0 ≅ 0 ≅ 0 × C] and
    [C × 1 ≅ C ≅ 1 × C].

    Re-proved from Coq-HoTT Categories.ProductLaws ([Swap.functor],
    [Swap.law], [Associativity.functor], [inverse], [law],
    [Law0.law], [law'], [Law1.law1], [law1']); Jason Gross. The initial
    and terminal precategories are [CatPrecategory.empty_precategory]
    and [Category.unit_precategory]; the paths are built by
    [FunctorPath.path_functor].

    Contents:
    1. Symmetry
    2. Associativity
    3. The empty and unit precategories

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.ProductLaws; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 139 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor FunctorPath ProdCategory CatPrecategory.

(** * 1. Symmetry *)

Definition prod_swap (C D : PreCategory)
  : Functor (prod_precategory C D) (prod_precategory D C)
  := prod_pair (prod_snd C D) (prod_fst C D).

Example prod_swap_fobj (C D : PreCategory) (a : C) (b : D) : prod_swap C D (a, b) = (b, a)
  := idpath.

Lemma prod_swap_law `{Funext} (C D : PreCategory)
  : functor_compose (prod_swap C D) (prod_swap D C) = functor_identity _.
Proof. path_functor_refl. reflexivity. Qed.

(** * 2. Associativity *)

Definition prod_assoc (A B C : PreCategory)
  : Functor (prod_precategory A (prod_precategory B C))
      (prod_precategory (prod_precategory A B) C)
  := prod_pair (prod_pair (prod_fst _ _) (functor_compose (prod_snd _ _) (prod_fst _ _)))
       (functor_compose (prod_snd _ _) (prod_snd _ _)).

Definition prod_assoc_inv (A B C : PreCategory)
  : Functor (prod_precategory (prod_precategory A B) C)
      (prod_precategory A (prod_precategory B C))
  := prod_pair (functor_compose (prod_fst _ _) (prod_fst _ _))
       (prod_pair (functor_compose (prod_fst _ _) (prod_snd _ _)) (prod_snd _ _)).

Example prod_assoc_fobj (A B C : PreCategory) (a : A) (b : B) (c : C)
  : prod_assoc A B C (a, (b, c)) = ((a, b), c) := idpath.

Lemma prod_assoc_law `{Funext} (A B C : PreCategory)
  : functor_compose (prod_assoc A B C) (prod_assoc_inv A B C) = functor_identity _
    /\ functor_compose (prod_assoc_inv A B C) (prod_assoc A B C) = functor_identity _.
Proof. split; path_functor_refl; reflexivity. Qed.

(** * 3. The empty and unit precategories *)

Section Unit.

  Context `{Funext} (C : PreCategory).

  (** [C × 0 ≅ 0] and [0 × C ≅ 0]. *)
  Lemma prod_empty_law
    : functor_compose (prod_snd C empty_precategory) (functor_from_empty _) = functor_identity _
      /\ functor_compose (functor_from_empty _) (prod_snd C empty_precategory)
         = functor_identity _.
  Proof.
    split; [| exact (path_contr _ _)].
    path_functor_by (fun x => match snd x with end). intros [a []].
  Qed.

  Lemma prod_empty_law'
    : functor_compose (prod_fst empty_precategory C) (functor_from_empty _) = functor_identity _
      /\ functor_compose (functor_from_empty _) (prod_fst empty_precategory C)
         = functor_identity _.
  Proof.
    split; [| exact (path_contr _ _)].
    path_functor_by (fun x => match fst x with end). intros [[] b].
  Qed.

  (** The functor [C → C × 1], the inverse of the first projection. *)
  Definition prod_unit_inv : Functor C (prod_precategory C unit_precategory)
    := prod_pair (functor_identity C) (functor_to_unit C).

  Example prod_unit_inv_fobj (a : C) : prod_unit_inv a = (a, tt) := idpath.

  Lemma prod_unit_law
    : functor_compose (prod_fst C unit_precategory) prod_unit_inv = functor_identity _
      /\ functor_compose prod_unit_inv (prod_fst C unit_precategory) = functor_identity _.
  Proof.
    split; [| path_functor_refl; reflexivity].
    path_functor_by (fun x => ap (pair (fst x)) (path_contr tt (snd x))).
    intros [a []] [b []] [f []].
    rewrite (path_ishprop (path_contr tt tt) idpath). exact (id_right _ @ (id_left _)^).
  Qed.

  Definition prod_unit_inv' : Functor C (prod_precategory unit_precategory C)
    := prod_pair (functor_to_unit C) (functor_identity C).

  Lemma prod_unit_law'
    : functor_compose (prod_snd unit_precategory C) prod_unit_inv' = functor_identity _
      /\ functor_compose prod_unit_inv' (prod_snd unit_precategory C) = functor_identity _.
  Proof.
    split; [| path_functor_refl; reflexivity].
    path_functor_by (fun x => ap (fun u => (u, snd x)) (path_contr tt (fst x))).
    intros [[] a] [[] b] [[] f].
    rewrite (path_ishprop (path_contr tt tt) idpath). exact (id_right _ @ (id_left _)^).
  Qed.

End Unit.
