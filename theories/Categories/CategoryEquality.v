(** Equality of precategories and of univalent categories. Under
    Univalence, the type of precategories [D] with an isomorphism from
    [C] is contractible: it is a nested sigma type of objects with an
    equivalence from those of [C], hom-types with equivalences from
    those of [C], identities and compositions with paths from the
    images of [C]'s, and the precategory laws; each pair of a datum and
    its comparison is a based path or equivalence space, hence
    contractible, and the laws form an inhabited proposition. By the
    fundamental theorem of identity types, paths [C = D] are
    isomorphisms of precategories. Between univalent categories, whose
    paths are those of the underlying precategories, an adjoint
    equivalence is an isomorphism and so a path; and a path gives an
    adjoint equivalence.

    Translated from UniMath CategoryTheory.CategoryEquality
    ([cat_equiv], whose data [catiso_data] lays out as a nested sigma
    type, [catiso_is_path_precat], [catiso_is_path_cat]) and catiso
    ([catiso_to_category_path]; the modules name no author) into the
    Coq-HoTT foundation; reproved by contractibility of the total space
    and the kernel's [equiv_path_from_contr] in place of UniMath's
    chain of path equivalences, whose path-valued steps ([cat_eq_1],
    [cat_eq_2]) have no counterpart here.

    Contents:
    1. Contractible based spaces of data
    2. The total space as a nested sigma type
    3. Paths between precategories are isomorphisms
    4. Univalent categories

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.CategoryEquality,
    catiso; commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 966 upstream
    lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Homotopy.IdentitySystems.
From Quince.Categories Require Import Category Functor Univalent Equivalence
  CategoryIso.

(** * 1. Contractible based spaces of data *)

Lemma contr_based_hom `{Univalence} {O : Type} (P : O -> O -> Type)
  : Contr {K : O -> O -> Type & forall a b, P a b <~> K a b}.
Proof.
  refine (contr_equiv' {K : O -> O -> Type & P = K} (equiv_functor_sigma_id (fun K => _))).
  exact (equiv_functor_forall_id (fun a => equiv_functor_forall_id
           (fun b => equiv_equiv_path (P a b) (K a b)))
         oE equiv_functor_forall_id (fun a => equiv_apD10 _ (P a) (K a))
         oE equiv_apD10 _ P K).
Qed.

Lemma contr_based_comp `{Funext} {O : Type} {K : O -> O -> Type}
  (c0 : forall x y z, K x y -> K y z -> K x z)
  : Contr {c : forall x y z, K x y -> K y z -> K x z
           & forall x y z f g, c0 x y z f g = c x y z f g}.
Proof.
  refine (contr_equiv' {c : forall x y z, K x y -> K y z -> K x z & c0 = c}
            (equiv_functor_sigma_id (fun c => _))).
  exact (equiv_functor_forall_id (fun x => equiv_functor_forall_id (fun y =>
           equiv_functor_forall_id (fun z => equiv_functor_forall_id (fun f =>
             equiv_apD10 _ (c0 x y z f) (c x y z f)))))
         oE equiv_functor_forall_id (fun x => equiv_functor_forall_id (fun y =>
              equiv_functor_forall_id (fun z => equiv_apD10 _ (c0 x y z) (c x y z))))
         oE equiv_functor_forall_id (fun x => equiv_functor_forall_id (fun y =>
              equiv_apD10 _ (c0 x y) (c x y)))
         oE equiv_functor_forall_id (fun x => equiv_apD10 _ (c0 x) (c x))
         oE equiv_apD10 _ c0 c).
Qed.

(** Contracting a based pair at the front of a nested sigma type. *)
Definition equiv_contr_front {A : Type} {P : A -> Type} {Q : forall a, P a -> Type}
  (a0 : A) (p0 : P a0) (hc : Contr (sig P))
  : {a : A & {p : P a & Q a p}} <~> Q a0 p0.
Proof.
  refine (_ oE equiv_sigma_assoc' P Q).
  exact (@equiv_contr_sigma _ (fun ap => Q ap.1 ap.2) (Build_Contr _ (a0; p0) (fun x => path_contr _ x))).
Defined. (* data: its value is computed with *)

Section Total.

  Context `{Univalence} (C : PreCategory).

  (** * 2. The total space as a nested sigma type *)

  Definition catiso_data : Type
    := {O : Type & {e : C <~> O & {K : O -> O -> Type
       & {h : forall a b : C, hom a b <~> K (e a) (e b)
       & {i : forall x, K x x & {pi : forall a : C, h a a (cat_id a) = i (e a)
       & {c : forall x y z, K x y -> K y z -> K x z
       & {pc : forall (a b d : C) (f : hom a b) (g : hom b d),
                 h a d (cat_comp f g) = c _ _ _ (h a b f) (h b d g)
       & @IsPreCategory O K i c}}}}}}}}.

  Definition catiso_to_data (X : {D : PreCategory & Catiso C D}) : catiso_data
    := (cat_ob X.1; (catiso_ob_equiv X.2; (@cat_hom X.1; (catiso_hom_equiv X.2;
        (@cat_idm X.1; (fmor_id X.2; (@cat_compm X.1;
        (fun a b d f g => @fmor_comp C X.1 X.2 a b d f g; cat_is_precategory X.1)))))))).

  Definition data_to_catiso (T : catiso_data) : {D : PreCategory & Catiso C D}
    := (Build_PreCategory T.1 T.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2.2.1 T.2.2.2.2.2.2.2.2;
        Build_Catiso C _ (Build_Functor C (Build_PreCategory T.1 T.2.2.1 T.2.2.2.2.1
                                             T.2.2.2.2.2.2.1 T.2.2.2.2.2.2.2.2)
                            T.2.1 (fun a b => T.2.2.2.1 a b) T.2.2.2.2.2.1 T.2.2.2.2.2.2.2.1)
          (fun a b => equiv_isequiv (T.2.2.2.1 a b)) (equiv_isequiv T.2.1)).

  Definition equiv_catiso_data : {D : PreCategory & Catiso C D} <~> catiso_data
    := equiv_adjointify catiso_to_data data_to_catiso (fun _ => idpath) (fun _ => idpath).

  (** * 3. Paths between precategories are isomorphisms *)

  Lemma contr_catiso_data : Contr catiso_data.
  Proof.
    refine (contr_equiv' _ (equiv_contr_front (A := Type) (cat_ob C) equiv_idmap contr_basedequiv)^-1).
    refine (contr_equiv' _ (equiv_contr_front (@cat_hom C) (fun a b => equiv_idmap)
                              (contr_based_hom (@cat_hom C)))^-1).
    refine (contr_equiv' _ (equiv_contr_front (@cat_idm C) (fun a => idpath)
                              (contr_basedhomotopy (@cat_idm C)))^-1).
    refine (contr_equiv' _ (equiv_contr_front (@cat_compm C) (fun _ _ _ _ _ => idpath)
                              (contr_based_comp (@cat_compm C)))^-1).
    exact (contr_inhabited_hprop _ (cat_is_precategory C)).
  Qed.

End Total.


Section Paths.

  Context `{Univalence}.

  Definition equiv_catiso_path (C D : PreCategory) : Catiso C D <~> C = D
    := equiv_path_from_contr C (Catiso C) (catiso_id C)
         (@contr_equiv' _ _ (equiv_catiso_data C)^-1 (contr_catiso_data C)) D.

  Definition equiv_path_catiso (C D : PreCategory) : C = D <~> Catiso C D
    := (equiv_catiso_path C D)^-1.

  Lemma equiv_path_catiso_idpath (C : PreCategory) : equiv_path_catiso C C idpath = catiso_id C.
  Proof. reflexivity. Qed.

  (** * 4. Univalent categories *)

  Definition issig_univalent_category : {P : PreCategory & IsUnivalent P} <~> UnivalentCategory
    := ltac:(issig).

  Definition equiv_path_univalent (C D : UnivalentCategory)
    : (C = D) <~> (uc_precategory C = uc_precategory D)
    := (equiv_path_sigma_hprop (issig_univalent_category^-1 C) (issig_univalent_category^-1 D))^-1
       oE equiv_ap' issig_univalent_category^-1 C D.

  Theorem equiv_univalent_path_catiso (C D : UnivalentCategory) : (C = D) <~> Catiso C D.
  Proof. exact (equiv_path_catiso C D oE equiv_path_univalent C D). Defined. (* data: an equivalence, which equiv_univalent_path_catiso_idpath reduces *)

  Example equiv_univalent_path_catiso_idpath (C : UnivalentCategory)
    : catiso_functor (equiv_univalent_path_catiso C C idpath) = functor_identity C := idpath.

  Theorem adj_equivalence_path (C D : UnivalentCategory) {F : Functor C D} (E : AdjEquivalence F)
    : C = D.
  Proof.
    exact ((equiv_univalent_path_catiso C D)^-1
             (adj_equivalence_catiso (uc_univalent C) (uc_univalent D) E)).
  Defined. (* computes: adj_equivalence_path_functor unfolds it to the inverse of an equivalence *)

  Lemma adj_equivalence_path_functor (C D : UnivalentCategory) {F : Functor C D}
    (E : AdjEquivalence F)
    : catiso_functor (equiv_univalent_path_catiso C D (adj_equivalence_path C D E)) = F.
  Proof. exact (ap catiso_functor (eisretr (equiv_univalent_path_catiso C D) _)). Qed.

  Definition path_adj_equivalence (C D : UnivalentCategory) (p : C = D)
    : {F : Functor C D & AdjEquivalence F}
    := (catiso_functor (equiv_univalent_path_catiso C D p);
        catiso_adj_equivalence (equiv_univalent_path_catiso C D p)).

  Example path_adj_equivalence_idpath (C : UnivalentCategory)
    : (path_adj_equivalence C C idpath).1 = functor_identity C := idpath.

End Paths.
