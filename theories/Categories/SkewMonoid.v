(** Skew-monoids in a skew-monoidal precategory and their precategory.
    A skew-monoid is an object [T] with a unit [η : I -> T] and a
    multiplication [μ : T ⊗ T -> T] such that
    [(μ ⊗ T) · μ = α · (T ⊗ μ) · μ], [(η ⊗ T) · μ = λ_T] and
    [ρ_T · (T ⊗ η) · μ = 1]; with the structure maps not invertible the
    two unit laws have different shapes. A morphism of skew-monoids
    commutes with the units and multiplications. They form a
    precategory.

    Translated from UniMath CategoryTheory.SkewMonoidal.
    CategoriesOfMonoids ([skewMonoid_data], [skewMonoid_laws],
    [skewMonoid_Mor_laws], [skewMonoid_identity],
    [skewMonoid_composition], [precategory_skewMonoid]; Ambroise
    Lafont, 2020) into the Coq-HoTT foundation; a record for
    skew-monoids, morphisms a sigma with the two laws, as in
    [FunctorAlgebra].

    Contents:
    1. Skew-monoids and their morphisms
    2. The precategory of skew-monoids

    Layer: Categories.

    Provenance: UniMath; module
    UniMath.CategoryTheory.SkewMonoidal.CategoriesOfMonoids; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 161 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category SkewMonoidal.

(** * 1. Skew-monoids and their morphisms *)

Section SkewMonoid.

  Context {C : PreCategory} (V : SkewMonoidal C).

  Local Notation I := (sk_unit V).
  Local Notation "x ⊗ y" := (sk_tensor V x y).

  Record SkewMonoid := {
    skm_ob : C ;
    skm_unit : hom I skm_ob ;
    skm_mult : hom (skm_ob ⊗ skm_ob) skm_ob ;
    skm_mult_assoc : cat_comp (sk_rwhisker V skm_ob skm_mult) skm_mult
      = cat_comp (cat_comp (sk_associator V skm_ob skm_ob skm_ob) (sk_lwhisker V skm_ob skm_mult))
          skm_mult ;
    skm_unit_mult : cat_comp (sk_rwhisker V skm_ob skm_unit) skm_mult = sk_lunitor V skm_ob ;
    skm_mult_unit : cat_comp (cat_comp (sk_runitor V skm_ob) (sk_lwhisker V skm_ob skm_unit)) skm_mult
      = cat_id skm_ob }.

  Definition IsSkewMonoidMor (T T' : SkewMonoid) (f : hom (skm_ob T) (skm_ob T')) : Type
    := (cat_comp (skm_mult T) f = cat_comp (sk_tensor_mor V f f) (skm_mult T'))
       * (cat_comp (skm_unit T) f = skm_unit T').

  Definition SkewMonoidMor (T T' : SkewMonoid) : Type
    := {f : hom (skm_ob T) (skm_ob T') & IsSkewMonoidMor T T' f}.

  Definition path_skewmonoidmor {T T' : SkewMonoid} (f g : SkewMonoidMor T T') (e : f.1 = g.1)
    : f = g
    := path_sigma_hprop f g e.

  Lemma sk_tensor_mor_id (x y : C) : sk_tensor_mor V (cat_id x) (cat_id y) = cat_id (x ⊗ y).
  Proof. exact (sk_tensor_mor_id_r V y _ @ sk_rwhisker_id V x y). Qed.

  Definition skewmonoidmor_id (T : SkewMonoid) : SkewMonoidMor T T.
  Proof.
    refine (cat_id _; (_, id_right _)).
    exact (id_right _ @ (id_left _)^ @ ap (fun w => cat_comp w _) (sk_tensor_mor_id _ _)^).
  Defined. (* data: the identity morphism of the precategory *)

  Example skewmonoidmor_id_mor (T : SkewMonoid) : (skewmonoidmor_id T).1 = cat_id (skm_ob T)
    := idpath.

  Definition skewmonoidmor_comp {T T' T'' : SkewMonoid} (f : SkewMonoidMor T T')
    (g : SkewMonoidMor T' T'') : SkewMonoidMor T T''.
  Proof.
    refine (cat_comp f.1 g.1; (_, _)).
    - refine (assoc _ _ _ @ ap (fun w => cat_comp w g.1) (fst f.2) @ assoc' _ _ _ @ _).
      refine (ap (cat_comp _) (fst g.2) @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w _) (sk_tensor_mor_comp V _ _ _ _)^).
    - exact (assoc _ _ _ @ ap (fun w => cat_comp w g.1) (snd f.2) @ snd g.2).
  Defined. (* data: the composition of the precategory *)

  Example skewmonoidmor_comp_mor {T T' T'' : SkewMonoid} (f : SkewMonoidMor T T')
    (g : SkewMonoidMor T' T'')
    : (skewmonoidmor_comp f g).1 = cat_comp f.1 g.1
    := idpath.

  (** * 2. The precategory of skew-monoids *)

  #[local] Instance hom_skewmonoid : Hom SkewMonoid := SkewMonoidMor.
  #[local] Instance catid_skewmonoid : CatId SkewMonoid := skewmonoidmor_id.
  #[local] Instance catcomp_skewmonoid : CatComp SkewMonoid := @skewmonoidmor_comp.

  #[local] Instance isprecategory_skewmonoid : IsPreCategory SkewMonoid.
  Proof.
    snapply Build_IsPreCategory.
    - intros T T'. unfold hom, hom_skewmonoid, SkewMonoidMor, IsSkewMonoidMor. exact _.
    - intros T T' f. apply path_skewmonoidmor. exact (id_left _).
    - intros T T' f. apply path_skewmonoidmor. exact (id_right _).
    - intros T1 T2 T3 T4 f g h. apply path_skewmonoidmor. exact (assoc _ _ _).
  Qed.

  Definition skewmonoid_precategory : PreCategory := Build_PreCategory SkewMonoid _ _ _ _.

  Example skewmonoid_precategory_comp {T T' T'' : SkewMonoid} (f : SkewMonoidMor T T')
    (g : SkewMonoidMor T' T'')
    : (@cat_comp skewmonoid_precategory _ _ T T' T'' f g).1 = cat_comp f.1 g.1
    := idpath.

End SkewMonoid.

Arguments skm_ob {C V} _.
Arguments skm_unit {C V} _.
Arguments skm_mult {C V} _.
Arguments skm_mult_assoc {C V} _.
Arguments skm_unit_mult {C V} _.
Arguments skm_mult_unit {C V} _.
