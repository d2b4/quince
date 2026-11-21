(** Skew-monoidal precategories. A (left) skew-monoidal structure on
    [C] has a tensor [x ⊗ y] of objects with functorial whiskerings
    that commute past each other, a unit object [I], and natural maps
    [λ_x : I ⊗ x -> x], [ρ_x : x -> x ⊗ I] and
    [α_{x,y,z} : (x ⊗ y) ⊗ z -> x ⊗ (y ⊗ z)], none required
    invertible: the data [SkewMonoidalData], which [Monoidal] shares.
    A skew-monoidal structure is the data subject to five laws:
    [ρ_I · λ_I = 1], the triangle [(ρ_x ⊗ y) · α_{x,I,y} · (x ⊗ λ_y) = 1],
    [α_{I,x,y} · λ_{x⊗y} = λ_x ⊗ y], [ρ_{x⊗y} · α_{x,y,I} = x ⊗ ρ_y]
    and the pentagon. Every monoidal structure is one, with [ρ] the
    inverse of its right unitor ([MonoidalCoherence]'s
    [monoidal_skew]).

    Translated from UniMath CategoryTheory.SkewMonoidal.
    SkewMonoidalCategories ([skewmonoidal_data],
    [skewmonoidal_category], [skewmonoidal_rho_lambda_eq],
    [skewmonoidal_triangle_eq], [skewmonoidal_alpha_lambda_eq],
    [skewmonoidal_rho_alpha_eq], [skewmonoidal_pentagon_eq]; Ambroise
    Lafont, 2020) into the Coq-HoTT foundation; a record of the data and
    one of the laws over it, as UniMath's [skewmonoidal_data] and
    [skewmonoidal_category], the tensor in whiskered form as in [Monoidal]
    rather than a functor out of the product precategory. The laws are
    Szlachányi's, as listed in Altenkirch, Chapman and Uustalu, "Monads
    need not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2,
    Theorem 3.1 (a)-(e) (page 13).

    Contents:
    1. Skew-monoidal data and structures
    2. The tensor of morphisms

    Layer: Categories.

    Provenance: UniMath; module
    UniMath.CategoryTheory.SkewMonoidal.SkewMonoidalCategories; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 147 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category.

(** * 1. Skew-monoidal data and structures *)

(** The data: a whiskered tensor, a unit, the unitors and the
    associator, with their naturality. [Monoidal] shares it. *)
Record SkewMonoidalData (C : PreCategory) := {
  sk_tensor : C -> C -> C ;
  sk_lwhisker : forall (x : C) {y y' : C}, hom y y' -> hom (sk_tensor x y) (sk_tensor x y') ;
  sk_rwhisker : forall {x x' : C} (y : C), hom x x' -> hom (sk_tensor x y) (sk_tensor x' y) ;
  sk_lwhisker_id : forall x y : C, sk_lwhisker x (cat_id y) = cat_id (sk_tensor x y) ;
  sk_rwhisker_id : forall x y : C, sk_rwhisker y (cat_id x) = cat_id (sk_tensor x y) ;
  sk_lwhisker_comp : forall (x : C) {y1 y2 y3 : C} (g1 : hom y1 y2) (g2 : hom y2 y3),
    sk_lwhisker x (cat_comp g1 g2) = cat_comp (sk_lwhisker x g1) (sk_lwhisker x g2) ;
  sk_rwhisker_comp : forall {x1 x2 x3 : C} (y : C) (f1 : hom x1 x2) (f2 : hom x2 x3),
    sk_rwhisker y (cat_comp f1 f2) = cat_comp (sk_rwhisker y f1) (sk_rwhisker y f2) ;
  sk_whisker_exchange : forall {x x' y y' : C} (f : hom x x') (g : hom y y'),
    cat_comp (sk_rwhisker y f) (sk_lwhisker x' g) = cat_comp (sk_lwhisker x g) (sk_rwhisker y' f) ;
  sk_unit : C ;
  sk_lunitor : forall x : C, hom (sk_tensor sk_unit x) x ;
  sk_runitor : forall x : C, hom x (sk_tensor x sk_unit) ;
  sk_associator : forall x y z : C,
    hom (sk_tensor (sk_tensor x y) z) (sk_tensor x (sk_tensor y z)) ;
  sk_lunitor_nat : forall {x y : C} (f : hom x y),
    cat_comp (sk_lwhisker sk_unit f) (sk_lunitor y) = cat_comp (sk_lunitor x) f ;
  sk_runitor_nat : forall {x y : C} (f : hom x y),
    cat_comp f (sk_runitor y) = cat_comp (sk_runitor x) (sk_rwhisker sk_unit f) ;
  sk_associator_nat_l : forall (x y : C) {z z' : C} (h : hom z z'),
    cat_comp (sk_associator x y z) (sk_lwhisker x (sk_lwhisker y h))
    = cat_comp (sk_lwhisker (sk_tensor x y) h) (sk_associator x y z') ;
  sk_associator_nat_r : forall {x x' : C} (y z : C) (f : hom x x'),
    cat_comp (sk_associator x y z) (sk_rwhisker (sk_tensor y z) f)
    = cat_comp (sk_rwhisker z (sk_rwhisker y f)) (sk_associator x' y z) ;
  sk_associator_nat_lr : forall (x : C) {y y' : C} (z : C) (g : hom y y'),
    cat_comp (sk_associator x y z) (sk_lwhisker x (sk_rwhisker z g))
    = cat_comp (sk_rwhisker z (sk_lwhisker x g)) (sk_associator x y' z) }.

Arguments sk_tensor {C} V x y : rename.
Arguments sk_lwhisker {C} V x {y y'} g : rename.
Arguments sk_rwhisker {C} V {x x'} y f : rename.
Arguments sk_lwhisker_id {C} V x y : rename.
Arguments sk_rwhisker_id {C} V x y : rename.
Arguments sk_lwhisker_comp {C} V x {y1 y2 y3} g1 g2 : rename.
Arguments sk_rwhisker_comp {C} V {x1 x2 x3} y f1 f2 : rename.
Arguments sk_whisker_exchange {C} V {x x' y y'} f g : rename.
Arguments sk_unit {C} V : rename.
Arguments sk_lunitor {C} V x : rename.
Arguments sk_runitor {C} V x : rename.
Arguments sk_associator {C} V x y z : rename.
Arguments sk_lunitor_nat {C} V {x y} f : rename.
Arguments sk_runitor_nat {C} V {x y} f : rename.
Arguments sk_associator_nat_l {C} V x y {z z'} h : rename.
Arguments sk_associator_nat_r {C} V {x x'} y z f : rename.
Arguments sk_associator_nat_lr {C} V x {y y'} z g : rename.

(** The laws, over the data. The pentagon's sides, written out. *)
Record SkewMonoidal (C : PreCategory) := {
  sk_data :> SkewMonoidalData C ;
  sk_runitor_lunitor :
    cat_comp (sk_runitor sk_data (sk_unit sk_data)) (sk_lunitor sk_data (sk_unit sk_data))
    = cat_id (sk_unit sk_data) ;
  sk_triangle : forall x y : C,
    cat_comp (cat_comp (sk_rwhisker sk_data y (sk_runitor sk_data x))
                (sk_associator sk_data x (sk_unit sk_data) y))
      (sk_lwhisker sk_data x (sk_lunitor sk_data y))
    = cat_id (sk_tensor sk_data x y) ;
  sk_associator_lunitor : forall x y : C,
    cat_comp (sk_associator sk_data (sk_unit sk_data) x y) (sk_lunitor sk_data (sk_tensor sk_data x y))
    = sk_rwhisker sk_data y (sk_lunitor sk_data x) ;
  sk_runitor_associator : forall x y : C,
    cat_comp (sk_runitor sk_data (sk_tensor sk_data x y)) (sk_associator sk_data x y (sk_unit sk_data))
    = sk_lwhisker sk_data x (sk_runitor sk_data y) ;
  sk_pentagon : forall w x y z : C,
    cat_comp (cat_comp (sk_rwhisker sk_data z (sk_associator sk_data w x y))
                (sk_associator sk_data w (sk_tensor sk_data x y) z))
      (sk_lwhisker sk_data w (sk_associator sk_data x y z))
    = cat_comp (sk_associator sk_data (sk_tensor sk_data w x) y z)
        (sk_associator sk_data w x (sk_tensor sk_data y z)) }.

Arguments sk_data {C} V : rename.
Arguments sk_runitor_lunitor {C} V : rename.
Arguments sk_triangle {C} V x y : rename.
Arguments sk_associator_lunitor {C} V x y : rename.
Arguments sk_runitor_associator {C} V x y : rename.
Arguments sk_pentagon {C} V w x y z : rename.

(** * 2. The tensor of morphisms *)

Section TensorMor.

  Context {C : PreCategory} (V : SkewMonoidalData C).

  (** [f ⊗ g], whiskering on the right first. *)
  Definition sk_tensor_mor {x x' y y' : C} (f : hom x x') (g : hom y y')
    : hom (sk_tensor V x y) (sk_tensor V x' y')
    := cat_comp (sk_rwhisker V y f) (sk_lwhisker V x' g).

  Example sk_tensor_mor_unfold {x x' y y' : C} (f : hom x x') (g : hom y y')
    : sk_tensor_mor f g = cat_comp (sk_rwhisker V y f) (sk_lwhisker V x' g) := idpath.

  Lemma sk_tensor_mor_id_r {x x' : C} (y : C) (f : hom x x')
    : sk_tensor_mor f (cat_id y) = sk_rwhisker V y f.
  Proof. exact (ap (cat_comp _) (sk_lwhisker_id V x' y) @ id_right _). Qed.

  Lemma sk_tensor_mor_comp {x1 x2 x3 y1 y2 y3 : C} (f1 : hom x1 x2) (f2 : hom x2 x3)
    (g1 : hom y1 y2) (g2 : hom y2 y3)
    : sk_tensor_mor (cat_comp f1 f2) (cat_comp g1 g2)
      = cat_comp (sk_tensor_mor f1 g1) (sk_tensor_mor f2 g2).
  Proof.
    unfold sk_tensor_mor.
    rewrite (sk_rwhisker_comp V y1 f1 f2), (sk_lwhisker_comp V x3 g1 g2).
    rewrite !assoc'. apply ap. rewrite !assoc. apply (ap (fun w => cat_comp w _)).
    exact (sk_whisker_exchange V f2 g1).
  Qed.

End TensorMor.
