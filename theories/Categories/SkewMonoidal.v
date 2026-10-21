(** Skew-monoidal precategories. A (left) skew-monoidal structure on
    [C], in the whiskered form of [Monoidal], has a tensor [x ⊗ y] of
    objects with functorial whiskerings that commute past each other, a
    unit object [I], and natural maps [λ_x : I ⊗ x -> x],
    [ρ_x : x -> x ⊗ I] and [α_{x,y,z} : (x ⊗ y) ⊗ z -> x ⊗ (y ⊗ z)],
    none required invertible, subject to five laws: [ρ_I · λ_I = 1], the
    triangle [(ρ_x ⊗ y) · α_{x,I,y} · (x ⊗ λ_y) = 1],
    [α_{I,x,y} · λ_{x⊗y} = λ_x ⊗ y], [ρ_{x⊗y} · α_{x,y,I} = x ⊗ ρ_y]
    and the pentagon. Every monoidal structure is one, with [ρ] the
    inverse of its right unitor; the laws are its axioms and the
    derived coherence laws of [MonoidalCoherence].

    Translated from UniMath CategoryTheory.SkewMonoidal.
    SkewMonoidalCategories ([skewmonoidal_data],
    [skewmonoidal_category], [skewmonoidal_rho_lambda_eq],
    [skewmonoidal_triangle_eq], [skewmonoidal_alpha_lambda_eq],
    [skewmonoidal_rho_alpha_eq], [skewmonoidal_pentagon_eq]; Ambroise
    Lafont, 2020) into the Coq-HoTT foundation; one record with the
    laws as fields, the tensor in whiskered form as in [Monoidal]
    rather than a functor out of the product precategory. The laws are
    Szlachányi's, as listed in Altenkirch, Chapman and Uustalu, "Monads
    need not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2,
    Theorem 3.1 (a)-(e) (page 13). The monoidal instance is added.

    Contents:
    1. Skew-monoidal structures
    2. The tensor of morphisms
    3. A monoidal structure is skew-monoidal

    Layer: Categories.
    Dependencies: Category, Monoidal, MonoidalCoherence; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Monoidal MonoidalCoherence.

(** * 1. Skew-monoidal structures *)

Record SkewMonoidal (C : PreCategory) := {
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
    = cat_comp (sk_rwhisker z (sk_lwhisker x g)) (sk_associator x y' z) ;
  sk_runitor_lunitor : cat_comp (sk_runitor sk_unit) (sk_lunitor sk_unit) = cat_id sk_unit ;
  sk_triangle : forall x y : C,
    cat_comp (cat_comp (sk_rwhisker y (sk_runitor x)) (sk_associator x sk_unit y))
      (sk_lwhisker x (sk_lunitor y))
    = cat_id (sk_tensor x y) ;
  sk_associator_lunitor : forall x y : C,
    cat_comp (sk_associator sk_unit x y) (sk_lunitor (sk_tensor x y))
    = sk_rwhisker y (sk_lunitor x) ;
  sk_runitor_associator : forall x y : C,
    cat_comp (sk_runitor (sk_tensor x y)) (sk_associator x y sk_unit)
    = sk_lwhisker x (sk_runitor y) ;
  sk_pentagon : forall w x y z : C,
    cat_comp (cat_comp (sk_rwhisker z (sk_associator w x y)) (sk_associator w (sk_tensor x y) z))
      (sk_lwhisker w (sk_associator x y z))
    = cat_comp (sk_associator (sk_tensor w x) y z) (sk_associator w x (sk_tensor y z)) }.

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
Arguments sk_runitor_lunitor {C} V : rename.
Arguments sk_triangle {C} V x y : rename.
Arguments sk_associator_lunitor {C} V x y : rename.
Arguments sk_runitor_associator {C} V x y : rename.
Arguments sk_pentagon {C} V w x y z : rename.

(** * 2. The tensor of morphisms *)

Section TensorMor.

  Context {C : PreCategory} (V : SkewMonoidal C).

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

(** * 3. A monoidal structure is skew-monoidal *)

Section FromMonoidal.

  Context {C : PreCategory} (M : Monoidal C).

  Local Notation I := (mon_unit M).

  Lemma monoidal_runitor_lunitor
    : cat_comp (runitor_inv M I) (lunitor M I) = cat_id I.
  Proof. exact (ap (cat_comp _) (unitors_coincide M) @ runitor_retr M I). Qed.

  Lemma monoidal_skew_triangle (x y : C)
    : cat_comp (cat_comp (rwhisker M y (runitor_inv M x)) (associator M x I y))
        (lwhisker M x (lunitor M y))
      = cat_id (tensor M x y).
  Proof.
    refine (assoc' _ _ _ @ ap (cat_comp _) (triangle M x y) @ _).
    exact ((rwhisker_comp M y _ _)^ @ ap (rwhisker M y) (runitor_retr M x) @ rwhisker_id M x y).
  Qed.

  Lemma monoidal_runitor_associator (x y : C)
    : cat_comp (runitor_inv M (tensor M x y)) (associator M x y I)
      = lwhisker M x (runitor_inv M y).
  Proof.
    apply (cancel_iso_r (lwhisker M x (runitor M y)) (lwhisker M x (runitor_inv M y))
             (lwhisker_sect M x (runitor_sect M y))).
    refine (assoc' _ _ _ @ ap (cat_comp _) (triangle_runitor M x y) @ runitor_retr M _ @ _).
    exact ((lwhisker_id M x y)^ @ ap (lwhisker M x) (runitor_retr M y)^ @ lwhisker_comp M x _ _).
  Qed.

  Definition monoidal_skew : SkewMonoidal C.
  Proof.
    snapply (Build_SkewMonoidal C (tensor M) (lwhisker M) (@rwhisker C M)
               (lwhisker_id M) (rwhisker_id M) (lwhisker_comp M) (@rwhisker_comp C M)
               (@whisker_exchange C M) I (lunitor M) (runitor_inv M) (associator M)
               (@lunitor_nat C M)).
    - intros x y f. exact (runitor_inv_nat M f)^.
    - exact (associator_nat_l M).
    - exact (@associator_nat_r C M).
    - exact (associator_nat_lr M).
    - exact monoidal_runitor_lunitor.
    - exact monoidal_skew_triangle.
    - exact (triangle_lunitor M).
    - exact monoidal_runitor_associator.
    - exact (pentagon M).
  Defined. (* data: the Example below computes with it *)

  Example monoidal_skew_runitor (x : C)
    : sk_runitor monoidal_skew x = runitor_inv M x := idpath.

End FromMonoidal.

(** The skew-monoidal structure of a monoidal one has its tensor. *)
Example monoidal_skew_tensor {C : PreCategory} (M : Monoidal C) (x y : C)
  : sk_tensor (monoidal_skew M) x y = tensor M x y := idpath.
