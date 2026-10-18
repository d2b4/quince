(** Monoidal precategories. A monoidal structure on [C], in the
    whiskered form, has a tensor [x ⊗ y] of objects, whiskerings
    [x ⊗ g] and [f ⊗ y] of morphisms that are functorial and commute
    past each other, a unit object [I], left and right unitors
    [I ⊗ x -> x] and [x ⊗ I -> x], and an associator
    [(x ⊗ y) ⊗ z -> x ⊗ (y ⊗ z)], each with a two-sided inverse and
    natural, subject to the triangle and pentagon identities. The
    tensor [f ⊗ g] of morphisms is [(f ⊗ y) · (x' ⊗ g)]; it preserves
    identities and composition, and the unitors and associator are
    isomorphisms.

    Translated from UniMath CategoryTheory.Monoidal.Categories
    ([monoidal_data], [monoidal_laws], [monoidal], [triangle_identity],
    [pentagon_identity]) and Monoidal.WhiskeredBifunctors
    ([bifunctor_leftidax], [bifunctor_leftcompax],
    [functoronmorphisms_are_equal], [functoronmorphisms1]; the modules
    name no author) into the Coq-HoTT foundation; one record with the
    laws as fields in place of the displayed structure of sigma types.

    Contents:
    1. Monoidal structures
    2. The tensor of morphisms
    3. The structure isomorphisms

    Layer: Categories.
    Dependencies: Category, Iso; Hierarchy Operations, Notations; HoTT
    Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Iso.

(** * 1. Monoidal structures *)

Record Monoidal (C : PreCategory) := {
  tensor : C -> C -> C ;
  lwhisker : forall (x : C) {y y' : C}, hom y y' -> hom (tensor x y) (tensor x y') ;
  rwhisker : forall {x x' : C} (y : C), hom x x' -> hom (tensor x y) (tensor x' y) ;
  lwhisker_id : forall x y : C, lwhisker x (cat_id y) = cat_id (tensor x y) ;
  rwhisker_id : forall x y : C, rwhisker y (cat_id x) = cat_id (tensor x y) ;
  lwhisker_comp : forall (x : C) {y1 y2 y3 : C} (g1 : hom y1 y2) (g2 : hom y2 y3),
    lwhisker x (cat_comp g1 g2) = cat_comp (lwhisker x g1) (lwhisker x g2) ;
  rwhisker_comp : forall {x1 x2 x3 : C} (y : C) (f1 : hom x1 x2) (f2 : hom x2 x3),
    rwhisker y (cat_comp f1 f2) = cat_comp (rwhisker y f1) (rwhisker y f2) ;
  whisker_exchange : forall {x x' y y' : C} (f : hom x x') (g : hom y y'),
    cat_comp (rwhisker y f) (lwhisker x' g) = cat_comp (lwhisker x g) (rwhisker y' f) ;
  mon_unit : C ;
  lunitor : forall x : C, hom (tensor mon_unit x) x ;
  lunitor_inv : forall x : C, hom x (tensor mon_unit x) ;
  runitor : forall x : C, hom (tensor x mon_unit) x ;
  runitor_inv : forall x : C, hom x (tensor x mon_unit) ;
  associator : forall x y z : C, hom (tensor (tensor x y) z) (tensor x (tensor y z)) ;
  associator_inv : forall x y z : C, hom (tensor x (tensor y z)) (tensor (tensor x y) z) ;
  lunitor_nat : forall {x y : C} (f : hom x y),
    cat_comp (lwhisker mon_unit f) (lunitor y) = cat_comp (lunitor x) f ;
  lunitor_sect : forall x : C, cat_comp (lunitor x) (lunitor_inv x) = cat_id _ ;
  lunitor_retr : forall x : C, cat_comp (lunitor_inv x) (lunitor x) = cat_id x ;
  runitor_nat : forall {x y : C} (f : hom x y),
    cat_comp (rwhisker mon_unit f) (runitor y) = cat_comp (runitor x) f ;
  runitor_sect : forall x : C, cat_comp (runitor x) (runitor_inv x) = cat_id _ ;
  runitor_retr : forall x : C, cat_comp (runitor_inv x) (runitor x) = cat_id x ;
  associator_nat_l : forall (x y : C) {z z' : C} (h : hom z z'),
    cat_comp (associator x y z) (lwhisker x (lwhisker y h))
    = cat_comp (lwhisker (tensor x y) h) (associator x y z') ;
  associator_nat_r : forall {x x' : C} (y z : C) (f : hom x x'),
    cat_comp (associator x y z) (rwhisker (tensor y z) f)
    = cat_comp (rwhisker z (rwhisker y f)) (associator x' y z) ;
  associator_nat_lr : forall (x : C) {y y' : C} (z : C) (g : hom y y'),
    cat_comp (associator x y z) (lwhisker x (rwhisker z g))
    = cat_comp (rwhisker z (lwhisker x g)) (associator x y' z) ;
  associator_sect : forall x y z : C, cat_comp (associator x y z) (associator_inv x y z) = cat_id _ ;
  associator_retr : forall x y z : C, cat_comp (associator_inv x y z) (associator x y z) = cat_id _ ;
  triangle : forall x y : C,
    cat_comp (associator x mon_unit y) (lwhisker x (lunitor y)) = rwhisker y (runitor x) ;
  pentagon : forall w x y z : C,
    cat_comp (cat_comp (rwhisker z (associator w x y)) (associator w (tensor x y) z))
      (lwhisker w (associator x y z))
    = cat_comp (associator (tensor w x) y z) (associator w x (tensor y z)) }.

Arguments tensor {C} M x y : rename.
Arguments lwhisker {C} M x {y y'} g : rename.
Arguments rwhisker {C} M {x x'} y f : rename.
Arguments lwhisker_id {C} M x y : rename.
Arguments rwhisker_id {C} M x y : rename.
Arguments lwhisker_comp {C} M x {y1 y2 y3} g1 g2 : rename.
Arguments rwhisker_comp {C} M {x1 x2 x3} y f1 f2 : rename.
Arguments whisker_exchange {C} M {x x' y y'} f g : rename.
Arguments mon_unit {C} M : rename.
Arguments lunitor {C} M x : rename.
Arguments lunitor_inv {C} M x : rename.
Arguments runitor {C} M x : rename.
Arguments runitor_inv {C} M x : rename.
Arguments associator {C} M x y z : rename.
Arguments associator_inv {C} M x y z : rename.
Arguments lunitor_nat {C} M {x y} f : rename.
Arguments lunitor_sect {C} M x : rename.
Arguments lunitor_retr {C} M x : rename.
Arguments runitor_nat {C} M {x y} f : rename.
Arguments runitor_sect {C} M x : rename.
Arguments runitor_retr {C} M x : rename.
Arguments associator_nat_l {C} M x y {z z'} h : rename.
Arguments associator_nat_r {C} M {x x'} y z f : rename.
Arguments associator_nat_lr {C} M x {y y'} z g : rename.
Arguments associator_sect {C} M x y z : rename.
Arguments associator_retr {C} M x y z : rename.
Arguments triangle {C} M x y : rename.
Arguments pentagon {C} M w x y z : rename.

(** * 2. The tensor of morphisms *)

Section TensorMor.

  Context {C : PreCategory} (M : Monoidal C).

  Definition tensor_mor {x x' y y' : C} (f : hom x x') (g : hom y y')
    : hom (tensor M x y) (tensor M x' y')
    := cat_comp (rwhisker M y f) (lwhisker M x' g).

  Example tensor_mor_unfold {x x' y y' : C} (f : hom x x') (g : hom y y')
    : tensor_mor f g = cat_comp (rwhisker M y f) (lwhisker M x' g) := idpath.

  Lemma tensor_mor_alt {x x' y y' : C} (f : hom x x') (g : hom y y')
    : tensor_mor f g = cat_comp (lwhisker M x g) (rwhisker M y' f).
  Proof. exact (whisker_exchange M f g). Qed.

  Lemma tensor_mor_id (x y : C) : tensor_mor (cat_id x) (cat_id y) = cat_id (tensor M x y).
  Proof.
    unfold tensor_mor. rewrite (rwhisker_id M), (lwhisker_id M). exact (id_left _).
  Qed.

  Lemma tensor_mor_comp {x1 x2 x3 y1 y2 y3 : C} (f1 : hom x1 x2) (f2 : hom x2 x3)
    (g1 : hom y1 y2) (g2 : hom y2 y3)
    : tensor_mor (cat_comp f1 f2) (cat_comp g1 g2)
      = cat_comp (tensor_mor f1 g1) (tensor_mor f2 g2).
  Proof.
    unfold tensor_mor. rewrite (rwhisker_comp M), (lwhisker_comp M).
    refine (assoc' _ _ _ @ _ @ assoc _ _ _). apply ap.
    refine (assoc _ _ _ @ _ @ assoc' _ _ _). apply (ap (fun w => cat_comp w _)).
    exact (whisker_exchange M f2 g1).
  Qed.

  Lemma tensor_mor_lwhisker (x : C) {y y' : C} (g : hom y y')
    : tensor_mor (cat_id x) g = lwhisker M x g.
  Proof. unfold tensor_mor. rewrite (rwhisker_id M). exact (id_left _). Qed.

  Lemma tensor_mor_rwhisker {x x' : C} (y : C) (f : hom x x')
    : tensor_mor f (cat_id y) = rwhisker M y f.
  Proof. unfold tensor_mor. rewrite (lwhisker_id M). exact (id_right _). Qed.

  (** * 3. The structure isomorphisms *)

  Definition lunitor_iso (x : C) : Iso (tensor M (mon_unit M) x) x
    := Build_Iso C _ _ (lunitor M x)
         (Build_IsIso C _ _ _ (lunitor_inv M x) (lunitor_sect M x) (lunitor_retr M x)).

  Definition runitor_iso (x : C) : Iso (tensor M x (mon_unit M)) x
    := Build_Iso C _ _ (runitor M x)
         (Build_IsIso C _ _ _ (runitor_inv M x) (runitor_sect M x) (runitor_retr M x)).

  Definition associator_iso (x y z : C)
    : Iso (tensor M (tensor M x y) z) (tensor M x (tensor M y z))
    := Build_Iso C _ _ (associator M x y z)
         (Build_IsIso C _ _ _ (associator_inv M x y z) (associator_sect M x y z)
            (associator_retr M x y z)).

  Example associator_iso_inv (x y z : C)
    : iso_inv (iso_is_iso (associator_iso x y z)) = associator_inv M x y z := idpath.

  Lemma lunitor_inv_nat {x y : C} (f : hom x y)
    : cat_comp (lunitor_inv M x) (lwhisker M (mon_unit M) f) = cat_comp f (lunitor_inv M y).
  Proof.
    refine ((id_right (cat_comp (lunitor_inv M x) (lwhisker M (mon_unit M) f)))^ @ _).
    refine (ap (cat_comp _) (lunitor_sect M y)^ @ assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) (assoc' _ _ _ @ ap (cat_comp _) (lunitor_nat M f) @ assoc _ _ _) @ _).
    refine (ap (fun w => cat_comp (cat_comp w f) _) (lunitor_retr M x) @ _).
    exact (ap (fun w => cat_comp w _) (id_left f)).
  Qed.

  Lemma runitor_inv_nat {x y : C} (f : hom x y)
    : cat_comp (runitor_inv M x) (rwhisker M (mon_unit M) f) = cat_comp f (runitor_inv M y).
  Proof.
    refine ((id_right (cat_comp (runitor_inv M x) (rwhisker M (mon_unit M) f)))^ @ _).
    refine (ap (cat_comp _) (runitor_sect M y)^ @ assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) (assoc' _ _ _ @ ap (cat_comp _) (runitor_nat M f) @ assoc _ _ _) @ _).
    refine (ap (fun w => cat_comp (cat_comp w f) _) (runitor_retr M x) @ _).
    exact (ap (fun w => cat_comp w _) (id_left f)).
  Qed.

End TensorMor.
