(** Monoidal precategories. A monoidal structure on [C] is
    skew-monoidal data ([SkewMonoidal]'s [SkewMonoidalData]: a tensor
    [x ⊗ y] of objects, whiskerings [x ⊗ g] and [f ⊗ y] of morphisms that
    are functorial and commute past each other, a unit object [I], and
    natural maps [λ_x : I ⊗ x -> x], [ρ_x : x -> x ⊗ I] and
    [(x ⊗ y) ⊗ z -> x ⊗ (y ⊗ z)]) whose three maps have two-sided
    inverses, subject to the triangle and pentagon identities. The right
    unitor [x ⊗ I -> x] is the inverse of the data's [ρ]. The data and
    its laws keep their monoidal names ([tensor], [lunitor],
    [associator_nat_l], ...). The skew-monoidal laws are theorems
    ([MonoidalCoherence]'s [monoidal_skew]), so they are not fields.
    The tensor [f ⊗ g] of morphisms is [(f ⊗ y) · (x' ⊗ g)]; it
    preserves identities and composition, and the unitors and
    associator are isomorphisms.

    Translated from UniMath CategoryTheory.Monoidal.Categories
    ([monoidal_data], [monoidal_laws], [monoidal], [triangle_identity],
    [pentagon_identity], section 1; [tensor_mor_left],
    [tensor_mor_right], [tensor_id_id], [tensor_comp_mor], section 7,
    stated there for the bundled [monoidal_cat]) and
    Monoidal.WhiskeredBifunctors
    ([bifunctor_leftidax], [bifunctor_leftcompax],
    [functoronmorphisms_are_equal], [functoronmorphisms1]; the modules
    name no author) into the Coq-HoTT foundation; one record with the
    laws as fields in place of the displayed structure of sigma types,
    over the skew-monoidal data since 2026-10-21 (known defect S7-7).

    Contents:
    1. Monoidal structures; the monoidal names
    2. The tensor of morphisms
    3. The structure isomorphisms

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Monoidal.Categories,
    with Monoidal.WhiskeredBifunctors; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 2796 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Iso SkewMonoidal.

(** * 1. Monoidal structures *)

(** Skew-monoidal data whose unitors and associator have two-sided
    inverses, with Mac Lane's triangle and pentagon. The data's [ρ] runs
    [x -> x ⊗ I]; the right unitor [runitor] is its inverse. *)
Record Monoidal (C : PreCategory) := {
  mon_data :> SkewMonoidalData C ;
  lunitor_inv : forall x : C, hom x (sk_tensor mon_data (sk_unit mon_data) x) ;
  runitor : forall x : C, hom (sk_tensor mon_data x (sk_unit mon_data)) x ;
  associator_inv : forall x y z : C,
    hom (sk_tensor mon_data x (sk_tensor mon_data y z)) (sk_tensor mon_data (sk_tensor mon_data x y) z) ;
  mon_lunitor_sect : forall x : C, cat_comp (sk_lunitor mon_data x) (lunitor_inv x) = cat_id _ ;
  mon_lunitor_retr : forall x : C, cat_comp (lunitor_inv x) (sk_lunitor mon_data x) = cat_id x ;
  mon_runitor_sect : forall x : C, cat_comp (runitor x) (sk_runitor mon_data x) = cat_id _ ;
  mon_runitor_retr : forall x : C, cat_comp (sk_runitor mon_data x) (runitor x) = cat_id x ;
  mon_associator_sect : forall x y z : C,
    cat_comp (sk_associator mon_data x y z) (associator_inv x y z) = cat_id _ ;
  mon_associator_retr : forall x y z : C,
    cat_comp (associator_inv x y z) (sk_associator mon_data x y z) = cat_id _ ;
  mon_triangle : forall x y : C,
    cat_comp (sk_associator mon_data x (sk_unit mon_data) y) (sk_lwhisker mon_data x (sk_lunitor mon_data y))
    = sk_rwhisker mon_data y (runitor x) ;
  mon_pentagon : forall w x y z : C,
    cat_comp (cat_comp (sk_rwhisker mon_data z (sk_associator mon_data w x y))
                (sk_associator mon_data w (sk_tensor mon_data x y) z))
      (sk_lwhisker mon_data w (sk_associator mon_data x y z))
    = cat_comp (sk_associator mon_data (sk_tensor mon_data w x) y z)
        (sk_associator mon_data w x (sk_tensor mon_data y z)) }.

Arguments mon_data {C} M : rename.
Arguments lunitor_inv {C} M x : rename.
Arguments runitor {C} M x : rename.
Arguments associator_inv {C} M x y z : rename.
Arguments mon_lunitor_sect {C} M x : rename.
Arguments mon_lunitor_retr {C} M x : rename.
Arguments mon_runitor_sect {C} M x : rename.
Arguments mon_runitor_retr {C} M x : rename.
Arguments mon_associator_sect {C} M x y z : rename.
Arguments mon_associator_retr {C} M x y z : rename.
Arguments mon_triangle {C} M x y : rename.
Arguments mon_pentagon {C} M w x y z : rename.

(** The data and its laws under the monoidal names. *)
Section Names.

  Context {C : PreCategory} (M : Monoidal C).

  Definition tensor : C -> C -> C := sk_tensor M.
  Definition lwhisker (x : C) {y y' : C} (g : hom y y') : hom (tensor x y) (tensor x y')
    := sk_lwhisker M x g.
  Definition rwhisker {x x' : C} (y : C) (f : hom x x') : hom (tensor x y) (tensor x' y)
    := sk_rwhisker M y f.
  Definition mon_unit : C := sk_unit M.
  Definition lunitor (x : C) : hom (tensor mon_unit x) x := sk_lunitor M x.
  Definition runitor_inv (x : C) : hom x (tensor x mon_unit) := sk_runitor M x.
  Definition associator (x y z : C) : hom (tensor (tensor x y) z) (tensor x (tensor y z))
    := sk_associator M x y z.

  Lemma lwhisker_id (x y : C) : lwhisker x (cat_id y) = cat_id (tensor x y).
  Proof. exact (sk_lwhisker_id M x y). Qed.
  Lemma rwhisker_id (x y : C) : rwhisker y (cat_id x) = cat_id (tensor x y).
  Proof. exact (sk_rwhisker_id M x y). Qed.
  Lemma lwhisker_comp (x : C) {y1 y2 y3 : C} (g1 : hom y1 y2) (g2 : hom y2 y3)
    : lwhisker x (cat_comp g1 g2) = cat_comp (lwhisker x g1) (lwhisker x g2).
  Proof. exact (sk_lwhisker_comp M x g1 g2). Qed.
  Lemma rwhisker_comp {x1 x2 x3 : C} (y : C) (f1 : hom x1 x2) (f2 : hom x2 x3)
    : rwhisker y (cat_comp f1 f2) = cat_comp (rwhisker y f1) (rwhisker y f2).
  Proof. exact (sk_rwhisker_comp M y f1 f2). Qed.
  Lemma whisker_exchange {x x' y y' : C} (f : hom x x') (g : hom y y')
    : cat_comp (rwhisker y f) (lwhisker x' g) = cat_comp (lwhisker x g) (rwhisker y' f).
  Proof. exact (sk_whisker_exchange M f g). Qed.

  Lemma lunitor_nat {x y : C} (f : hom x y)
    : cat_comp (lwhisker mon_unit f) (lunitor y) = cat_comp (lunitor x) f.
  Proof. exact (sk_lunitor_nat M f). Qed.
  Lemma lunitor_sect (x : C) : cat_comp (lunitor x) (lunitor_inv M x) = cat_id _.
  Proof. exact (mon_lunitor_sect M x). Qed.
  Lemma lunitor_retr (x : C) : cat_comp (lunitor_inv M x) (lunitor x) = cat_id x.
  Proof. exact (mon_lunitor_retr M x). Qed.
  Lemma runitor_sect (x : C) : cat_comp (runitor M x) (runitor_inv x) = cat_id _.
  Proof. exact (mon_runitor_sect M x). Qed.
  Lemma runitor_retr (x : C) : cat_comp (runitor_inv x) (runitor M x) = cat_id x.
  Proof. exact (mon_runitor_retr M x). Qed.
  Lemma associator_nat_l (x y : C) {z z' : C} (h : hom z z')
    : cat_comp (associator x y z) (lwhisker x (lwhisker y h))
      = cat_comp (lwhisker (tensor x y) h) (associator x y z').
  Proof. exact (sk_associator_nat_l M x y h). Qed.
  Lemma associator_nat_r {x x' : C} (y z : C) (f : hom x x')
    : cat_comp (associator x y z) (rwhisker (tensor y z) f)
      = cat_comp (rwhisker z (rwhisker y f)) (associator x' y z).
  Proof. exact (sk_associator_nat_r M y z f). Qed.
  Lemma associator_nat_lr (x : C) {y y' : C} (z : C) (g : hom y y')
    : cat_comp (associator x y z) (lwhisker x (rwhisker z g))
      = cat_comp (rwhisker z (lwhisker x g)) (associator x y' z).
  Proof. exact (sk_associator_nat_lr M x z g). Qed.
  Lemma associator_sect (x y z : C)
    : cat_comp (associator x y z) (associator_inv M x y z) = cat_id _.
  Proof. exact (mon_associator_sect M x y z). Qed.
  Lemma associator_retr (x y z : C)
    : cat_comp (associator_inv M x y z) (associator x y z) = cat_id _.
  Proof. exact (mon_associator_retr M x y z). Qed.
  Lemma triangle (x y : C)
    : cat_comp (associator x mon_unit y) (lwhisker x (lunitor y)) = rwhisker y (runitor M x).
  Proof. exact (mon_triangle M x y). Qed.
  Lemma pentagon (w x y z : C)
    : cat_comp (cat_comp (rwhisker z (associator w x y)) (associator w (tensor x y) z))
        (lwhisker w (associator x y z))
      = cat_comp (associator (tensor w x) y z) (associator w x (tensor y z)).
  Proof. exact (mon_pentagon M w x y z). Qed.

  (** The right unitor's inverse is natural as the data's [ρ] is; the
      right unitor is natural by cancelling it. *)
  Lemma runitor_inv_nat {x y : C} (f : hom x y)
    : cat_comp (runitor_inv x) (rwhisker mon_unit f) = cat_comp f (runitor_inv y).
  Proof. exact (sk_runitor_nat M f)^. Qed.

  Lemma runitor_nat {x y : C} (f : hom x y)
    : cat_comp (rwhisker mon_unit f) (runitor M y) = cat_comp (runitor M x) f.
  Proof.
    refine ((id_left (cat_comp (rwhisker mon_unit f) (runitor M y)))^ @ _).
    refine (ap (fun w => cat_comp w _) (runitor_sect x)^ @ assoc' _ _ _ @ _).
    refine (ap (cat_comp _) (assoc _ _ _ @ ap (fun w => cat_comp w _) (runitor_inv_nat f) @ assoc' _ _ _) @ _).
    refine (ap (fun w => cat_comp _ (cat_comp f w)) (runitor_retr y) @ _).
    exact (ap (cat_comp _) (id_right f)).
  Qed.

End Names.

Arguments tensor {C} M x y : rename.
Arguments lwhisker {C} M x {y y'} g : rename.
Arguments rwhisker {C} M {x x'} y f : rename.
Arguments mon_unit {C} M : rename.
Arguments lunitor {C} M x : rename.
Arguments runitor_inv {C} M x : rename.
Arguments associator {C} M x y z : rename.

(** The monoidal names unfold to the shared data. *)
Example tensor_data {C : PreCategory} (M : Monoidal C) (x y : C)
  : tensor M x y = sk_tensor (mon_data M) x y := idpath.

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

End TensorMor.
