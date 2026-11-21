(** Eilenberg–Moore algebras of a relative monad. For a relative monad
    [T] on [J : C -> D], an algebra is an object [X] of [D] with, for
    every [f : J c -> X], a map [χ f : T c -> X] such that
    [η_c · χ f = f] and [χ (k · χ f) = k* · χ f] for
    [k : J c -> T d]. A map of algebras is [h : X -> Y] with
    [χ f · h = υ (f · h)]. They form a precategory, composed in [D]. The
    free algebra on [c] is [T c] with [χ k = k*].

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, Definition
    2.11 and the paragraph after it (page 8), the composites written in
    diagrammatic order; the free algebra is the object part of the
    left adjoint of the Eilenberg–Moore relative adjunction there.

    Contents:
    1. Algebras
    2. Maps of algebras
    3. The precategory of algebras
    4. Free algebras

    Layer: Categories.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor RelativeMonad.

Section RelEM.

  Context `{Funext} {C D : PreCategory} {J : Functor C D} (T : RelMonad J).

  (** * 1. Algebras *)

  Record RelEMAlg := {
    remalg_carrier : D ;
    remalg_act : forall c : C, hom (J c) remalg_carrier -> hom (T c) remalg_carrier ;
    remalg_unit : forall (c : C) (f : hom (J c) remalg_carrier),
      cat_comp (r_eta T c) (remalg_act c f) = f ;
    remalg_bind : forall (c d : C) (k : hom (J c) (T d)) (f : hom (J d) remalg_carrier),
      remalg_act c (cat_comp k (remalg_act d f)) = cat_comp (r_bind T k) (remalg_act d f) }.

  Arguments remalg_act _ {c} f.

  (** * 2. Maps of algebras *)

  Definition IsRelEMMor (X Y : RelEMAlg) (h : hom (remalg_carrier X) (remalg_carrier Y)) : Type
    := forall (c : C) (f : hom (J c) (remalg_carrier X)),
         cat_comp (remalg_act X f) h = remalg_act Y (cat_comp f h).

  Global Instance ishprop_isrelemmor (X Y : RelEMAlg) h : IsHProp (IsRelEMMor X Y h).
  Proof. unfold IsRelEMMor. exact _. Qed.

  Definition RelEMMor (X Y : RelEMAlg) : Type
    := {h : hom (remalg_carrier X) (remalg_carrier Y) & IsRelEMMor X Y h}.

  Definition path_relemmor {X Y : RelEMAlg} (h h' : RelEMMor X Y) (p : h.1 = h'.1) : h = h'
    := path_sigma_hprop h h' p.

  Definition relemmor_id (X : RelEMAlg) : RelEMMor X X.
  Proof.
    refine (cat_id _; _). intros c f.
    exact (id_right _ @ ap (remalg_act X) (id_right f)^).
  Defined. (* data: the identity of the precategory *)

  Example relemmor_id_mor (X : RelEMAlg) : (relemmor_id X).1 = cat_id (remalg_carrier X)
    := idpath.

  Definition relemmor_comp {X Y Z : RelEMAlg} (h : RelEMMor X Y) (h' : RelEMMor Y Z)
    : RelEMMor X Z.
  Proof.
    refine (cat_comp h.1 h'.1; _). intros c f.
    refine (assoc _ _ _ @ ap (fun w => cat_comp w h'.1) (h.2 c f) @ h'.2 c _ @ _).
    exact (ap (remalg_act Z) (assoc' _ _ _)).
  Defined. (* data: the composition of the precategory *)

  Example relemmor_comp_mor {X Y Z : RelEMAlg} (h : RelEMMor X Y) (h' : RelEMMor Y Z)
    : (relemmor_comp h h').1 = cat_comp h.1 h'.1
    := idpath.

  (** * 3. The precategory of algebras *)

  #[local] Instance hom_relem : Hom RelEMAlg := RelEMMor.
  #[local] Instance catid_relem : CatId RelEMAlg := relemmor_id.
  #[local] Instance catcomp_relem : CatComp RelEMAlg := @relemmor_comp.

  #[local] Instance isprecategory_relem : IsPreCategory RelEMAlg.
  Proof.
    snapply Build_IsPreCategory.
    - intros X Y. unfold hom, hom_relem, RelEMMor. exact _.
    - intros X Y h. apply path_relemmor. exact (id_left _).
    - intros X Y h. apply path_relemmor. exact (id_right _).
    - intros W X Y Z h h' h''. apply path_relemmor. exact (assoc _ _ _).
  Qed.

  Definition relem_precategory : PreCategory := Build_PreCategory RelEMAlg _ _ _ _.

  Example relem_precategory_comp {X Y Z : RelEMAlg} (h : RelEMMor X Y) (h' : RelEMMor Y Z)
    : (@cat_comp relem_precategory _ _ X Y Z h h').1 = cat_comp h.1 h'.1
    := idpath.

  (** * 4. Free algebras *)

  Definition free_relemalg (c : C) : RelEMAlg.
  Proof.
    refine (Build_RelEMAlg (T c) (fun d k => r_bind T k) _ _).
    - intros d k. exact (r_eta_bind T k).
    - intros b d k l. exact (r_bind_bind T k l)^.
  Defined. (* data: its action is computed with *)

  Example free_relemalg_act (c d : C) (k : hom (J d) (T c))
    : remalg_act (free_relemalg c) k = r_bind T k
    := idpath.

End RelEM.

Arguments remalg_carrier {C D J T} _.
Arguments remalg_act {C D J T} _ {c} f.
Arguments remalg_unit {C D J T} _ {c} f.
Arguments remalg_bind {C D J T} _ {c d} k f.
