(** Monads on a precategory. A monad is an endofunctor [T] with natural
    transformations [η : 1 => T] and [μ : T T => T] such that
    [η_(T c) · μ_c] and [T η_c · μ_c] are identities and
    [T μ_c · μ_c = μ_(T c) · μ_c]. Its bind sends [f : a -> T b] to
    [T f · μ_b : T a -> T b]; then [η_a · bind f = f],
    [bind η_a = 1] and [bind f · bind g = bind (f · bind g)]. The
    identity functor is a monad, and an adjunction [F ⊣ G] gives the
    monad [G F] with unit the unit of the adjunction and multiplication
    [G ε F], its laws the triangle identities and naturality of [ε].

    Translated from UniMath CategoryTheory.Monads.Monads ([Monad], [μ],
    [η], [Monad_law1], [Monad_law2], [Monad_law3], [bind], [η_bind],
    [bind_η], [bind_bind], [Monad_from_adjunction]; Benedikt Ahrens,
    Anders Mörtberg, Ralph Matthes) into the Coq-HoTT foundation;
    reproved onto a record with the laws as fields, not a displayed
    category over the endofunctors.

    Contents:
    1. The record [Monad]
    2. Bind
    3. The identity monad
    4. The monad of an adjunction

    Layer: Categories.
    Dependencies: Category, Functor, NaturalTransformation, Adjunction;
    Hierarchy Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Adjunction.

(** * 1. The record [Monad] *)

Record Monad (C : PreCategory) := {
  monad_functor :> Functor C C ;
  monad_unit : NatTrans (functor_identity C) monad_functor ;
  monad_mult : NatTrans (functor_compose monad_functor monad_functor) monad_functor ;
  monad_law1 : forall c : C,
    cat_comp (monad_unit (monad_functor c)) (monad_mult c) = cat_id (monad_functor c) ;
  monad_law2 : forall c : C,
    cat_comp (fmor monad_functor (monad_unit c)) (monad_mult c) = cat_id (monad_functor c) ;
  monad_law3 : forall c : C,
    cat_comp (fmor monad_functor (monad_mult c)) (monad_mult c)
    = cat_comp (monad_mult (monad_functor c)) (monad_mult c) }.

Arguments monad_functor {C} _.
Arguments monad_unit {C} _.
Arguments monad_mult {C} _.
Arguments monad_law1 {C} _ _.
Arguments monad_law2 {C} _ _.
Arguments monad_law3 {C} _ _.

(** * 2. Bind *)

Section Bind.

  Context {C : PreCategory} (T : Monad C).

  Definition bind {a b : C} (f : hom a (T b)) : hom (T a) (T b)
    := cat_comp (fmor T f) (monad_mult T b).

  Example bind_unfold {a b : C} (f : hom a (T b)) : bind f = cat_comp (fmor T f) (monad_mult T b)
    := idpath.

  Lemma unit_bind {a b : C} (f : hom a (T b)) : cat_comp (monad_unit T a) (bind f) = f.
  Proof.
    unfold bind. refine (assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) (nt_natural (monad_unit T) f)^ @ _).
    refine (assoc' _ _ _ @ ap (cat_comp f) (monad_law1 T b) @ id_right f).
  Qed.

  Lemma bind_unit (a : C) : bind (monad_unit T a) = cat_id (T a).
  Proof. exact (monad_law2 T a). Qed.

  Lemma bind_bind {a b c : C} (f : hom a (T b)) (g : hom b (T c))
    : cat_comp (bind f) (bind g) = bind (cat_comp f (bind g)).
  Proof.
    unfold bind. rewrite !fmor_comp.
    refine (assoc' _ _ _ @ _). refine (_ @ assoc _ _ _).
    apply ap. refine (assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) (nt_natural (monad_mult T) g)^ @ _).
    refine (assoc' _ _ _ @ _). refine (_ @ assoc _ _ _).
    apply ap. exact (monad_law3 T c)^.
  Qed.

End Bind.

(** * 3. The identity monad *)

Definition identity_monad (C : PreCategory) : Monad C.
Proof.
  snapply (Build_Monad C (functor_identity C) (nattrans_id _) (nattrans_id _)).
  - intro c. exact (id_left _).
  - intro c. exact (id_left _).
  - intro c. reflexivity.
Defined. (* data: its value is computed with *)

Example identity_monad_bind (C : PreCategory) (a b : C) (f : hom a b)
  : bind (identity_monad C) f = cat_comp f (cat_id b) := idpath.

(** * 4. The monad of an adjunction *)

Section FromAdjunction.

  Context {C D : PreCategory} {F : Functor C D} {G : Functor D C} (A : Adjunction F G).

  Definition adjunction_mult
    : NatTrans (functor_compose (functor_compose F G) (functor_compose F G)) (functor_compose F G).
  Proof.
    snapply (Build_NatTrans C C (functor_compose (functor_compose F G) (functor_compose F G))
               (functor_compose F G) (fun c => fmor G (adj_counit A (F c)))).
    intros a b f. cbn.
    refine ((fmor_comp G _ _)^ @ _ @ fmor_comp G _ _). apply ap.
    exact (nt_natural (adj_counit A) (fmor F f)).
  Defined. (* data: its value is computed with *)

  Definition adjunction_monad : Monad C.
  Proof.
    snapply (Build_Monad C (functor_compose F G) (adj_unit A) adjunction_mult).
    - intro c. exact (adj_triangle_r A (F c)).
    - intro c. cbn. refine ((fmor_comp G _ _)^ @ _ @ fmor_id G _).
      apply ap. exact (adj_triangle_l A c).
    - intro c. cbn. refine ((fmor_comp G _ _)^ @ _ @ fmor_comp G _ _). apply ap.
      exact (nt_natural (adj_counit A) (adj_counit A (F c))).
  Defined. (* data: its value is computed with *)

  Example adjunction_monad_mult (c : C)
    : monad_mult adjunction_monad c = fmor G (adj_counit A (F c)) := idpath.

End FromAdjunction.
