(** Paths between functors: two functors are equal when their actions
    on objects agree pointwise and the agreement commutes with their
    actions on morphisms through [idtomor]; conversely a path of
    functors gives such a square. The unit and associativity laws of
    functor composition hold as paths.

    Re-proved from Coq-HoTT Categories.Functor.Paths
    ([path_functor_uncurried], [path_functor]) and
    Categories.Functor.Composition.Laws ([left_identity],
    [right_identity], [associativity]); Jason Gross. The morphism part of
    the path is a square of [idtomor]s, where Coq-HoTT transports the
    morphism action along the path of object actions.

    Contents:
    1. A path of functors from a pointwise object path and a square
    2. The square of a path of functors
    3. The laws of composition as paths
    4. Paths in a functor precategory

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Functor.Paths,
    Functor.Composition.Laws; commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    334 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory.

(** * 1. A path of functors from a pointwise object path and a square *)

Section PathFunctor.

  Context `{Funext} {C D : PreCategory}.

  (** Two functors with the same action on objects are equal when
      their actions on morphisms agree. *)
  Local Lemma path_functor_fobj (fo : C -> D)
    (fm gm : forall a b : C, hom a b -> hom (fo a) (fo b))
    (fi : forall a, fm a a (cat_id a) = cat_id (fo a))
    (gi : forall a, gm a a (cat_id a) = cat_id (fo a))
    (fc : forall a b c (f : hom a b) (g : hom b c),
        fm a c (cat_comp f g) = cat_comp (fm a b f) (fm b c g))
    (gc : forall a b c (f : hom a b) (g : hom b c),
        gm a c (cat_comp f g) = cat_comp (gm a b f) (gm b c g))
    (q : forall a b (f : hom a b), fm a b f = gm a b f)
    : {r : Build_Functor C D fo fm fi fc = Build_Functor C D fo gm gi gc
       & ap fobj r = idpath}.
  Proof.
    assert (e : fm = gm).
    { apply path_forall; intro a; apply path_forall; intro b;
        apply path_forall; intro f. exact (q a b f). }
    destruct e.
    destruct (path_ishprop fi gi), (path_ishprop fc gc).
    exists idpath. reflexivity.
  Qed.

  (** The general form: object paths [p] and the squares
      [F f ∘ p b = p a ∘ G f], with a path of functors whose action on
      objects is [p]. *)
  Local Lemma path_functor_sig (F G : Functor C D) (p : forall a, F a = G a)
    (q : forall a b (f : hom a b),
        cat_comp (fmor F f) (idtomor (p b)) = cat_comp (idtomor (p a)) (fmor G f))
    : {r : F = G & forall a, ap10 (ap fobj r) a = p a}.
  Proof.
    destruct F as [fo fm fi fc], G as [go gm gi gc]; cbn in *.
    revert p q. refine (equiv_ind (@apD10 _ _ fo go) (fun p => _ -> _) _).
    intro e. destruct e. intro q.
    destruct (path_functor_fobj fo fm gm fi gi fc gc
                (fun a b f => (id_right _)^ @ q a b f @ id_left _)) as [r hr].
    exists r. intro a. exact (ap (fun e => ap10 e a) hr).
  Qed.

  Definition path_functor (F G : Functor C D) (p : forall a, F a = G a)
    (q : forall a b (f : hom a b),
        cat_comp (fmor F f) (idtomor (p b)) = cat_comp (idtomor (p a)) (fmor G f))
    : F = G
    := (path_functor_sig F G p q).1.

  Lemma ap_fobj_path_functor (F G : Functor C D) (p : forall a, F a = G a)
    (q : forall a b (f : hom a b),
        cat_comp (fmor F f) (idtomor (p b)) = cat_comp (idtomor (p a)) (fmor G f))
    (a : C)
    : ap10 (ap fobj (path_functor F G p q)) a = p a.
  Proof. exact ((path_functor_sig F G p q).2 a). Qed.

(** * 2. The square of a path of functors *)

  (** A path of functors gives the squares of [path_functor] back. *)
  Lemma fmor_path_functor {F G : Functor C D} (r : F = G) {a b : C} (f : hom a b)
    : cat_comp (fmor F f) (idtomor (ap10 (ap fobj r) b))
      = cat_comp (idtomor (ap10 (ap fobj r) a)) (fmor G f).
  Proof. destruct r. exact (id_right _ @ (id_left _)^). Qed.

End PathFunctor.

(** [path_functor_by p] applies [path_functor] with the object paths
    [p], leaving the squares. *)
Tactic Notation "path_functor_by" uconstr(p) :=
  match goal with |- ?F = ?G => refine (path_functor F G p _) end.

(** For functors that agree on objects by conversion, [path_functor_refl]
    leaves the agreement on morphisms as the goal. *)
Ltac path_functor_refl :=
  match goal with |- ?F = ?G =>
    refine (path_functor F G (fun _ => idpath) _); intros ? ? ?;
    refine (id_right _ @ _ @ (id_left _)^)
  end.

(** * 3. The laws of composition as paths *)

Section Laws.

  Context `{Funext}.

  Lemma functor_compose_id_left {C D : PreCategory} (F : Functor C D)
    : functor_compose (functor_identity C) F = F.
  Proof. path_functor_refl. reflexivity. Qed.

  Lemma functor_compose_id_right {C D : PreCategory} (F : Functor C D)
    : functor_compose F (functor_identity D) = F.
  Proof. path_functor_refl. reflexivity. Qed.

  Lemma functor_compose_assoc {B C D E : PreCategory} (F : Functor B C) (G : Functor C D)
    (K : Functor D E)
    : functor_compose F (functor_compose G K) = functor_compose (functor_compose F G) K.
  Proof. path_functor_refl. reflexivity. Qed.

End Laws.

(** * 4. Paths in a functor precategory *)

(** The components of [idtomor] along a path of functors are the
    [idtomor]s of its object paths; for [path_functor], of the given ones. *)
Lemma idtomor_functor_component `{Funext} {C D : PreCategory} {F G : Functor C D} (r : F = G)
  (a : C)
  : nt_component (idtomor (A := functor_precategory C D) r) a
    = idtomor (ap10 (ap fobj r) a).
Proof. destruct r. reflexivity. Qed.

Lemma idtomor_path_functor `{Funext} {C D : PreCategory} (F G : Functor C D)
  (p : forall a, F a = G a)
  (q : forall a b (f : hom a b),
      cat_comp (fmor F f) (idtomor (p b)) = cat_comp (idtomor (p a)) (fmor G f))
  (a : C)
  : nt_component (idtomor (A := functor_precategory C D) (path_functor F G p q)) a
    = idtomor (p a).
Proof. exact (idtomor_functor_component _ a @ ap idtomor (ap_fobj_path_functor F G p q a)). Qed.
