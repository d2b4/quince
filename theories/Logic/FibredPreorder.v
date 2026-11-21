(** The fibre preorders of a functor [p : E -> B]. An object of the
    fibre over [b] is an object [e] of [E] with a path [p e = b]
    ([FibreOver]); [x] lies below [y] over a map [u : a -> b] of the
    base ([fpo_le_over]) when there merely is a morphism [x -> y] of
    [E] over [u], read through the two paths. The fibre order is the
    order over the identity ([fpo_le]); it is a preorder, and the
    orders over maps compose ([fpo_le_over_trans]). A fibration has
    preordered fibres when its morphisms over each map form a
    proposition ([IsFibredPreorder]). A cleaving gives reindexing
    [u^*] ([fpo_rx]), the domain of the chosen cartesian lift, and
    [x ≤ u^* y] holds iff [x] lies below [y] over [u]
    ([fpo_rx_adj]), so the fibres with reindexing form an indexed
    preorder ([fpo_indexed]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), the fibre over an object, pp. 26-27, and
    Definition 1.1.3, p. 27 (fibrations), and the preordered fibres of
    Definition
    4.2.1, p. 233, which a regular fibration has. Jacobs's fibre
    category over [b] has the objects with [p e = b] on the nose and
    the morphisms over the identity; here the path is part of the
    object, as in [Categories/Fibration]'s [CartesianLift], and the
    order is the propositional truncation of the morphisms, so the
    fibre is a preorder whether or not [p] has preordered fibres.

    Contents:
    1. Fibres and the order over a map
    2. Reindexing along a cleaving
    3. The indexed preorder of a cloven fibration
    4. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category Functor CartesianMorphism Fibration.
From Quince.Logic Require Import Hyperdoctrine.

Local Open Scope hierarchy_scope.

(** * 1. Fibres and the order over a map *)

Section Fibres.

  Context {E B : PreCategory} (p : Functor E B).

  (** An object of [E] with a path from its image to [b]. *)
  Definition FibreOver (b : B) : Type := {e : E & p e = b}.

  (** [u] read as a map between the images of [x] and [y]. *)
  Definition fpo_base {a b : B} (x : FibreOver a) (y : FibreOver b) (u : hom a b)
    : hom (p x.1) (p y.1)
    := cat_comp (idtomor x.2) (cat_comp u (idtomor y.2^)).

  (** The morphisms of [E] from [x] to [y] over [u]. *)
  Definition fpo_hom {a b : B} (u : hom a b) (x : FibreOver a) (y : FibreOver b) : Type
    := {g : hom x.1 y.1 & fmor p g = fpo_base x y u}.

  Definition fpo_le_over {a b : B} (u : hom a b) (x : FibreOver a) (y : FibreOver b) : Type
    := merely (fpo_hom u x y).

  Global Instance fpo_le (b : B) : Le (FibreOver b) := fpo_le_over (cat_id b).

  (** A functor has preordered fibres when its morphisms over each map
      of the base form a proposition, that is, when it is faithful. *)
  Definition IsFibredPreorder : Type
    := forall (e e' : E) (u : hom (p e) (p e')), IsHProp {g : hom e e' & fmor p g = u}.

  Lemma fpo_base_comp {a b c : B} (x : FibreOver a) (y : FibreOver b) (z : FibreOver c)
    (u : hom a b) (v : hom b c)
    : cat_comp (fpo_base x y u) (fpo_base y z v) = fpo_base x z (cat_comp u v).
  Proof.
    destruct x as [ex qx], y as [ey qy], z as [ez qz]. destruct qx, qy, qz.
    unfold fpo_base; cbn. rewrite !id_left, !id_right. reflexivity.
  Qed.

  Lemma fpo_base_id {a : B} (x : FibreOver a) : fpo_base x x (cat_id a) = cat_id (p x.1).
  Proof.
    destruct x as [e q]. destruct q. unfold fpo_base; cbn. rewrite !id_left. reflexivity.
  Qed.

  Lemma fpo_le_over_refl {a : B} (x : FibreOver a) : fpo_le_over (cat_id a) x x.
  Proof. apply tr. exists (cat_id x.1). exact (fmor_id p _ @ (fpo_base_id x)^). Qed.

  Lemma fpo_le_over_trans {a b c : B} {u : hom a b} {v : hom b c}
    {x : FibreOver a} {y : FibreOver b} {z : FibreOver c}
    : fpo_le_over u x y -> fpo_le_over v y z -> fpo_le_over (cat_comp u v) x z.
  Proof.
    intros H K. strip_truncations. destruct H as [g pg], K as [k pk]. apply tr.
    exists (cat_comp g k).
    exact (fmor_comp p g k @ ap011 cat_comp pg pk @ fpo_base_comp x y z u v).
  Qed.

  Lemma fpo_le_over_path {a b : B} {u v : hom a b} {x : FibreOver a} {y : FibreOver b}
    : u = v -> fpo_le_over u x y -> fpo_le_over v x y.
  Proof. intros e. destruct e. exact idmap. Qed.

  (** The order over the identity, composed on either side. *)
  Lemma fpo_le_over_le {a b : B} {u : hom a b} {x x' : FibreOver a} {y : FibreOver b}
    : x ≤ x' -> fpo_le_over u x' y -> fpo_le_over u x y.
  Proof. intros H K. exact (fpo_le_over_path (id_left u) (fpo_le_over_trans H K)). Qed.

  Lemma fpo_le_le_over {a b : B} {u : hom a b} {x : FibreOver a} {y y' : FibreOver b}
    : fpo_le_over u x y -> y ≤ y' -> fpo_le_over u x y'.
  Proof. intros H K. exact (fpo_le_over_path (id_right u) (fpo_le_over_trans H K)). Qed.

  Global Instance fpo_preorder (b : B) : IsPreOrder (FibreOver b).
  Proof.
    split.
    - intros x y. exact _.
    - intros x. exact (fpo_le_over_refl x).
    - intros x y z H K. exact (fpo_le_over_path (id_left _) (fpo_le_over_trans H K)).
  Qed.

End Fibres.

Arguments fpo_base {E B} p {a b} x y u.
Arguments fpo_hom {E B} p {a b} u x y.
Arguments fpo_le_over {E B} p {a b} u x y.

(** * 2. Reindexing along a cleaving *)

Section Reindexing.

  Context {E B : PreCategory} {p : Functor E B} (cl : Cleaving p).

  (** The chosen cartesian lift of [u] at [y], with its base path. *)
  Definition fpo_lift {a b : B} (u : hom a b) (y : FibreOver p b)
    : CartesianLift p y.1 (cat_comp u (idtomor y.2^))
    := cl y.1 a (cat_comp u (idtomor y.2^)).

  Definition fpo_rx {a b : B} (u : hom a b) (y : FibreOver p b) : FibreOver p a
    := (cl_ob (fpo_lift u y); cl_base (fpo_lift u y)).

  Lemma fpo_rx_le_over {a b : B} (u : hom a b) (y : FibreOver p b)
    : fpo_le_over p u (fpo_rx u y) y.
  Proof. apply tr. exists (cl_mor (fpo_lift u y)). exact (cl_over (fpo_lift u y)). Qed.

  (** A morphism over [v ∘ u] factors through the cartesian lift of
      [u]. *)
  Lemma fpo_le_over_rx {c a b : B} (v : hom c a) (u : hom a b) {x : FibreOver p c}
    {y : FibreOver p b}
    : fpo_le_over p (cat_comp v u) x y -> fpo_le_over p v x (fpo_rx u y).
  Proof.
    intros H. strip_truncations. destruct H as [g pg]. apply tr.
    pose (L := fpo_lift u y).
    assert (q : fmor p g = cat_comp (fpo_base p x (fpo_rx u y) v) (fmor p (cl_mor L))).
    { refine (pg @ (fpo_base_comp p x (fpo_rx u y) y v u)^ @ _).
      exact (ap (cat_comp _) (cl_over L)^). }
    exists (cart_factor (cl_cart L) g _ q).
    exact (cart_factor_over (cl_cart L) g _ q).
  Qed.

  Lemma fpo_rx_adj {a b : B} (u : hom a b) (x : FibreOver p a) (y : FibreOver p b)
    : x ≤ fpo_rx u y <-> fpo_le_over p u x y.
  Proof.
    split.
    - intros H. exact (fpo_le_over_le p H (fpo_rx_le_over u y)).
    - intros H. exact (fpo_le_over_rx (cat_id a) u (fpo_le_over_path p (id_left u)^ H)).
  Qed.

  (** * 3. The indexed preorder of a cloven fibration *)

  Lemma fpo_rx_mono {a b : B} (f : hom a b) {x y : FibreOver p b}
    : x ≤ y -> fpo_rx f x ≤ fpo_rx f y.
  Proof.
    intros H. apply (snd (fpo_rx_adj f _ _)).
    exact (fpo_le_le_over p (fpo_rx_le_over f x) H).
  Qed.

  Lemma fpo_rx_comp_le {a b c : B} (f : hom a b) (g : hom b c) (x : FibreOver p c)
    : fpo_rx (cat_comp f g) x ≤ fpo_rx f (fpo_rx g x).
  Proof.
    apply (snd (fpo_rx_adj f _ _)). apply fpo_le_over_rx. exact (fpo_rx_le_over _ x).
  Qed.

  Lemma fpo_rx_le_comp {a b c : B} (f : hom a b) (g : hom b c) (x : FibreOver p c)
    : fpo_rx f (fpo_rx g x) ≤ fpo_rx (cat_comp f g) x.
  Proof.
    apply (snd (fpo_rx_adj _ _ _)).
    exact (fpo_le_over_trans p (fpo_rx_le_over f _) (fpo_rx_le_over g x)).
  Qed.

  Theorem fpo_indexed : IsIndexedPreorder (FibreOver p) (@fpo_rx).
  Proof.
    split.
    - exact _.
    - intros a b f x y. exact (@fpo_rx_mono a b f x y).
    - intros c x. exact (fpo_rx_le_over (cat_id c) x).
    - intros c x. exact (snd (fpo_rx_adj _ _ _) (fpo_le_over_refl p x)).
    - exact @fpo_rx_comp_le.
    - exact @fpo_rx_le_comp.
  Qed.

End Reindexing.

(** * 4. Examples *)

(** Over the identity functor, reindexing [y] along [u] is the domain
    of [u]. *)
Example fpo_rx_identity (C : PreCategory) {a b : C} (u : hom a b)
  (y : FibreOver (functor_identity C) b)
  : (fpo_rx (cleaving_identity C) u y).1 = a := idpath.

Example fpo_base_identity (C : PreCategory) {a b : C} (u : hom a b)
  : fpo_base (functor_identity C) (a; idpath) (b; idpath) u
    = cat_comp (cat_id a) (cat_comp u (cat_id b)) := idpath.
