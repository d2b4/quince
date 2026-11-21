(** Relative monads on a functor. A monad relative to [J : C -> D] sends
    each object [c] of [C] to an object [T c] of [D], with a unit
    [η_c : J c -> T c] and a Kleisli extension sending [k : J c -> T d]
    to [k* : T c -> T d], such that [η_c · k* = k], [η_c* = 1] and
    [k* · l* = (k · l* )*]. Unlike a monad, [T] need not be an
    endofunctor: its domain is that of [J]. The laws make [T] a functor
    [C -> D], sending [f] to [(J f · η)*], with [η] natural from [J]. A
    monad on [D] restricts along any [J], at [T (J c)] with the monad's
    unit and bind.

    Translated from UniMath CategoryTheory.Monads.RelativeMonads
    ([RelMonad], [r_lift], [R_functor], [r_eta_nat_trans],
    [r_lift_r_bind], [r_bind_r_lift], and [RelMonad_eq] for laws that
    are propositions); Benedikt Ahrens, Ralph Matthes;
    into the Coq-HoTT foundation, a record with the laws as fields. The
    restriction of a monad follows Altenkirch, Chapman and Uustalu,
    "Monads need not be endofunctors", LMCS 11 (2015), arXiv
    1412.7148v2, Definition 2.1 (page 4) and Proposition 2.3 (1)
    (page 5). Morphisms of relative monads are [RelativeMonadMor];
    univalence is not ported.

    Contents:
    1. The record [RelMonad]
    2. The functor of a relative monad
    3. A monad restricted along a functor
    4. Paths of relative monads

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Monads.RelativeMonads
    (RelMonad, r_lift, R_functor, r_eta_nat_trans, r_lift_r_bind,
    r_bind_r_lift, RelMonad_eq); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1178 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation Monad.

(** * 1. The record [RelMonad] *)

Record RelMonad {C D : PreCategory} (J : Functor C D) := {
  r_ob :> C -> D ;
  r_eta : forall c : C, hom (J c) (r_ob c) ;
  r_bind : forall {c d : C}, hom (J c) (r_ob d) -> hom (r_ob c) (r_ob d) ;
  r_eta_bind : forall (c d : C) (k : hom (J c) (r_ob d)), cat_comp (r_eta c) (r_bind k) = k ;
  r_bind_eta : forall c : C, r_bind (r_eta c) = cat_id (r_ob c) ;
  r_bind_bind : forall (b c d : C) (k : hom (J b) (r_ob c)) (l : hom (J c) (r_ob d)),
    cat_comp (r_bind k) (r_bind l) = r_bind (cat_comp k (r_bind l)) }.

Arguments r_ob {C D J} _ _.
Arguments r_eta {C D J} _ c.
Arguments r_bind {C D J} _ {c d} k.
Arguments r_eta_bind {C D J} _ {c d} k.
Arguments r_bind_eta {C D J} _ c.
Arguments r_bind_bind {C D J} _ {b c d} k l.

(** * 2. The functor of a relative monad *)

Section Functor.

  Context {C D : PreCategory} {J : Functor C D} (T : RelMonad J).

  Definition r_lift {a b : C} (f : hom a b) : hom (T a) (T b)
    := r_bind T (cat_comp (fmor J f) (r_eta T b)).

  Example r_lift_unfold {a b : C} (f : hom a b)
    : r_lift f = r_bind T (cat_comp (fmor J f) (r_eta T b))
    := idpath.

  (** [J f · η_b · l* = J f · l]. *)
  Lemma r_eta_bind_fmor {a b c : C} (f : hom a b) (l : hom (J b) (T c))
    : cat_comp (cat_comp (fmor J f) (r_eta T b)) (r_bind T l) = cat_comp (fmor J f) l.
  Proof. exact (assoc' _ _ _ @ ap (cat_comp (fmor J f)) (r_eta_bind T l)). Qed.

  Lemma r_lift_r_bind {a b c : C} (f : hom b c) (g : hom (J a) (T b))
    : cat_comp (r_bind T g) (r_lift f) = r_bind T (cat_comp g (r_lift f)).
  Proof. exact (r_bind_bind T _ _). Qed.

  Lemma r_bind_r_lift {a b c : C} (f : hom (J b) (T c)) (g : hom a b)
    : cat_comp (r_lift g) (r_bind T f) = r_bind T (cat_comp (fmor J g) f).
  Proof. exact (r_bind_bind T _ _ @ ap (r_bind T) (r_eta_bind_fmor g f)). Qed.

  Definition relmonad_functor : Functor C D.
  Proof.
    snapply (Build_Functor C D T (@r_lift)).
    - intro a. unfold r_lift.
      refine (ap (fun w => r_bind T (cat_comp w _)) (fmor_id J a) @ _).
      exact (ap (r_bind T) (id_left _) @ r_bind_eta T a).
    - intros a b c f g. unfold r_lift.
      refine (_ @ (r_bind_bind T _ _)^). apply ap.
      refine (ap (fun w => cat_comp w _) (fmor_comp J f g) @ assoc' _ _ _ @ _).
      exact (r_eta_bind_fmor f _)^.
  Defined. (* data: the Kleisli right functor and the syntax's renaming compute with it *)

  (** The unit is natural from [J]. *)
  Definition r_eta_nattrans : NatTrans J relmonad_functor.
  Proof.
    snapply (Build_NatTrans C D J relmonad_functor (r_eta T)).
    intros a b f. exact (r_eta_bind T _)^.
  Defined. (* data: a natural transformation, its components the unit *)

End Functor.

(** * 3. A monad restricted along a functor *)

Definition monad_restrict {C D : PreCategory} (J : Functor C D) (T : Monad D) : RelMonad J.
Proof.
  snapply (Build_RelMonad C D J (fun c => T (J c)) (fun c => monad_unit T (J c))
             (fun c d k => bind T k)).
  - intros c d k. exact (unit_bind T k).
  - intro c. exact (bind_unit T (J c)).
  - intros b c d k l. exact (bind_bind T k l).
Defined. (* data: the Example below computes with it *)

(** The identity monad restricted along [J] has [J] as its functor. *)
Example monad_restrict_identity_ob {C D : PreCategory} (J : Functor C D) (c : C)
  : relmonad_functor (monad_restrict J (identity_monad D)) c = J c
  := idpath.

(** * 4. Paths of relative monads *)

(** The laws are propositions, so two relative monads with the same
    objects and units are equal when their Kleisli extensions agree. *)
Lemma path_relmonad_bind `{Funext} {C D : PreCategory} {J : Functor C D}
  {ob : C -> D} {e : forall c, hom (J c) (ob c)}
  {b b' : forall c d : C, hom (J c) (ob d) -> hom (ob c) (ob d)} {l1 l2 l3 l1' l2' l3'}
  (q : forall (c d : C) (k : hom (J c) (ob d)), b c d k = b' c d k)
  : Build_RelMonad C D J ob e b l1 l2 l3 = Build_RelMonad C D J ob e b' l1' l2' l3'.
Proof.
  assert (p : b = b').
  { apply path_forall. intro c. apply path_forall. intro d. apply path_forall. exact (q c d). }
  destruct p.
  destruct (path_ishprop l1 l1'), (path_ishprop l2 l2'), (path_ishprop l3 l3').
  reflexivity.
Qed.

(** The same when the units agree too. *)
Lemma path_relmonad `{Funext} {C D : PreCategory} {J : Functor C D} {ob : C -> D}
  {e e' : forall c, hom (J c) (ob c)}
  {b b' : forall c d : C, hom (J c) (ob d) -> hom (ob c) (ob d)} {l1 l2 l3 l1' l2' l3'}
  (qe : forall c : C, e c = e' c)
  (qb : forall (c d : C) (k : hom (J c) (ob d)), b c d k = b' c d k)
  : Build_RelMonad C D J ob e b l1 l2 l3 = Build_RelMonad C D J ob e' b' l1' l2' l3'.
Proof.
  assert (p : e = e') by (apply path_forall; exact qe).
  destruct p. exact (path_relmonad_bind qb).
Qed.
