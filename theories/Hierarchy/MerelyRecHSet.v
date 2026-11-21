(** Maps out of a propositional truncation into a set. A weakly
    constant function into a set extends along [tr : X -> merely X]
    ([merely_rec_hset], computing to [f x] on [tr x] by definition);
    under function extensionality the codomain need only be a set where
    [X] is inhabited, and the weakly constant functions [X -> Y] are
    the maps [merely X -> Y]. A function into a set respecting the
    fibres of a surjection [g] factors through [g], without function
    extensionality ([surjective_factor]).

    Re-proved from Coq-HoTT (commit fd312335), module
    Truncations.Constant, lines 139–end; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md).

    Contents:
    1. Maps out of merely X into a set
    2. Factoring through a surjection
    3. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Truncations.Constant (lines 139–end);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 64 upstream lines;
    mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Modalities.Modality.
From Quince.Hierarchy Require Import ConditionallyConstant.

Local Open Scope path_scope.
Local Open Scope trunc_scope.

(** * 1. Maps out of merely X into a set *)

(** We can decompose this into an "induction principle" and its computation rule. *)
Definition merely_rec_hset {X Y : Type} (f : X -> Y)
  {Ys : IsHSet Y} {wc : WeaklyConstant f}
  : merely X -> Y
  := (cconst_wconst_hset f).1.

(** The computation rule is [(cconst_wconst_hset f).2 x], but that's reflexivity. *)
Definition merely_rec_hset_beta {X Y : Type} (f : X -> Y)
  {Ys : IsHSet Y} {wc : WeaklyConstant f}
  (x : X)
  : merely_rec_hset f (tr x) = f x
  := idpath.

(** If we assume [Funext], then we can weaken the hypothesis from [merely X -> IsHSet Y] to [X -> IsHSet Y], since with [Funext], we know that [IsHSet Y] is an hprop. *)
Definition cconst_wconst_hset_if_domain `{Funext} {X Y : Type} (f : X -> Y)
  {Ys : X -> IsHSet Y} {wc : WeaklyConstant f}
  : ConditionallyConstant f
  := cconst_wconst_hset_if_merely_domain f (Ys:=Trunc_rec Ys).

(** We record the corresponding induction principle, but not the computation principle, since it is again definitional. *)
Definition merely_rec_hset_if_domain `{Funext} {X Y : Type} (f : X -> Y)
  {Ys : X -> IsHSet Y} {wc : WeaklyConstant f}
  : merely X -> Y
  := (cconst_wconst_hset_if_domain f).1.

(** The type of weakly constant functions [X -> Y], when [Y] is a set, is equivalent to [merely X -> Y]. This uses [Funext] for the main argument, so we may as well state it with the more general assumption [X -> IsHSet Y]. *)
Definition equiv_merely_rec_hset_if_domain `{Funext} (X Y : Type)
  {Ys : X -> IsHSet Y}
  : { f : X -> Y & WeaklyConstant f } <~> (merely X -> Y).
Proof.
  pose proof (Ys' := Trunc_rec Ys : merely X -> IsHSet Y).
  snapply equiv_adjointify.
  - intros [f wc].  exact (merely_rec_hset_if_domain f (wc:=wc)).
  - intro g.  exists (g o tr).
    intros x y; apply (ap g), path_ishprop.
  - intros g; apply path_arrow; intros mx.
    pose proof (Ys' mx).
    strip_truncations; reflexivity.
  - intros [f wc].
    snapply path_sigma; cbn.
    + reflexivity.
    + cbn. funext x y.
      pose (Ys x); apply path_ishprop.
Defined. (* data: an equivalence *)

(** * 2. Factoring through a surjection *)

(** We can use the above to give a funext-free approach to defining a map by factoring through a surjection. *)

Section SurjectiveFactor.
  Context {A B C : Type} `{IsHSet C} (f : A -> C) (g : A -> B)
    (resp : forall x y, g x = g y -> f x = f y).

  (** The assumption [resp] tells us that [f o pr1] is weakly constant on each fiber of [g], so it factors through the propositional truncation. *)
  Definition surjective_factor_aux (b : B) : merely (hfiber g b) -> C.
  Proof.
    rapply (merely_rec_hset (f o pr1)).
    intros [x p] [y q]; cbn.
    exact (resp x y (p @ q^)).
  Defined. (* data: a map *)

  (** When [g] is surjective, those propositional truncations are contractible, giving us a way to get an element of [C]. *)
  Definition surjective_factor `{IsSurjection g} : B -> C.
  Proof.
    intro b.
    exact (surjective_factor_aux b (center _)).
  Defined. (* data: a map *)

  Definition surjective_factor_factors `{IsSurjection g}
    : surjective_factor o g == f.
  Proof.
    intros a; unfold surjective_factor.
    exact (ap (surjective_factor_aux (g a)) (contr (tr (a; idpath)))).
  Qed.

End SurjectiveFactor.

(** * 3. Examples *)

(** The constant function at [true] out of [merely Unit]. *)
Example merely_rec_hset_unit
  : merely_rec_hset (X := Unit) (fun _ => true) (wc := fun _ _ => idpath) (tr tt) = true
  := idpath.

(** Factoring the identity of [Bool] through itself gives it back on
    each point. *)
Example surjective_factor_idmap (b : Bool)
  : surjective_factor (C := Bool) idmap idmap (fun _ _ p => p) b = b
  := idpath.
