(** Free monoids. A monoid homomorphism preserves the operation and the
    unit. Lists on a set, under concatenation with the empty list as
    unit, form the free monoid on it: a map [f] from the set into a
    monoid extends to the homomorphism folding a list with [f],
    [x1 ... xn ↦ f x1 · ... · f xn], which agrees with [f] on
    singletons; a homomorphism agreeing with [f] on singletons is equal
    to it at every list, so under Funext maps out of the set and
    homomorphisms out of its free monoid correspond. A map of sets
    gives the homomorphism of free monoids mapping each list.

    Translated from UniMath Algebra.Free_Monoids_and_Groups
    ([ismonoidop_concatenate], [free_monoid], [free_monoid_unit],
    [free_monoid_extend], [free_monoid_extend_comp],
    [free_monoid_universal_property], [free_monoidfun]; Floris van
    Doorn) into the Coq-HoTT foundation, over Hierarchy/List's lists and the
    Quince monoid predicates over explicit operations.

    Contents:
    1. Monoid homomorphisms
    2. The free monoid
    3. The universal property
    4. Free monoids on maps

    Layer: Algebra.

    Provenance: UniMath; module UniMath.Algebra.Free_Monoids_and_Groups
    (Floris van Doorn); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 773
    upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListPaths ListTheory Operations
  Notations Monoid AlgebraStructures.

Local Open Scope list_scope.

(** * 1. Monoid homomorphisms *)

Class IsMonoidHom {A B : Type} (opA : A -> A -> A) (eA : A) (opB : B -> B -> B) (eB : B)
  (f : A -> B) := {
  monoidhom_op : forall x y : A, f (opA x y) = opB (f x) (f y) ;
  monoidhom_unit : f eA = eB }.

Arguments monoidhom_op {A B opA eA opB eB} f {_} x y.
Arguments monoidhom_unit {A B opA eA opB eB} f {_}.

Global Instance ishprop_ismonoidhom `{Funext} {A B : Type} (opA : A -> A -> A) (eA : A)
  (opB : B -> B -> B) (eB : B) `{IsHSet B} (f : A -> B) : IsHProp (IsMonoidHom opA eA opB eB f).
Proof.
  apply hprop_allpath. intros [p u] [p' u'].
  destruct (path_ishprop p p'), (path_ishprop u u'). reflexivity.
Qed.

Global Instance ismonoidhom_id {A : Type} (op : A -> A -> A) (e : A) : IsMonoidHom op e op e idmap
  := Build_IsMonoidHom A A op e op e idmap (fun _ _ => idpath) idpath.

Global Instance ismonoidhom_compose {A B C : Type} {opA : A -> A -> A} {eA : A}
  {opB : B -> B -> B} {eB : B} {opC : C -> C -> C} {eC : C} (f : A -> B) (g : B -> C)
  `{!IsMonoidHom opA eA opB eB f} `{!IsMonoidHom opB eB opC eC g}
  : IsMonoidHom opA eA opC eC (g o f)
  := Build_IsMonoidHom A C opA eA opC eC (g o f)
       (fun x y => ap g (monoidhom_op f x y) @ monoidhom_op g (f x) (f y))
       (ap g (monoidhom_unit f) @ monoidhom_unit g).

Example ismonoidhom_id_nat : IsMonoidHom (A := nat) nat_add 0%nat nat_add 0%nat idmap := _.

(** * 2. The free monoid *)

Global Instance ismonoid_app {X : Type} `{IsHSet X} : IsMonoid (@app X) nil.
Proof.
  snrefine (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _).
  - exact _.
  - exact app_assoc.
  - intro l. reflexivity.
  - exact app_nil.
Qed.

Definition free_monoid (X : Type) `{IsHSet X} : Monoid := Build_Monoid (list X) app nil _.

Example free_monoid_op (x y : nat) : monoid_op (free_monoid nat) [x] [y] = [x, y] := idpath.

(** * 3. The universal property *)

Section FreeMonoidRec.

  Context {X B : Type} {opB : B -> B -> B} {eB : B} `{!IsMonoid opB eB}.

  Definition free_monoid_rec (f : X -> B) : list X -> B := fold_right (fun x b => opB (f x) b) eB.

  Example free_monoid_rec_cons (f : X -> B) (x : X) (l : list X)
    : free_monoid_rec f (x :: l) = opB (f x) (free_monoid_rec f l) := idpath.

  Lemma free_monoid_rec_single (f : X -> B) (x : X) : free_monoid_rec f [x] = f x.
  Proof. exact (monoid_unit_r (f x)). Qed.

  Global Instance ismonoidhom_free_monoid_rec (f : X -> B)
    : IsMonoidHom app nil opB eB (free_monoid_rec f).
  Proof.
    constructor; [| reflexivity]. intros l l'. induction l as [| x l IH].
    - exact (monoid_unit_l _)^.
    - exact (ap (opB (f x)) IH @ sg_assoc _ _ _).
  Qed.

  Theorem free_monoid_rec_unique (f : X -> B) (h : list X -> B) `{!IsMonoidHom app nil opB eB h}
    (p : forall x, h [x] = f x) (l : list X) : h l = free_monoid_rec f l.
  Proof.
    induction l as [| x l IH].
    - exact (monoidhom_unit h).
    - exact (monoidhom_op h [x] l @ ap011 opB (p x) IH).
  Qed.

  Definition equiv_free_monoid_rec `{Funext}
    : (X -> B) <~> {h : list X -> B & IsMonoidHom app nil opB eB h}.
  Proof.
    snrefine (equiv_adjointify (fun f => (free_monoid_rec f; ismonoidhom_free_monoid_rec f))
                (fun h x => h.1 [x]) _ _).
    - intros [h hh]. apply path_sigma_hprop. apply path_forall. intro l.
      exact (free_monoid_rec_unique _ h (fun _ => idpath) l)^.
    - intro f. apply path_forall. intro x. exact (free_monoid_rec_single f x).
  Defined. (* data: its value is computed with *)

  Example equiv_free_monoid_rec_apply `{Funext} (f : X -> B)
    : (equiv_free_monoid_rec f).1 = free_monoid_rec f := idpath.

End FreeMonoidRec.

(** * 4. Free monoids on maps *)

Global Instance ismonoidhom_list_map {X Y : Type} (g : X -> Y)
  : IsMonoidHom (@app X) nil (@app Y) nil (list_map g)
  := Build_IsMonoidHom _ _ _ _ _ _ (list_map g) (list_map_app g) idpath.

Lemma list_map_free_monoid_rec {X Y : Type} `{IsHSet Y} (g : X -> Y) (l : list X)
  : list_map g l = free_monoid_rec (opB := app) (eB := nil) (fun x => [g x]) l.
Proof. induction l as [| x l IH]; [reflexivity | exact (ap (cons (g x)) IH)]. Qed.

Example free_monoid_rec_double
  : free_monoid_rec (opB := app) (eB := nil) (fun x : nat => [x, x]) [1, 2]%nat = [1, 1, 2, 2]%nat
  := idpath.
