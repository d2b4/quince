(** The maybe (option) type as a sum with the unit type: constructors,
    injectivity of [just], set-ness, the bind operation [flatmap], and
    the eliminator.

    Translated from UniMath.Combinatorics.Maybe (Gianluca Amato, Marco
    Maggesi, Cosimo Perini Brogi) into the Coq-HoTT foundation.

    Contents:
    1. The type [maybe] and its constructors
    2. Injectivity of [just]; [maybe A] is a set when A is
    3. [flatmap] and its computation rules
    4. The eliminator [maybe_ind]

    Layer: Combinatorics (self-contained).

    Provenance: UniMath; module UniMath.Combinatorics.Maybe; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 43 upstream lines; mechanical.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.

(** * 1. The type and its constructors *)

Definition maybe (A : Type) : Type := A + Unit.

Definition just {A : Type} : A -> maybe A := inl.

Definition nothing {A : Type} : maybe A := inr tt.

(** * 2. Injectivity and set-ness *)

Definition just_injective {A : Type} {x y : A} (p : just x = just y) : x = y :=
  path_sum_inl Unit p.

Global Instance ishset_maybe {A : Type} `{IsHSet A} : IsHSet (maybe A).
Proof.
  unfold maybe. exact _.
Qed.

(** * 3. flatmap *)

Definition flatmap {A B : Type} (f : A -> maybe B) : maybe A -> maybe B :=
  fun m => match m with
           | inl a => f a
           | inr _ => nothing
           end.

Lemma flatmap_just {A B : Type} (f : A -> maybe B) (a : A)
  : flatmap f (just a) = f a.
Proof.
  reflexivity.
Qed.

Lemma flatmap_nothing {A B : Type} (f : A -> maybe B)
  : flatmap f nothing = nothing.
Proof.
  reflexivity.
Qed.

(** * 4. The eliminator *)

Definition maybe_ind {A : Type} (P : maybe A -> Type)
    (Pnothing : P nothing) (Pjust : forall a, P (just a))
  : forall m, P m.
Proof.
  intros [a | u].
  - exact (Pjust a).
  - destruct u. exact Pnothing.
Defined. (* data: its value is computed with *)

Example maybe_ind_just {A : Type} (P : maybe A -> Type)
    (Pnothing : P nothing) (Pjust : forall a, P (just a)) (a : A)
  : maybe_ind P Pnothing Pjust (just a) = Pjust a := idpath.
