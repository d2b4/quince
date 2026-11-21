(** Initial and terminal objects of a wild 1-category: an object with a
    morphism to (from) every object, unique up to a 2-cell. A 1-functor
    preserves initial (terminal) objects when it sends each to one, and
    then it sends the unique morphism out of (into) one to the unique
    morphism out of (into) its image, up to a 2-cell.

    Re-proved from Coq-HoTT WildCat.Core ([IsInitial], [IsTerminal],
    [mor_initial], [mor_initial_unique], [mor_terminal],
    [mor_terminal_unique], [PreservesInitial], [PreservesTerminal],
    [fmap_initial], [fmap_terminal]; the module names no author).
    [IsInitial] and [IsTerminal] are [IsWildInitial] and
    [IsWildTerminal], since section 7's names are the precategory
    notions. Their invariance under equivalence is in [WildEquivCore].

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Core (initial and terminal
    objects); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 723 upstream
    lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore.

Local Open Scope wild_scope.


Definition IsWildInitial {A : Type} `{Is1Cat A} (x : A) : Type
  := forall y : A, {f : hom x y & forall g, f $== g}.
Existing Class IsWildInitial.

Definition mor_initial {A : Type} `{Is1Cat A} (x y : A) {h : IsWildInitial x} : hom x y
  := (h y).1.

Definition mor_initial_unique {A : Type} `{Is1Cat A} (x y : A) {h : IsWildInitial x}
  (f : hom x y)
  : mor_initial x y $== f
  := (h y).2 f.

Definition IsWildTerminal {A : Type} `{Is1Cat A} (y : A) : Type
  := forall x : A, {f : hom x y & forall g, f $== g}.
Existing Class IsWildTerminal.

Definition mor_terminal {A : Type} `{Is1Cat A} (x y : A) {h : IsWildTerminal y} : hom x y
  := (h x).1.

Definition mor_terminal_unique {A : Type} `{Is1Cat A} (x y : A) {h : IsWildTerminal y}
  (f : hom x y)
  : mor_terminal x y $== f
  := (h x).2 f.

Class PreservesInitial {A B : Type} (F : A -> B) `{Is1Functor A B F} : Type
  := isinitial_preservesinitial :: forall x : A, IsWildInitial x -> IsWildInitial (F x).

Lemma fmap_initial {A B : Type} (F : A -> B) `{PreservesInitial A B F}
  (x y : A) (h : IsWildInitial x)
  : fmap F (mor_initial x y) $== mor_initial (F x) (F y).
Proof. exact (mor_initial_unique _ _ _)^$. Defined. (* data: a wild-category structure or cell, computed with *)

Class PreservesTerminal {A B : Type} (F : A -> B) `{Is1Functor A B F} : Type
  := isterminal_preservesterminal :: forall x : A, IsWildTerminal x -> IsWildTerminal (F x).

Lemma fmap_terminal {A B : Type} (F : A -> B) `{PreservesTerminal A B F}
  (x y : A) (h : IsWildTerminal y)
  : fmap F (mor_terminal x y) $== mor_terminal (F x) (F y).
Proof. exact (mor_terminal_unique _ _ _)^$. Defined. (* data: a wild-category structure or cell, computed with *)
