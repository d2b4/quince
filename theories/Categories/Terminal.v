(** Terminal and initial objects. An object is terminal when every hom
    into it is contractible and initial when every hom out of it is;
    both are propositions under Funext. Any two terminal objects are
    isomorphic, and any two initial objects are. An initial object is a
    terminal object of the opposite precategory, and its two facts are
    the terminal ones there. In the precategory of sets the unit type is
    terminal and the empty type initial.

    Translated from UniMath CategoryTheory.Limits.Terminal ([isTerminal],
    [isaprop_isTerminal]) and CategoryTheory.Limits.Initial ([isInitial],
    [ziso_Initials]); the UniMath contributors, no author being named in
    these files; into the Coq-HoTT foundation; the universal properties
    are the kernel's [Contr] on hom-types.

    Contents:
    1. Terminal and initial objects
    2. Uniqueness up to isomorphism
    3. Sets

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Limits.Terminal,
    Initial; commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 540 upstream
    lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Iso.

(** * 1. Terminal and initial objects *)

Definition IsTerminal {C : PreCategory} (t : C) : Type := forall a : C, Contr (hom a t).
Definition IsInitial {C : PreCategory} (i : C) : Type := forall a : C, Contr (hom i a).

Global Instance ishprop_isterminal `{Funext} {C : PreCategory} (t : C) : IsHProp (IsTerminal t).
Proof. unfold IsTerminal. exact _. Qed.

(** An initial object is a terminal object of the opposite. *)
Example isinitial_opposite {C : PreCategory} (i : C) : IsInitial i = IsTerminal (C := opposite C) i
  := idpath.

Global Instance ishprop_isinitial `{Funext} {C : PreCategory} (i : C) : IsHProp (IsInitial i)
  := ishprop_isterminal (C := opposite C) i.

(** * 2. Uniqueness up to isomorphism *)

Definition iso_terminal {C : PreCategory} {t t' : C} (h : IsTerminal t) (h' : IsTerminal t')
  : Iso t t'
  := Build_Iso C t t' (@center _ (h' t))
       (Build_IsIso C t t' _ (@center _ (h t')) (@path_contr _ (h t) _ _) (@path_contr _ (h' t') _ _)).

Definition iso_initial {C : PreCategory} {i i' : C} (h : IsInitial i) (h' : IsInitial i')
  : Iso i i'
  := iso_of_opposite (iso_terminal (C := opposite C) h' h).

(** * 3. Sets *)

Section Sets.

  Context `{Funext}.

  Definition unit_hset : HSet := Build_HSet Unit.
  Definition empty_hset : HSet := Build_HSet Empty.

  Lemma isterminal_unit : IsTerminal (C := hset_precategory) unit_hset.
  Proof. intro a. change (Contr (a -> Unit)). exact _. Defined. (* data: the centre, which unit_terminal_center reduces *)

  Lemma isinitial_empty : IsInitial (C := hset_precategory) empty_hset.
  Proof. intro a. change (Contr (Empty -> a)). exact _. Defined. (* data: as isterminal_unit, the centre *)

  Example unit_terminal_center (a : HSet) : @center _ (isterminal_unit a) = fun _ => tt
    := idpath.

End Sets.
