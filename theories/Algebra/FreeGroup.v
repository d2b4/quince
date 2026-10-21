(** Free groups. The set quotient of words on a type [X] by reduction
    is a group: concatenation is associative with the empty word as
    unit, and a word followed by its inverse reduces to the empty word,
    one cancelling pair at a time from the middle. Each [x] gives the
    generator [[inl x]]. A map [f] from [X] into a group extends to
    words by sending [inl x] to [f x] and [inr x] to its inverse and
    multiplying; a cancelling pair contributes the unit, so the
    extension descends to the quotient as a homomorphism agreeing with
    [f] on generators. A homomorphism agreeing with [f] on generators
    agrees with the extension, by induction on words, so under Funext
    maps out of [X] and homomorphisms out of the free group correspond.

    Re-proved from Coq-HoTT Algebra.Groups.FreeGroup ([word_concat_wV],
    [word_concat_Vw], [FreeGroup], [freegroup_in], [word_rec],
    [words_rec], [words_rec_pp], [words_rec_coh], [FreeGroup_rec],
    [FreeGroup_rec_beta], [FreeGroup_ind_homotopy],
    [equiv_freegroup_rec]; the module names no author) onto the Quince
    tower; the extension to words is the free-monoid fold of
    [FreeMonoid].

    Contents:
    1. The group laws
    2. The free group and its generators
    3. The universal property

    Layer: Algebra.
    Dependencies: GroupHom, FreeMonoid, FreeGroupWords; Hierarchy
    Operations, Notations, Monoid, AlgebraStructures; HoTT Basics,
    Types, Colimits.Quotient, Spaces.List.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Quotient Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom FreeMonoid FreeGroupWords.

Local Open Scope list_scope.

Section FreeGroup.

  Context {X : Type}.

  (** * 1. The group laws *)

  Lemma fg_cancel_r (w : word X) : fg_class (w ++ word_inv w) = fg_class nil.
  Proof.
    induction w as [| a w IH]; [reflexivity |].
    refine (ap (fun u => fg_class (a :: u)) (app_assoc w (word_inv w) [flip a]) @ _).
    refine (ap (fun q => fg_mul (fg_class [a]) (fg_mul q (fg_class [flip a]))) IH @ _).
    exact (fg_cancel nil a nil).
  Qed.

  Lemma fg_cancel_l (w : word X) : fg_class (word_inv w ++ w) = fg_class nil.
  Proof.
    refine (ap (fun u => fg_class (word_inv w ++ u)) (word_inv_inv w)^ @ _).
    exact (fg_cancel_r (word_inv w)).
  Qed.

  Global Instance isgroup_fg : IsGroup (@fg_mul X) fg_unit fg_inv.
  Proof.
    snrefine (Build_IsGroup _ _ _ _ (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _).
    - exact _.
    - srapply Quotient_ind3_hprop. intros x y z. exact (ap fg_class (app_assoc x y z)).
    - srapply Quotient_ind_hprop. intro x. reflexivity.
    - srapply Quotient_ind_hprop. intro x. exact (ap fg_class (app_nil x)).
    - srapply Quotient_ind_hprop. exact fg_cancel_l.
    - srapply Quotient_ind_hprop. exact fg_cancel_r.
  Qed.

  (** * 2. The free group and its generators *)

  Definition free_group : Group := Build_Group (fg_carrier X) fg_mul fg_unit fg_inv isgroup_fg.

  Example free_group_unit : group_unit free_group = fg_class nil := idpath.

  Definition fg_gen (x : X) : fg_carrier X := fg_class [inl x].

  Example fg_inv_gen (x : X) : fg_inv (fg_gen x) = fg_class [inr x] := idpath.

  (** * 3. The universal property *)

  Context {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsGroup opB eB invB}
    (f : X -> B).

  Definition letter_rec (a : X + X) : B := match a with inl x => f x | inr x => invB (f x) end.

  Definition word_rec : word X -> B := free_monoid_rec (opB := opB) (eB := eB) letter_rec.

  Example word_rec_cons (a : X + X) (w : word X) : word_rec (a :: w) = opB (letter_rec a) (word_rec w)
    := idpath.

  Lemma letter_rec_flip (a : X + X) : opB (letter_rec a) (letter_rec (flip a)) = eB.
  Proof. destruct a as [x | x]; [exact (group_inv_r _) | exact (group_inv_l _)]. Qed.

  Lemma word_rec_cancel (u : word X) (a : X + X) (v : word X)
    : word_rec (u ++ a :: flip a :: v) = word_rec (u ++ v).
  Proof.
    refine (monoidhom_op word_rec u _ @ _ @ (monoidhom_op word_rec u v)^). apply ap.
    exact (sg_assoc _ _ _ @ ap (fun t => opB t _) (letter_rec_flip a) @ monoid_unit_l _).
  Qed.

  Definition fg_rec : fg_carrier X -> B.
  Proof.
    srapply (Quotient_rec reduce B word_rec). intros w w' [u a v]. exact (word_rec_cancel u a v).
  Defined. (* data: its value is computed with *)

  Example fg_rec_class (w : word X) : fg_rec (fg_class w) = word_rec w := idpath.

  Global Instance isgrouphom_fg_rec : IsGroupHom fg_mul opB fg_rec.
  Proof.
    constructor. srapply Quotient_ind2_hprop. intros w w'. exact (monoidhom_op word_rec w w').
  Qed.

  Lemma fg_rec_gen (x : X) : fg_rec (fg_gen x) = f x.
  Proof. exact (monoid_unit_r (f x)). Qed.

  Theorem fg_rec_unique (h : fg_carrier X -> B) `{!IsGroupHom fg_mul opB h}
    (p : forall x, h (fg_gen x) = f x) : forall q, h q = fg_rec q.
  Proof.
    srapply Quotient_ind_hprop. intro w. induction w as [| a w IH].
    - exact (grouphom_unit h).
    - refine (grouphom_op h (fg_class [a]) (fg_class w) @ ap011 opB _ IH).
      destruct a as [x | x]; [exact (p x) |].
      exact (grouphom_inv h (fg_gen x) @ ap invB (p x)).
  Qed.

End FreeGroup.

Arguments free_group X : clear implicits.

Definition equiv_fg_rec `{Funext} {X B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B}
  `{!IsGroup opB eB invB}
  : (X -> B) <~> {h : fg_carrier X -> B & IsGroupHom fg_mul opB h}.
Proof.
  srefine (equiv_adjointify
             (fun f => (fg_rec (eB := eB) (invB := invB) f; isgrouphom_fg_rec f))
             (fun h x => h.1 (fg_gen x)) _ _).
  - intros [h hh]. apply path_sigma_hprop. apply path_forall. intro q.
    exact (fg_rec_unique (eB := eB) (invB := invB) _ h (fun _ => idpath) q)^.
  - intro f. apply path_forall. intro x. exact (fg_rec_gen (eB := eB) (invB := invB) f x).
Defined. (* data: its value is computed with *)

Example equiv_fg_rec_apply `{Funext} {X B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B}
  `{!IsGroup opB eB invB} (f : X -> B)
  : (equiv_fg_rec (opB := opB) (eB := eB) (invB := invB) f).1 = fg_rec (eB := eB) (invB := invB) f
  := idpath.
