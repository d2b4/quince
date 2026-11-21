(** Quotients and choice. [HasQuotientChoice A] says that a family of
    equivalence classes [f : forall x : A, B x / R x] merely lifts to a
    choice of representatives; it is equivalent to set-level choice
    [HasTrChoice 0 A] ([equiv_has_tr0_choice_has_quotient_choice]).
    QuotientChoiceInd uses it to define functions out of families of
    classes.

    Adapted from Coq-HoTT (commit fd312335), module
    Colimits.Quotient.Choice (lines 1–168); the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md), so
    it is re-proved here, over the kernel's set quotients
    (Colimits.Quotient) and Hierarchy/Projective's [HasTrChoice].

    Contents:
    1. Quotient choice
    2. A class from mere existence
    3. Quotient choice and set-level choice

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Colimits.Quotient.Choice (lines 1–168:
    HasQuotientChoice, equiv_has_tr0_choice_has_quotient_choice); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 145 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core
  Colimits.Quotient.
From Quince.Hierarchy Require Import Projective.

(** * 1. Quotient choice *)

(** An alternative (0,-1)-projectivity predicate on [A]: a family of
    equivalence classes [f : forall x : A, B x / R x] merely has a
    choice function [g : forall x, B x] with [class_of (g x) = f x]. *)
Definition HasQuotientChoice (A : Type) :=
  forall (B : A -> Type), (forall x, IsHSet (B x)) ->
  forall (R : forall x, Relation (B x))
         (pR : forall x, is_mere_relation (B x) (R x)),
         (forall x, Reflexive (R x)) ->
         (forall x, Symmetric (R x)) ->
         (forall x, Transitive (R x)) ->
  forall (f : forall x : A, B x / R x),
  hexists (fun g : (forall x : A, B x) =>
                   forall x, class_of (R x) (g x) = f x).

(** * 2. A class from mere existence *)

(** For a family of propositions [P x] over a family of sets, the mere
    existence of a point satisfying [P x] gives a class of the relation
    "[P x a] iff [P x b]", whose members are exactly the points
    satisfying [P x]. Local to upstream, as here. *)
Section choose_has_quotient_choice.
  Context `{Univalence}
    {A : Type} {B : A -> Type} `{!forall x, IsHSet (B x)}
    (P : forall x, B x -> Type) `{!forall x (a : B x), IsHProp (P x a)}.

  Local Definition RelClassEquiv (x : A) (a : B x) (b : B x) : Type
    := P x a <~> P x b.

  Local Instance reflexive_relclass
    : forall x, Reflexive (RelClassEquiv x).
  Proof.
    intros a b. exact equiv_idmap.
  Qed.

  Local Instance symmetric_relclass
    : forall x, Symmetric (RelClassEquiv x).
  Proof.
    intros a b1 b2 p. exact (equiv_inverse p).
  Qed.

  Local Instance transitive_relclass
    : forall x, Transitive (RelClassEquiv x).
  Proof.
    intros a b1 b2 b3 p q. exact (equiv_compose q p).
  Qed.

  Local Instance hprop_choose_cod (a : A)
    : IsHProp {c : B a / RelClassEquiv a
                 | forall b, in_class (RelClassEquiv a) c b <~> P a b}.
  Proof.
    apply ishprop_sigma_disjoint.
    refine (Quotient_ind_hprop _ _ _).
    intro b1.
    refine (Quotient_ind_hprop _ _ _).
    intros b2 f g.
    apply qglue.
    apply (f b2)^-1.
    apply g.
    apply reflexive_relclass.
  Qed.

  Local Definition prechoose (i : forall x, hexists (P x)) (a : A)
    : {c : B a / RelClassEquiv a
         | forall b : B a, in_class (RelClassEquiv a) c b <~> P a b}.
  Proof.
    specialize (i a).
    strip_truncations.
    destruct i as [b1 h].
    exists (class_of _ b1).
    intro b2.
    apply equiv_iff_hprop.
    - intro f. exact (f h).
    - intro p. by apply equiv_iff_hprop.
  Defined. (* data: a class with its members; [choose] projects it *)

  Local Definition choose (i : forall x, hexists (P x)) (a : A)
    : B a / RelClassEquiv a
    := (prechoose i a).1.

  (** The class chosen at a point [b] satisfying [P a] is the class of
      [b]. *)
  Local Example choose_tr (a : A) (b : B a) (h : P a b)
    (i : forall x, hexists (P x)) (Hi : i a = tr (b; h))
    : choose i a = class_of _ b.
  Proof.
    unfold choose, prechoose; rewrite Hi; reflexivity.
  Qed.

End choose_has_quotient_choice.

(** * 3. Quotient choice and set-level choice *)

(** Quotient choice gives set-level choice, through the quotient of each
    [B a] by the total relation. *)
Section has_tr0_choice_quotientchoice.
  Context `{Funext} (A : Type) (qch : HasQuotientChoice A).

  Local Definition RelUnit (B : A -> Type) (a : A) (b1 b2 : B a) : HProp
    := Build_HProp Unit.

  Local Instance reflexive_relunit (B : A -> Type) (a : A)
    : Reflexive (RelUnit B a).
  Proof.
    done.
  Qed.

  Local Instance symmetric_relunit (B : A -> Type) (a : A)
    : Symmetric (RelUnit B a).
  Proof.
    done.
  Qed.

  Local Instance transitive_relunit (B : A -> Type) (a : A)
    : Transitive (RelUnit B a).
  Proof.
    done.
  Qed.

  Local Instance ishprop_quotient_relunit (B : A -> Type) (a : A)
    : IsHProp (B a / RelUnit B a).
  Proof.
    apply hprop_allpath.
    refine (Quotient_ind_hprop _ _ _).
    intro r.
    refine (Quotient_ind_hprop _ _ _).
    intro s.
    by apply qglue.
  Qed.

  Lemma has_tr0_choice_quotientchoice : HasTrChoice 0 A.
  Proof.
    intros B sB f.
    transparent assert (g : (forall a, B a / RelUnit B a)).
    - intro a.
      specialize (f a).
      strip_truncations.
      exact (class_of _ f).
    - specialize (qch B _ (RelUnit B) _ _ _ _ g).
      strip_truncations.
      apply tr.
      apply qch.
  Qed.

End has_tr0_choice_quotientchoice.

(** Set-level choice gives quotient choice: a representative of each
    class merely exists, and choice picks them all at once. *)
Lemma has_quotient_choice_tr0choice (A : Type)
  : HasTrChoice 0 A -> HasQuotientChoice A.
Proof.
  intros ch B sB R pR rR sR tR f.
  set (P := fun a b => class_of (R a) b = f a).
  assert (forall a, merely ((fun x => {b | P x b}) a)) as g.
  - intro a.
    refine (Quotient_ind_hprop _
              (fun c => merely {b | class_of (R a) b = c}) _ (f a)).
    intro b.
    apply tr.
    by exists b.
  - pose proof (ch (fun a => {b | P a b}) _ g) as h.
    strip_truncations.
    apply tr.
    exists (fun x => (h x).1).
    intro a.
    apply h.
Qed.

#[export] Instance isequiv_has_tr0_choice_to_has_quotient_choice
  `{Funext} (A : Type)
  : IsEquiv (has_quotient_choice_tr0choice A).
Proof.
  srapply isequiv_iff_hprop.
  - exact istrunc_forall.
  - apply has_tr0_choice_quotientchoice.
Qed.

(** Quotient choice is set-level choice. *)
Definition equiv_has_tr0_choice_has_quotient_choice
  `{Funext} (A : Type)
  : HasTrChoice 0 A <~> HasQuotientChoice A
  := Build_Equiv _ _ (has_quotient_choice_tr0choice A) _.

Example equiv_has_tr0_choice_has_quotient_choice_apply `{Funext} (A : Type)
  (ch : HasTrChoice 0 A)
  : equiv_has_tr0_choice_has_quotient_choice A ch
    = has_quotient_choice_tr0choice A ch
  := idpath.
