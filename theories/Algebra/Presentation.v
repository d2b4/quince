(** Group presentations. A presentation is a type of generators and a
    family of relators, elements of the free group on the generators.
    The presented group is the quotient of the free group by the normal
    closure of the relators; each generator gives an element of it, and
    each relator becomes the unit. A map from the generators into a
    group whose extension to the free group kills every relator kills
    their normal closure, so it descends to a homomorphism out of the
    presented group agreeing with the map on generators; a homomorphism
    agreeing with the map on generators is equal to it. The
    presentation with no relators is defined; that its group is the
    free group is not proved here.

    Re-proved from Coq-HoTT Algebra.Groups.Presentation
    ([GroupPresentation], [gp_generators], [gp_rel_index],
    [gp_relators], [group_gp], [grp_pres_rec]; the module names no
    author) and UniMath Algebra.Free_Monoids_and_Groups ([presented_gr],
    [presented_gr_intro], [presented_gr_extend],
    [presented_gr_universal_property]; Floris van Doorn) onto the Quince
    tower: the presented group is the quotient by a normal closure
    rather than a coequalizer of groups or a quotient by a generated
    congruence. Upstream's [grp_pres_rec] and
    [presented_gr_universal_property] are equivalences of types of
    homomorphisms, [grp_pres_rec] for any group with a presentation;
    here the universal property is existence and uniqueness for the
    presented group itself.

    Contents:
    1. Presentations and presented groups
    2. The universal property
    3. Presentations without relators

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Groups.Presentation, UniMath
    Algebra.Free_Monoids_and_Groups; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 165 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Quotient Spaces.Int.
From Quince.Hierarchy Require Import List Operations Notations Monoid
  AlgebraStructures.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import GroupHom Subgroup NormalSubgroup QuotientGroup FreeGroupWords
  FreeGroup NormalClosure.

Local Open Scope list_scope.

(** * 1. Presentations and presented groups *)

Record Presentation := {
  pres_gen : Type ;
  pres_rel : Type ;
  pres_relator : pres_rel -> fg_carrier pres_gen }.

Section Presented.

  Context (P : Presentation).

  Local Notation X := (pres_gen P).

  Definition relators (w : fg_carrier X) : Type := {i : pres_rel P & pres_relator P i = w}.

  Local Notation N := (normal_closure (op := fg_mul) (e := fg_unit) (inv := fg_inv) relators).

  Definition presented_carrier : Type := quotient (op := fg_mul) (inv := fg_inv) N.

  Definition presented_group : Group
    := quotient_group (op := fg_mul) (e := fg_unit) (inv := fg_inv) N.

  Example presented_group_carrier : group_carrier presented_group = presented_carrier := idpath.

  Definition pres_class (w : fg_carrier X) : presented_carrier := qclass N w.

  Definition pres_in (x : X) : presented_carrier := pres_class (fg_gen x).

  Example pres_in_unfold (x : X) : pres_in x = qclass N (fg_class [inl x]) := idpath.

  Lemma pres_relator_unit (i : pres_rel P)
    : pres_class (pres_relator P i) = qone (op := fg_mul) (e := fg_unit) (inv := fg_inv) N.
  Proof. exact (qclass_normal N _ (normal_closure_in relators _ (i; idpath))). Qed.

  (** * 2. The universal property *)

  Context {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsGroup opB eB invB}
    (f : X -> B) (kill : forall i, fg_rec (eB := eB) (invB := invB) f (pres_relator P i) = eB).

  Local Notation F := (fg_rec (eB := eB) (invB := invB) f).

  Lemma pres_vanish (w : fg_carrier X) : N w -> F w = eB.
  Proof.
    apply (normal_closure_vanish relators F). intros v [i p]. exact (ap F p^ @ kill i).
  Qed.

  Definition pres_rec : presented_carrier -> B
    := quotient_rec (op := fg_mul) (e := fg_unit) (inv := fg_inv) N F pres_vanish.

  Example pres_rec_class (w : fg_carrier X) : pres_rec (pres_class w) = F w := idpath.

  Global Instance isgrouphom_pres_rec
    : IsGroupHom (qmul (op := fg_mul) (e := fg_unit) (inv := fg_inv) N) opB pres_rec := _.

  Lemma pres_rec_in (x : X) : pres_rec (pres_in x) = f x.
  Proof. exact (fg_rec_gen f x). Qed.

  Theorem pres_rec_unique (h : presented_carrier -> B)
    `{!IsGroupHom (qmul (op := fg_mul) (e := fg_unit) (inv := fg_inv) N) opB h}
    (p : forall x, h (pres_in x) = f x) : forall q, h q = pres_rec q.
  Proof.
    apply (quotient_rec_unique N F pres_vanish h).
    exact (fg_rec_unique f (h o pres_class) p).
  Qed.

End Presented.

(** * 3. Presentations without relators *)

Definition free_presentation (X : Type) : Presentation
  := {| pres_gen := X ; pres_rel := Empty ; pres_relator := Empty_rec |}.

Example free_presentation_rec
  : pres_rec (free_presentation Unit) (opB := plus) (eB := zero) (invB := neg)
      (fun _ => 1%int) (Empty_ind _) (pres_in (free_presentation Unit) tt)
    = plus 1%int zero
  := idpath.
