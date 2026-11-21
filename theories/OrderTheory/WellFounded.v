(** Well-founded relations: the accessibility predicate [Accessible R
    a], a proposition under Funext; the property class [IsWellFounded
    R]; well-founded induction into arbitrary type families and
    well-founded recursion with its computation rule; a well-founded
    relation is irreflexive and asymmetric, and with transitivity an
    [IsStrictOrder]; accessibility along a function, so a relation
    pulled back along any map from a well-founded one is well-founded,
    and a subrelation of a well-founded relation is well-founded; [<]
    on [nat] is well-founded.

    Re-proved from Coq-HoTT Sets.Ordinals (Accessible,
    ishprop_Accessible, WellFounded, ishprop_WellFounded,
    irreflexive_ordinal_relation, there for ordinals only), which is
    above the kernel line of docs/standards/kernel.md; the recursion,
    asymmetry, pullback, subrelation and nat results are original.
    HoTT Book section 10.3 has accessibility and well-foundedness as
    propositions (definitions 10.3.1 and 10.3.3, lemmas 10.3.2 and
    10.3.4), [<] on [nat] (example 10.3.5) and recursion through a map
    [P(B) → B] (lemma 10.3.7, a special case of [wf_rec] and
    [wf_rec_eq]); its W-types (example 10.3.6) are in
    WTypeWellFounded.v and its minimal elements under excluded middle
    (lemma 10.3.8) in WellFoundedMinimal.v. Irreflexivity
    and asymmetry are UniMath Combinatorics.WellFoundedRelations'
    irrefl and notboth, there for weakly well-founded relations.

    Contents:
    1. Accessibility and well-foundedness
    2. Well-founded induction and recursion
    3. Irreflexivity, asymmetry, strict orders
    4. Pullback and subrelations
    5. [nat] with [<]

    Layer: OrderTheory.

    Provenance: Coq-HoTT; module HoTT.Sets.Ordinals (Accessible, WellFounded,
    irreflexive_ordinal_relation); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 840 upstream lines; reproved.

    License: BSD 2-clause, derived from Coq-HoTT; notice in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
Local Open Scope hierarchy_scope.

(** * 1. Accessibility and well-foundedness *)

(** An element is accessible when everything below it is. *)
Inductive Accessible {A : Type} (R : Relation A) (a : A) : Type :=
  acc : (forall b, R b a -> Accessible R b) -> Accessible R a.

Arguments acc {A R a} _.

Definition accessible_below {A : Type} {R : Relation A} {a : A}
  (h : Accessible R a) : forall b, R b a -> Accessible R b
  := match h with acc f => f end.

Global Instance ishprop_accessible `{Funext} {A : Type} (R : Relation A)
  (a : A) : IsHProp (Accessible R a).
Proof.
  apply hprop_allpath.
  intros h1. induction h1 as [a f IH].
  intros [g]. apply ap.
  apply path_forall; intros b. apply path_forall; intros r.
  apply IH.
Qed.

(** A relation is well-founded when every element is accessible. *)
Class IsWellFounded {A : Type} (R : Relation A) :=
  well_founded : forall a : A, Accessible R a.

Global Instance ishprop_iswellfounded `{Funext} {A : Type} (R : Relation A)
  : IsHProp (IsWellFounded R).
Proof.
  apply hprop_allpath; intros w1 w2.
  apply path_forall; intros a. apply path_ishprop.
Qed.

(** * 2. Well-founded induction and recursion *)

Section Induction.
  Context {A : Type} (R : Relation A) `{!IsWellFounded R}.

  (** Induction into any type family: a predicate holding at [a] as soon
      as it holds everywhere below [a] holds everywhere. *)
  Definition wf_ind (P : A -> Type)
    (step : forall a, (forall b, R b a -> P b) -> P a)
    : forall a, P a.
  Proof.
    intros a. induction (well_founded a) as [a _ IH].
    exact (step a IH).
  Defined. (* data: its value is computed with *)

  (** The same, with the step told only about [R] and not about the
      accessibility proofs: well-founded recursion. *)
  Definition wf_rec {B : Type} (step : forall a, (forall b, R b a -> B) -> B)
    : A -> B
    := wf_ind (fun _ => B) step.

  (** The computation rule needs the accessibility proofs to be
      irrelevant, hence Funext. *)
  Lemma wf_rec_eq `{Funext} {B : Type}
    (step : forall a, (forall b, R b a -> B) -> B) (a : A)
    : wf_rec step a = step a (fun b _ => wf_rec step b).
  Proof.
    unfold wf_rec, wf_ind.
    destruct (well_founded a) as [f]; cbn.
    apply ap. apply path_forall; intros b. apply path_forall; intros r.
    exact (ap (fun h => Accessible_rect A R (fun x _ => B)
                   (fun x _ IH => step x IH) b h) (path_ishprop _ _)).
  Qed.
End Induction.

(** * 3. Irreflexivity, asymmetry, strict orders *)

Section Irreflexive.
  Context {A : Type} (R : Relation A).

  (** Nothing accessible is below itself. *)
  Lemma accessible_irreflexive (a : A) (h : Accessible R a) : ~ R a a.
  Proof.
    induction h as [a _ IH]. intros r. exact (IH a r r).
  Qed.

  (** Two accessible elements are not below each other. *)
  Lemma accessible_asymmetric (a b : A) (h : Accessible R a)
    : R a b -> ~ R b a.
  Proof.
    revert b. induction h as [a _ IH]. intros b r s. exact (IH b s a s r).
  Qed.

  Global Instance irreflexive_iswellfounded `{!IsWellFounded R}
    : Irreflexive R
    := fun a => accessible_irreflexive a (well_founded a).

  Global Instance asymmetric_iswellfounded `{!IsWellFounded R}
    : Asymmetric R
    := fun a b r s => accessible_asymmetric a b (well_founded a) r s.
End Irreflexive.

(** A mere, transitive, well-founded relation is a strict order. *)
Global Instance isstrictorder_iswellfounded {A : Type} `{Lt A}
  `{IsWellFounded A lt} `{!Transitive (A := A) lt}
  (mere : forall x y : A, IsHProp (x < y))
  : IsStrictOrder A.
Proof.
  constructor.
  - exact mere.
  - exact _.
  - exact _.
Defined. (* data: an instance whose fields are computed with *)

(** * 4. Pullback and subrelations *)

Section Pullback.
  Context {A B : Type} (R : Relation B) (f : A -> B).

  (** The relation [R (f a) (f a')] on [A]. *)
  Definition pullback_rel : Relation A := fun a a' => R (f a) (f a').

  Lemma accessible_pullback (a : A) (h : Accessible R (f a))
    : Accessible pullback_rel a.
  Proof.
    remember (f a) as b eqn:e. revert a e.
    induction h as [b _ IH]. intros a e. constructor.
    intros a' r. apply (IH (f a')).
    - destruct e. exact r.
    - reflexivity.
  Defined. (* computes: well-founded recursion, as triangle_four, reduces through accessibility *)

  Global Instance iswellfounded_pullback `{IsWellFounded B R}
    : IsWellFounded pullback_rel
    := fun a => accessible_pullback a (well_founded (f a)).
End Pullback.

Section Subrelation.
  Context {A : Type} (R S : Relation A) (incl : forall a b, S a b -> R a b).

  Lemma accessible_subrelation (a : A) (h : Accessible R a)
    : Accessible S a.
  Proof.
    induction h as [a _ IH]. constructor. intros b s. exact (IH b (incl b a s)).
  Defined. (* computes: well-founded recursion, as triangle_four, reduces through accessibility *)

  Definition iswellfounded_subrelation `{IsWellFounded A R}
    : IsWellFounded S
    := fun a => accessible_subrelation a (well_founded a).
End Subrelation.

(** * 5. [nat] with [<] *)

Section NatExample.
  #[local] Instance lt_nat_example : Lt nat := Spaces.Nat.Core.lt.

  (** Everything at or below an accessible number is accessible; by
      recursion on the kernel's [leq], so it computes. *)
  Lemma accessible_leq {m n : nat} (l : leq m n)
    : Accessible (A := nat) lt n -> Accessible (A := nat) lt m.
  Proof.
    induction l as [|k l IH].
    - exact idmap.
    - intros h. exact (IH (accessible_below h k (leq_refl (S k)))).
  Defined. (* computes: well-founded recursion, as triangle_four, reduces through accessibility *)

  Lemma accessible_nat (n : nat) : Accessible (A := nat) lt n.
  Proof.
    induction n as [|n IH].
    - constructor. intros m r. destruct (not_lt_zero_r m r).
    - constructor. intros m r. exact (accessible_leq (leq_pred' r) IH).
  Defined. (* computes: well-founded recursion, as triangle_four, reduces through accessibility *)

  Global Instance iswellfounded_lt_nat : IsWellFounded (A := nat) lt
    := accessible_nat.

  Global Instance isstrictorder_nat_example : IsStrictOrder nat
    := isstrictorder_iswellfounded _.

  (** Recursion on [nat] by the well-founded order: the sum of all the
      numbers below [n]. *)
  Definition triangle_step (n : nat) : (forall m, m < n -> nat) -> nat
    := match n with
       | O => fun _ => O
       | S k => fun rec => nat_add k (rec k (leq_refl (S k)))
       end.

  Definition triangle : nat -> nat := wf_rec (A := nat) lt triangle_step.

  Example triangle_four : triangle 4 = 6%nat := idpath.
End NatExample.
