(** Well-foundedness classically: under excluded middle, a relation
    [R] on [A] is well-founded if and only if every merely inhabited
    subset [P : A -> HProp] merely has a minimal element, an [a] in [P]
    with no [b] in [P] below it. Also with the HoTT Book's "nonempty",
    not every element outside [P], which under excluded middle is mere
    inhabitation.

    Original. HoTT Book (first edition, current online build) Lemma
    10.3.8, page 358, statement and proof, and the remark before it
    that "nonempty" is mere inhabitation under excluded middle, there
    left to the reader. There [A] is a set and "nonempty" is
    "unequal to the empty subset [λx. ⊥]"; here [A] is any type and
    "nonempty" is [~ (forall a, ~ P a)], the same without univalence.
    The direction from well-foundedness proves the minimal element
    by well-founded induction where the Book argues by contradiction;
    the converse takes the Book's subset of inaccessible elements.
    OrdinalTrichotomy.v's [ordinal_has_minimal_solutions] is the first
    direction for ordinals, with a least rather than a minimal element.

    Contents:
    1. Minimal elements from well-foundedness
    2. Well-foundedness from minimal elements
    3. The equivalence, and with the Book's nonempty

    Layer: OrderTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.OrderTheory Require Import WellFounded.

Section Minimal.
  Context `{Funext} `{ExcludedMiddle} {A : Type} (R : Relation A).

  (** * 1. Minimal elements from well-foundedness *)

  Theorem wellfounded_merely_minimal `{!IsWellFounded R} (P : A -> HProp)
    : merely {a : A & P a} ->
      merely {a : A & (P a * forall b, R b a -> ~ P b)%type}.
  Proof.
    apply Trunc_rec. intros [a Ha]. revert Ha.
    induction (well_founded a) as [a _ IH]. intros Ha.
    destruct (LEM (merely {b : A & (R b a * P b)%type}) _) as [h | h].
    - revert h. apply Trunc_rec. intros [b [r Pb]]. exact (IH b r Pb).
    - apply tr. exists a. split; [exact Ha|].
      intros b r Pb. exact (h (tr (b; (r, Pb)))).
  Qed.

  (** * 2. Well-foundedness from minimal elements *)

  (** If some element were not accessible, a minimal inaccessible
      element would be accessible, everything below it being so. *)
  Theorem merely_minimal_wellfounded
    (min : forall P : A -> HProp, merely {a : A & P a} ->
           merely {a : A & (P a * forall b, R b a -> ~ P b)%type})
    : IsWellFounded R.
  Proof.
    intros a. destruct (LEM (Accessible R a) _) as [h | h]; [exact h|].
    apply Empty_rec.
    refine (Trunc_rec _ (min (fun x => Build_HProp (~ Accessible R x))
                           (tr (a; h)))).
    intros [m [nm below]]. cbn in nm, below. apply nm. apply acc. intros b r.
    destruct (LEM (Accessible R b) _) as [hb | hb]; [exact hb|].
    destruct (below b r hb).
  Qed.

  (** * 3. The equivalence, and with the Book's nonempty *)

  Theorem iswellfounded_iff_merely_minimal
    : IsWellFounded R <->
      (forall P : A -> HProp, merely {a : A & P a} ->
       merely {a : A & (P a * forall b, R b a -> ~ P b)%type}).
  Proof.
    split.
    - intros wf. exact (wellfounded_merely_minimal).
    - exact merely_minimal_wellfounded.
  Qed.

  (** Under excluded middle a subset is merely inhabited exactly when
      not every element lies outside it. *)
  Lemma merely_inhabited_iff_nonempty (P : A -> HProp)
    : merely {a : A & P a} <-> ~ (forall a, ~ P a).
  Proof.
    split.
    - intros h no. revert h. apply Trunc_rec. intros [a Pa]. exact (no a Pa).
    - intros ne. destruct (LEM (merely {a : A & P a}) _) as [h | h]; [exact h|].
      destruct (ne (fun a Pa => h (tr (a; Pa)))).
  Qed.

  (** Lemma 10.3.8 with the Book's "nonempty". *)
  Corollary iswellfounded_iff_minimal_nonempty
    : IsWellFounded R <->
      (forall P : A -> HProp, ~ (forall a, ~ P a) ->
       merely {a : A & (P a * forall b, R b a -> ~ P b)%type}).
  Proof.
    refine (iff_compose iswellfounded_iff_merely_minimal _).
    split.
    - intros min P ne. exact (min P (snd (merely_inhabited_iff_nonempty P) ne)).
    - intros min P h. exact (min P (fst (merely_inhabited_iff_nonempty P) h)).
  Qed.
End Minimal.
