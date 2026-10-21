(** Normal forms of a rewriting relation: weak and strong
    normalisation, unique normal forms and the normal form property.
    An element is a normal form when it has no one-step reduct, and a
    normal form of [a] is a reduct of [a] that is one, carried with its
    reduction. [R] is weakly normalising when every element has a normal
    form, and strongly normalising when every element is accessible for
    the converse of [R]: the constructive reading of Klop's "every
    reduction sequence terminates", which gives well-founded induction
    along reductions.

    A reduction out of a normal form is empty, so it ends where it
    starts. From this, Church-Rosser gives the normal form property (a
    normal form convertible with [b] is a reduct of [b]), which gives
    unique normal forms; and unique normal forms with weak normalisation
    give confluence, joining two reducts at their normal form. A
    strongly normalising relation whose reducibility is decidable is
    weakly normalising: well-founded recursion follows one-step reducts
    until none is left, and the normal form computes. Under Church-Rosser
    and weak normalisation, two elements are convertible exactly when
    their normal forms are equal, so conversion is decidable on a type
    with decidable paths.

    Original, following Klop, "Term rewriting systems: a tutorial", CWI
    Note CS-N8701 (1987), section 1: Definition 1.3 (i)-(v) and
    Theorem 1.6 (i) and (iii), pages 3 and 5 of the note.

    Contents:
    1. Normal forms and normalisation
    2. Unique normal forms and the normal form property
    3. Normal forms by well-founded recursion
    4. Conversion as equality of normal forms

    Layer: TypeTheory.
    Dependencies: Combinatorics GraphPaths; OrderTheory WellFounded;
    TypeTheory Rewriting; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import GraphPaths.
From Quince.OrderTheory Require Import WellFounded.
From Quince.TypeTheory Require Import Rewriting.

(** * 1. Normal forms and normalisation *)

Section NormalForm.

  Context {A : Type}.

  Definition IsNormalForm (R : Relation A) (a : A) : Type := forall b, R a b -> Empty.

  (** A normal form of [a], with the reduction reaching it. *)
  Definition NormalFormOf (R : Relation A) (a : A) : Type
    := {n : A & reduces R a n * IsNormalForm R n}.

  Definition IsWeaklyNormalising (R : Relation A) : Type := forall a, NormalFormOf R a.

  (** Every element is accessible for the converse of [R]: below [a]
      lie its one-step reducts. *)
  Definition IsStronglyNormalising (R : Relation A) : Type
    := IsWellFounded (fun a b => R b a).

  (** The empty relation: every element is its own normal form. *)
  Example normalformof_empty (a : A) : NormalFormOf (fun _ _ => Empty) a
    := (a; (gnil a, fun _ e => e)).

  Example isstronglynormalising_empty : IsStronglyNormalising (fun _ _ : A => Empty)
    := fun a => acc (fun _ e => Empty_rec e).

  (** A reduction out of a normal form has no steps. *)
  Definition path_reduces_normalform {R : Relation A} {a b : A} (h : IsNormalForm R a)
    (p : reduces R a b) : a = b.
  Proof.
    destruct p as [[|n] p].
    - exact p.
    - destruct p as [v [r _]]. destruct (h v r).
  Defined. (* computes: the Example path_reduces_normalform_nil reduces through it *)

  Example path_reduces_normalform_nil {R : Relation A} {a : A} (h : IsNormalForm R a)
    : path_reduces_normalform h (reduces_refl R a) = idpath
    := idpath.

  (** * 2. Unique normal forms and the normal form property *)

  (** Two normal forms of one element are equal. *)
  Definition HasUniqueNormalForms (R : Relation A) : Type
    := forall a b c, reduces R a b -> reduces R a c -> IsNormalForm R b -> IsNormalForm R c
       -> b = c.

  (** A normal form is a reduct of everything convertible with it. *)
  Definition HasNormalFormProperty (R : Relation A) : Type
    := forall a b, IsNormalForm R a -> convertible R a b -> reduces R b a.

  Example hasuniquenormalforms_empty : HasUniqueNormalForms (fun _ _ : A => Empty)
    := fun a b c p q _ _ =>
         (path_reduces_normalform (fun _ e => e) p)^ @ path_reduces_normalform (fun _ e => e) q.

  (** Klop, Theorem 1.6 (i), first half: CR gives NF. *)
  Theorem normalformproperty_of_churchrosser {R : Relation A} (h : IsChurchRosser R)
    : HasNormalFormProperty R.
  Proof.
    intros a b ha p.
    destruct (h a b p) as [d [pa pb]].
    exact (transport (reduces R b) (path_reduces_normalform ha pa)^ pb).
  Defined. (* data: returns the reduction to the normal form *)

  (** Klop, Theorem 1.6 (i), second half: NF gives UN. *)
  Theorem uniquenormalforms_of_normalformproperty {R : Relation A}
    (h : HasNormalFormProperty R) : HasUniqueNormalForms R.
  Proof.
    intros a b c pb pc hb hc.
    exact (path_reduces_normalform hc
             (h b c hb (convertible_trans (convertible_sym (convertible_of_reduces pb))
                          (convertible_of_reduces pc))))^.
  Defined. (* data: a path in a type that need not be a set *)

  Corollary uniquenormalforms_of_confluent {R : Relation A} (h : IsConfluent R)
    : HasUniqueNormalForms R.
  Proof.
    exact (uniquenormalforms_of_normalformproperty
             (normalformproperty_of_churchrosser (churchrosser_of_confluent h))).
  Defined. (* data: a path in a type that need not be a set *)

  (** Klop, Theorem 1.6 (iii): UN and WN give CR, joining two reducts
      at their common normal form. *)
  Theorem confluent_of_uniquenormalforms {R : Relation A} (hu : HasUniqueNormalForms R)
    (hw : IsWeaklyNormalising R) : IsConfluent R.
  Proof.
    intros a b c pb pc.
    destruct (hw b) as [nb [qb hb]], (hw c) as [nc [qc hc]].
    exact (nb; (qb, transport (reduces R c)
                       (hu a nb nc (reduces_trans pb qb) (reduces_trans pc qc) hb hc)^ qc)).
  Defined. (* data: returns a common reduct *)

  (** * 3. Normal forms by well-founded recursion *)

  (** Each element has a one-step reduct, found, or is a normal form. *)
  Definition IsReducibilityDecidable (R : Relation A) : Type
    := forall a, {b : A & R a b} + IsNormalForm R a.

  Example isreducibilitydecidable_empty : IsReducibilityDecidable (fun _ _ : A => Empty)
    := fun _ => inr (fun _ e => e).

  (** Strong normalisation with decidable reducibility gives weak
      normalisation: step to a reduct while there is one. *)
  Definition normalising_of_strongly_normalising {R : Relation A}
    (hs : IsStronglyNormalising R) (hd : IsReducibilityDecidable R)
    : IsWeaklyNormalising R
    := @wf_ind A (fun a b => R b a) hs (NormalFormOf R)
         (fun a IH => match hd a with
                      | inl (b; r) => let n := IH b r in (n.1; (gcons r (fst n.2), snd n.2))
                      | inr ha => (a; (gnil a, ha))
                      end).

  (** * 4. Conversion as equality of normal forms *)

  Definition convertible_of_path_normalform {R : Relation A} (hw : IsWeaklyNormalising R)
    {a b : A} (e : (hw a).1 = (hw b).1) : convertible R a b
    := convertible_trans (convertible_of_reduces (fst (hw a).2))
         (convertible_sym (convertible_of_reduces
            (transport (reduces R b) e^ (fst (hw b).2)))).

  (** Under Church-Rosser, convertible elements have one normal form. *)
  Theorem path_normalform_of_convertible {R : Relation A} (hc : IsChurchRosser R)
    (hw : IsWeaklyNormalising R) {a b : A} (p : convertible R a b) : (hw a).1 = (hw b).1.
  Proof.
    pose (q := convertible_trans (convertible_sym (convertible_of_reduces (fst (hw a).2)))
                 (convertible_trans p (convertible_of_reduces (fst (hw b).2)))).
    exact (path_reduces_normalform (snd (hw b).2)
             (normalformproperty_of_churchrosser hc _ _ (snd (hw a).2) q))^.
  Defined. (* data: a path in a type that need not be a set *)

  Corollary convertible_iff_path_normalform {R : Relation A} (hc : IsChurchRosser R)
    (hw : IsWeaklyNormalising R) (a b : A)
    : convertible R a b <-> (hw a).1 = (hw b).1.
  Proof. exact (path_normalform_of_convertible hc hw, convertible_of_path_normalform hw).
  Defined. (* data: both directions *)

  (** Conversion is decided by comparing normal forms. *)
  Definition decidable_convertible `{DecidablePaths A} {R : Relation A}
    (hc : IsChurchRosser R) (hw : IsWeaklyNormalising R) (a b : A)
    : Decidable (convertible R a b)
    := match dec_paths (hw a).1 (hw b).1 with
       | inl e => inl (convertible_of_path_normalform hw e)
       | inr ne => inr (fun p => ne (path_normalform_of_convertible hc hw p))
       end.

End NormalForm.

(** * Example: subtracting two *)

(** [n + 2 → n]: the normal forms are [0] and [1], and the normal form
    of [n] is its parity. *)
Definition drop_two (a b : nat) : Type
  := match a with
     | S (S a') => a' = b
     | _ => Empty
     end.

Definition isreducibilitydecidable_drop_two : IsReducibilityDecidable drop_two
  := fun a => match a return {b : nat & drop_two a b} + IsNormalForm drop_two a with
              | S (S a') => inl (a'; idpath)
              | O => inr (fun _ e => e)
              | S O => inr (fun _ e => e)
              end.

(** [n] and [n + 1] are accessible together, by induction on [n]. *)
Definition accessible_drop_two (n : nat)
  : Accessible (fun a b => drop_two b a) n * Accessible (fun a b => drop_two b a) (S n).
Proof.
  induction n as [|n [hn hsn]].
  - split; apply acc; intros _ [].
  - refine (hsn, acc _). intros b e. cbn in e. destruct e. exact hn.
Defined. (* computes: the normal form Examples recurse along it *)

Definition isstronglynormalising_drop_two : IsStronglyNormalising drop_two
  := fun n => fst (accessible_drop_two n).

Definition normalform_drop_two : IsWeaklyNormalising drop_two
  := normalising_of_strongly_normalising isstronglynormalising_drop_two
       isreducibilitydecidable_drop_two.

Example normalform_drop_two_seven : (normalform_drop_two 7%nat).1 = 1%nat := idpath.

Example normalform_drop_two_steps : (fst (normalform_drop_two 6%nat).2).1 = 3%nat := idpath.
