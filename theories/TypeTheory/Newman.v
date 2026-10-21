(** Local confluence and Newman's lemma. [R] is locally (weakly)
    confluent when two one-step reducts of one element are joinable.
    Local confluence does not give confluence: Hindley's four-element
    system [a ← b ⇄ c → d] is locally confluent, yet [b] reduces to the
    two distinct normal forms [a] and [d]. With strong normalisation it
    does (Newman's lemma), by Huet's proof: by well-founded induction
    along reductions, two reductions [a → b₁ ↠ b] and [a → c₁ ↠ c] are
    joined by closing the local peak at [b₁, c₁] to some [d], then
    joining [b] with [d] by the hypothesis at [b₁], and [c] with that
    join by the hypothesis at [c₁].

    A complete system (strongly normalising and locally confluent) with
    decidable reducibility thus has computable normal forms that decide
    conversion on a type with decidable paths.

    Original, following Klop, "Term rewriting systems: a tutorial", CWI
    Note CS-N8701 (1987), section 1: Definition 1.1 (iv) (WCR),
    Theorem 1.6 (ii) and Hindley's counterexample to WCR ⇒ CR in Figure
    3, pages 2, 5 and 6 of the note; the proof of Newman's lemma is Huet's, "Confluent
    reductions" (J. ACM 27, 1980), which Klop cites for it.

    Contents:
    1. Local confluence
    2. Newman's lemma
    3. Complete systems decide conversion
    4. Hindley's counterexample
    5. Subtracting two decides parity

    Layer: TypeTheory.
    Dependencies: Combinatorics GraphPaths; OrderTheory WellFounded;
    TypeTheory Rewriting, NormalForm; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import GraphPaths.
From Quince.OrderTheory Require Import WellFounded.
From Quince.TypeTheory Require Import Rewriting NormalForm.

(** * 1. Local confluence *)

Section Newman.

  Context {A : Type}.

  Definition IsLocallyConfluent (R : Relation A) : Type
    := forall a b c, R a b -> R a c -> Joinable R b c.

  Definition locallyconfluent_of_confluent {R : Relation A} (h : IsConfluent R)
    : IsLocallyConfluent R
    := fun a b c r r' => h a b c (reduces_step r) (reduces_step r').

  (** A reduction has no steps, or a first step. *)
  Definition reduces_cases {R : Relation A} {a c : A} (p : reduces R a c)
    : (a = c) + {b : A & R a b * reduces R b c}.
  Proof.
    destruct p as [[|n] p].
    - exact (inl p).
    - destruct p as [b [r q]]. exact (inr (b; (r, (n; q)))).
  Defined. (* computes: Newman's lemma cases on it, and its Example reduces through it *)

  Example reduces_cases_step {R : Relation A} {a b : A} (r : R a b)
    : reduces_cases (reduces_step r) = inr (b; (r, reduces_refl R b))
    := idpath.

  (** * 2. Newman's lemma *)

  (** Klop, Theorem 1.6 (ii): SN and WCR give CR. *)
  Theorem newman {R : Relation A} (hs : IsStronglyNormalising R) (hl : IsLocallyConfluent R)
    : IsConfluent R.
  Proof.
    intros a.
    refine (@wf_ind A (fun a b => R b a) hs
              (fun a => forall b c, reduces R a b -> reduces R a c -> Joinable R b c) _ a).
    clear a; intros a IH b c pb pc.
    destruct (reduces_cases pb) as [e | [b1 [rb qb]]].
    { destruct e. exact (c; (pc, reduces_refl R c)). }
    destruct (reduces_cases pc) as [e | [c1 [rc qc]]].
    { destruct e. exact (b; (reduces_refl R b, pb)). }
    (* close the local peak, then use the hypothesis at [b₁] and at [c₁] *)
    destruct (hl a b1 c1 rb rc) as [d [pbd pcd]].
    destruct (IH b1 rb b d qb pbd) as [e [pbe pde]].
    destruct (IH c1 rc c e qc (reduces_trans pcd pde)) as [f [pcf pef]].
    exact (f; (reduces_trans pbe pef, pcf)).
  Defined. (* computes: the Example newman_drop_two joins through it *)

  Corollary churchrosser_of_newman {R : Relation A} (hs : IsStronglyNormalising R)
    (hl : IsLocallyConfluent R) : IsChurchRosser R.
  Proof. exact (churchrosser_of_confluent (newman hs hl)).
  Defined. (* data: returns a common reduct *)

  (** * 3. Complete systems decide conversion *)

  (** Normal forms computed by well-founded recursion decide
      conversion. *)
  Definition decidable_convertible_of_complete `{DecidablePaths A} {R : Relation A}
    (hs : IsStronglyNormalising R) (hl : IsLocallyConfluent R)
    (hd : IsReducibilityDecidable R) (a b : A)
    : Decidable (convertible R a b)
    := decidable_convertible (churchrosser_of_newman hs hl)
         (normalising_of_strongly_normalising hs hd) a b.

End Newman.

(** * 4. Hindley's counterexample *)

(** [a ← b ⇄ c → d]. *)
Inductive hindley_point : Type := hindley_a | hindley_b | hindley_c | hindley_d.

Definition hindley_step (x y : hindley_point) : Type
  := match x, y with
     | hindley_b, hindley_a => Unit
     | hindley_b, hindley_c => Unit
     | hindley_c, hindley_b => Unit
     | hindley_c, hindley_d => Unit
     | _, _ => Empty
     end.

Definition isnormalform_hindley_a : IsNormalForm hindley_step hindley_a
  := fun y => match y with hindley_a | hindley_b | hindley_c | hindley_d => idmap end.

Definition isnormalform_hindley_d : IsNormalForm hindley_step hindley_d
  := fun y => match y with hindley_a | hindley_b | hindley_c | hindley_d => idmap end.

(** Two steps [x → y → z]. *)
Definition hindley_two_steps (x y z : hindley_point) (s : hindley_step x y)
  (t : hindley_step y z) : reduces hindley_step x z
  := gcons s (reduces_step t).

(** [b ↠ a] and [c ↠ a] in one and two steps; [b ↠ d] and [c ↠ d] in
    two and one. *)
Definition hindley_to_a (x : hindley_point) (s : hindley_step hindley_b x)
  : reduces hindley_step x hindley_a
  := match x return hindley_step hindley_b x -> reduces hindley_step x hindley_a with
     | hindley_a => fun _ => reduces_refl _ hindley_a
     | hindley_c => fun _ => hindley_two_steps hindley_c hindley_b hindley_a tt tt
     | _ => fun e => Empty_rec e
     end s.

Definition hindley_to_d (x : hindley_point) (s : hindley_step hindley_c x)
  : reduces hindley_step x hindley_d
  := match x return hindley_step hindley_c x -> reduces hindley_step x hindley_d with
     | hindley_d => fun _ => reduces_refl _ hindley_d
     | hindley_b => fun _ => hindley_two_steps hindley_b hindley_c hindley_d tt tt
     | _ => fun e => Empty_rec e
     end s.

Definition islocallyconfluent_hindley : IsLocallyConfluent hindley_step.
Proof.
  intros [] y z ry rz.
  - destruct y; destruct ry.
  - exact (hindley_a; (hindley_to_a y ry, hindley_to_a z rz)).
  - exact (hindley_d; (hindley_to_d y ry, hindley_to_d z rz)).
  - destruct y; destruct ry.
Defined. (* data: returns a common reduct *)

Example islocallyconfluent_hindley_peak
  : (islocallyconfluent_hindley hindley_b hindley_a hindley_c tt tt).1 = hindley_a
  := idpath.

(** Two normal forms of [b]: local confluence alone does not give
    confluence. *)
Theorem not_confluent_hindley : ~ IsConfluent hindley_step.
Proof.
  intros h.
  destruct (h hindley_b hindley_a hindley_d (reduces_step (R := hindley_step) (a := hindley_b) (b := hindley_a) tt)
              (hindley_two_steps hindley_b hindley_c hindley_d tt tt)) as [e [pa pd]].
  pose (q := path_reduces_normalform isnormalform_hindley_a pa
             @ (path_reduces_normalform isnormalform_hindley_d pd)^).
  exact (transport (fun x => match x with hindley_a => Unit | _ => Empty end) q tt).
Qed.

(** * 5. Subtracting two decides parity *)

Definition islocallyconfluent_drop_two : IsLocallyConfluent drop_two.
Proof.
  intros [|[|a]] b c rb rc; [destruct rb | destruct rb | ].
  destruct rb, rc. exact (joinable_refl _ a).
Defined. (* data: returns a common reduct *)

Definition decide_parity (a b : nat) : Bool
  := match decidable_convertible_of_complete isstronglynormalising_drop_two
             islocallyconfluent_drop_two isreducibilitydecidable_drop_two a b with
     | inl _ => true
     | inr _ => false
     end.

Example decide_parity_odd : decide_parity 9%nat 3%nat = true := idpath.

Example decide_parity_mixed : decide_parity 9%nat 4%nat = false := idpath.

(** The common reduct computes through Newman's lemma. *)
Example newman_drop_two
  : (newman isstronglynormalising_drop_two islocallyconfluent_drop_two 6%nat 2%nat 4%nat
       (gcons (E := drop_two) (u := 6%nat) (v := 4%nat) idpath
          (reduces_step (R := drop_two) (a := 4%nat) idpath))
       (reduces_step (R := drop_two) (a := 6%nat) idpath)).1 = 2%nat
  := idpath.
