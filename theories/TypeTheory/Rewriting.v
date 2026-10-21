(** Abstract rewriting: reduction, conversion, joinability and
    confluence. A relation [R] on a type [A] is a rewriting relation, its
    elements one-step reductions. Reduction [a ↠ b] is a path of
    [R]-steps from [a] to [b] in the sense of Combinatorics/GraphPaths,
    so it is the reflexive and transitive closure of [R], kept with its
    steps; conversion [a = b] is a path of steps in the symmetric closure.
    Two elements are joinable when they reduce to a common element.

    [R] is confluent when any two reducts of one element are joinable,
    semi-confluent when a one-step reduct and a reduct are, and
    Church-Rosser when any two convertible elements are. The three are
    equivalent: confluence gives semi-confluence at once,
    semi-confluence gives Church-Rosser by induction on the conversion,
    peeling one step at a time, and Church-Rosser gives confluence since
    two reducts of one element are convertible. Joinable elements are
    convertible, so under Church-Rosser conversion is joinability.

    Every notion here is a type, not a proposition: a joinability carries
    its common reduct and the two reductions, so the proofs compute.

    Original, following Klop, "Term rewriting systems: a tutorial", CWI
    Note CS-N8701 (1987), section 1: Definition 1.1 (reduction,
    conversion, confluence) and Proposition 1.2, (i) iff (v) iff (vi),
    page 3 of the note.

    Contents:
    1. Reduction and conversion
    2. Joinability and confluence
    3. Confluence, semi-confluence and Church-Rosser

    Layer: TypeTheory.
    Dependencies: Combinatorics GraphPaths; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import GraphPaths.

(** * 1. Reduction and conversion *)

Section Rewriting.

  Context {A : Type}.

  (** [a ↠ b]: a finite sequence of [R]-steps from [a] to [b]. *)
  Definition reduces (R : Relation A) : Relation A := gpaths R.

  (** [a = b]: a sequence of steps of [R] taken either way. *)
  Definition convertible (R : Relation A) : Relation A := gpaths (symmetric_closure R).

  Definition reduces_refl (R : Relation A) (a : A) : reduces R a a := gnil a.

  Definition reduces_step {R : Relation A} {a b : A} (r : R a b) : reduces R a b
    := gcons r (gnil b).

  Definition reduces_trans {R : Relation A} {a b c : A} (p : reduces R a b) (q : reduces R b c)
    : reduces R a c
    := gconcat p q.

  (** A two-step reduction has length two. *)
  Example reduces_two_steps (R : Relation A) (a b c : A) (r : R a b) (r' : R b c)
    : (gcons r (reduces_step r') : reduces R a c).1 = 2%nat
    := idpath.

  (** A reduction in a smaller relation is one in a larger. *)
  Definition reduces_map {R S : Relation A} (f : forall a b, R a b -> S a b) {a b : A}
    (p : reduces R a b) : reduces S a b
    := gfoldr (E := R) (B := fun u => reduces S u b) (fun u v r q => gcons (f u v r) q)
         (gnil b) p.

  (** A reduction made of reductions is a reduction. *)
  Definition reduces_flatten {R : Relation A} {a b : A} (p : reduces (reduces R) a b)
    : reduces R a b
    := gfoldr (E := reduces R) (B := fun u => reduces R u b) (fun u v q acc => gconcat q acc)
         (gnil b) p.

  Definition convertible_of_reduces {R : Relation A} {a b : A} (p : reduces R a b)
    : convertible R a b
    := reduces_map (fun _ _ r => inl r) p.

  Definition convertible_sym {R : Relation A} {a b : A} (p : convertible R a b)
    : convertible R b a
    := greverse_in_closure p.

  Definition convertible_trans {R : Relation A} {a b c : A} (p : convertible R a b)
    (q : convertible R b c) : convertible R a c
    := gconcat p q.

  Example convertible_back_step (R : Relation A) (a b : A) (r : R b a)
    : convertible R a b
    := gcons (inr r) (gnil b).

  (** * 2. Joinability and confluence *)

  Definition Joinable (R : Relation A) (b c : A) : Type
    := {d : A & reduces R b d * reduces R c d}.

  Example joinable_refl (R : Relation A) (a : A) : Joinable R a a
    := (a; (gnil a, gnil a)).

  Definition IsConfluent (R : Relation A) : Type
    := forall a b c, reduces R a b -> reduces R a c -> Joinable R b c.

  Definition IsSemiConfluent (R : Relation A) : Type
    := forall a b c, R a b -> reduces R a c -> Joinable R b c.

  Definition IsChurchRosser (R : Relation A) : Type
    := forall a b, convertible R a b -> Joinable R a b.

  Definition joinable_sym {R : Relation A} {b c : A} (j : Joinable R b c) : Joinable R c b
    := (j.1; (snd j.2, fst j.2)).

  (** Joinable elements are convertible. *)
  Definition convertible_of_joinable {R : Relation A} {b c : A} (j : Joinable R b c)
    : convertible R b c
    := convertible_trans (convertible_of_reduces (fst j.2))
         (convertible_sym (convertible_of_reduces (snd j.2))).

  (** * 3. Confluence, semi-confluence and Church-Rosser *)

  Definition semiconfluent_of_confluent {R : Relation A} (h : IsConfluent R)
    : IsSemiConfluent R
    := fun a b c r p => h a b c (reduces_step r) p.

  (** Semi-confluence gives Church-Rosser: along the conversion from
      [a] to [b], each element is joinable with [b]. *)
  Theorem churchrosser_of_semiconfluent {R : Relation A} (h : IsSemiConfluent R)
    : IsChurchRosser R.
  Proof.
    intros a b p.
    refine (gpaths_ind (E := symmetric_closure R) (fun u _ => Joinable R u b)
              (joinable_refl R b) _ p).
    intros u v [r | r] _ [d [pv pb]].
    - (* [u → v]: [u ↠ d] through [v] *)
      exact (d; (gcons r pv, pb)).
    - (* [v → u]: semi-confluence at [v] joins [u] with [d] *)
      destruct (h v u d r pv) as [d' [pu pd]].
      exact (d'; (pu, reduces_trans pb pd)).
  Defined. (* computes: the Example churchrosser_of_semiconfluent_step reduces through it *)

  (** Church-Rosser gives confluence: two reducts of [a] are
      convertible through [a]. *)
  Theorem confluent_of_churchrosser {R : Relation A} (h : IsChurchRosser R) : IsConfluent R.
  Proof.
    intros a b c p q.
    exact (h b c (convertible_trans (convertible_sym (convertible_of_reduces p))
                    (convertible_of_reduces q))).
  Defined. (* computes: an Example of RewritingDiamond reduces through it *)

  Corollary confluent_of_semiconfluent {R : Relation A} (h : IsSemiConfluent R)
    : IsConfluent R.
  Proof. exact (confluent_of_churchrosser (churchrosser_of_semiconfluent h)).
  Defined. (* computes: an Example of RewritingDiamond reduces through it *)

  Corollary churchrosser_of_confluent {R : Relation A} (h : IsConfluent R)
    : IsChurchRosser R.
  Proof. exact (churchrosser_of_semiconfluent (semiconfluent_of_confluent h)).
  Defined. (* data: returns a common reduct *)

  (** The common reduct computes: a one-step conversion [a → b] is
      joined at [b]. *)
  Example churchrosser_of_semiconfluent_step {R : Relation A} (h : IsSemiConfluent R)
    (a b : A) (r : R a b)
    : churchrosser_of_semiconfluent h a b (convertible_of_reduces (reduces_step r))
      = (b; (reduces_step r, reduces_refl R b))
    := idpath.

  (** Under Church-Rosser, conversion is joinability. *)
  Corollary convertible_iff_joinable {R : Relation A} (h : IsChurchRosser R) (a b : A)
    : convertible R a b <-> Joinable R a b.
  Proof. exact (h a b, convertible_of_joinable). Defined. (* data: both directions *)

End Rewriting.
