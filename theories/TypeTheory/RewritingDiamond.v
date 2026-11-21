(** Local diagrams that give confluence, and the Hindley-Rosen lemma.
    A relation [R] has the diamond property when two one-step reducts
    of one element reduce in one step to a common element; it is
    subcommutative when they do so in at most one step each; it is
    strongly confluent (Huet) when one reduces to the common element in
    any number of steps and the other in at most one. Each is weaker
    than the one before, and the last gives semi-confluence, so
    confluence (TypeTheory/Rewriting): against a one-step reduct [b] of
    [a], walk along a reduction [a ↠ c], keeping a common reduct that the
    current element reaches in at most one step, so that strong
    confluence can be applied again at the next step.

    Confluence depends only on the reduction: two relations with the
    same reductions are confluent together (Rosen). Hindley and Rosen's
    lemma: if [R] and [S] are confluent and commute, their union is
    confluent. The relation [Q] with [Q a b] when [a ↠_R b] or
    [a ↠_S b] has the diamond property, by the confluence of [R] and of
    [S] and their commutation, and [Q] has the same reductions as the
    union.

    Original, following Klop, "Term rewriting systems: a tutorial", CWI
    Note CS-N8701 (1987), section 1: Definition 1.1 (iii) and (v)
    (commutation, subcommutativity), page 2; Exercise 1.7 (1) (Rosen)
    and (2) (Hindley; here for two relations, there for any family of
    pairwise commuting ones), page 6, and (10) (Huet's strong
    confluence), page 7, pages of the note.

    Contents:
    1. Diamonds, subcommutativity and strong confluence
    2. Strong confluence gives confluence
    3. Confluence depends only on the reduction
    4. The Hindley-Rosen lemma

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import GraphPaths.
From Quince.TypeTheory Require Import Rewriting.

Section Diamond.

  Context {A : Type}.

  (** * 1. Diamonds, subcommutativity and strong confluence *)

  (** At most one step: [c ≡ d] or [c → d]. *)
  Definition refl_step (R : Relation A) (c d : A) : Type := (c = d) + R c d.

  Example refl_step_refl (R : Relation A) (c : A) : refl_step R c c := inl idpath.

  Definition reduces_of_refl_step {R : Relation A} {c d : A} (s : refl_step R c d)
    : reduces R c d
    := match s with
       | inl p => transport (reduces R c) p (reduces_refl R c)
       | inr r => reduces_step r
       end.

  Example reduces_of_refl_step_inr (R : Relation A) (c d : A) (r : R c d)
    : reduces_of_refl_step (inr r : refl_step R c d) = reduces_step r
    := idpath.

  Definition IsDiamond (R : Relation A) : Type
    := forall a b c, R a b -> R a c -> {d : A & R b d * R c d}.

  Definition IsSubcommutative (R : Relation A) : Type
    := forall a b c, R a b -> R a c -> {d : A & refl_step R b d * refl_step R c d}.

  Definition IsStronglyConfluent (R : Relation A) : Type
    := forall a b c, R a b -> R a c -> {d : A & reduces R b d * refl_step R c d}.

  Definition subcommutative_of_diamond {R : Relation A} (h : IsDiamond R)
    : IsSubcommutative R
    := fun a b c r r' => let w := h a b c r r' in (w.1; (inr (fst w.2), inr (snd w.2))).

  Definition stronglyconfluent_of_subcommutative {R : Relation A} (h : IsSubcommutative R)
    : IsStronglyConfluent R
    := fun a b c r r' =>
         let w := h a b c r r' in (w.1; (reduces_of_refl_step (fst w.2), snd w.2)).

  (** The empty relation has the diamond property vacuously. *)
  Example isdiamond_empty : IsDiamond (fun _ _ : A => Empty)
    := fun _ _ _ r _ => Empty_rec r.

  (** * 2. Strong confluence gives confluence *)

  (** The strip: against [a → b], along [a ↠ c], a common reduct that
      [c] reaches in at most one step. *)
  Lemma strip_strongly_confluent {R : Relation A} (h : IsStronglyConfluent R) (c : A)
    : forall a, reduces R a c
      -> forall b, R a b -> {d : A & refl_step R c d * reduces R b d}.
  Proof.
    intros a p.
    refine (gpaths_ind (E := R)
              (fun u _ => forall b, R u b -> {d : A & refl_step R c d * reduces R b d})
              (fun b r => (b; (inr r, reduces_refl R b))) _ p).
    intros u v r q IH b rb.
    destruct (h u b v rb r) as [d1 [pb [e | r1]]].
    - (* [v ≡ d1]: [b ↠ v ↠ c] *)
      destruct e. exact (c; (inl idpath, reduces_trans pb q)).
    - destruct (IH d1 r1) as [d [s pd]].
      exact (d; (s, reduces_trans pb pd)).
  Defined. (* computes: the Example confluent_of_stronglyconfluent_step reduces through it *)

  Theorem semiconfluent_of_stronglyconfluent {R : Relation A} (h : IsStronglyConfluent R)
    : IsSemiConfluent R.
  Proof.
    intros a b c r p.
    destruct (strip_strongly_confluent h c a p b r) as [d [s pd]].
    exact (d; (pd, reduces_of_refl_step s)).
  Defined. (* computes: the Example confluent_of_stronglyconfluent_step reduces through it *)

  Corollary confluent_of_stronglyconfluent {R : Relation A} (h : IsStronglyConfluent R)
    : IsConfluent R.
  Proof. exact (confluent_of_semiconfluent (semiconfluent_of_stronglyconfluent h)).
  Defined. (* computes: the Example confluent_of_stronglyconfluent_step reduces through it *)

  Corollary confluent_of_subcommutative {R : Relation A} (h : IsSubcommutative R)
    : IsConfluent R.
  Proof. exact (confluent_of_stronglyconfluent (stronglyconfluent_of_subcommutative h)).
  Defined. (* data: returns a common reduct *)

  Corollary confluent_of_diamond {R : Relation A} (h : IsDiamond R) : IsConfluent R.
  Proof. exact (confluent_of_subcommutative (subcommutative_of_diamond h)).
  Defined. (* data: returns a common reduct *)

  (** The common reduct computes: against [a → b] and the empty
      reduction of [a], strong confluence joins at [b]. *)
  Example confluent_of_stronglyconfluent_step {R : Relation A} (h : IsStronglyConfluent R)
    (a b : A) (r : R a b)
    : confluent_of_stronglyconfluent h a b a (reduces_step r) (reduces_refl R a)
      = (b; (reduces_refl R b, reduces_step r))
    := idpath.

  (** Confluence is the diamond property of the reduction. *)
  Theorem confluent_iff_diamond_reduces (R : Relation A)
    : IsConfluent R <-> IsDiamond (reduces R).
  Proof. split; exact idmap. Defined. (* data: both directions are the identity *)

  (** * 3. Confluence depends only on the reduction *)

  Theorem confluent_of_same_reduces {R S : Relation A}
    (f : forall a b, reduces R a b -> reduces S a b)
    (g : forall a b, reduces S a b -> reduces R a b) (h : IsConfluent R)
    : IsConfluent S.
  Proof.
    intros a b c p q.
    destruct (h a b c (g _ _ p) (g _ _ q)) as [d [pb pc]].
    exact (d; (f _ _ pb, f _ _ pc)).
  Defined. (* data: returns a common reduct *)

  (** Rosen: if [R] is subcommutative and [S] has the same reductions,
      [S] is confluent. *)
  Corollary confluent_of_subcommutative_same_reduces {R S : Relation A}
    (f : forall a b, reduces R a b -> reduces S a b)
    (g : forall a b, reduces S a b -> reduces R a b) (h : IsSubcommutative R)
    : IsConfluent S.
  Proof. exact (confluent_of_same_reduces f g (confluent_of_subcommutative h)).
  Defined. (* data: returns a common reduct *)

  (** * 4. The Hindley-Rosen lemma *)

  (** [R] commutes with [S]: an [R]-reduct and an [S]-reduct of one
      element are joined by an [S]-reduction and an [R]-reduction. *)
  Definition Commute (R S : Relation A) : Type
    := forall a b c, reduces R a b -> reduces S a c -> {d : A & reduces S b d * reduces R c d}.

  Definition union_rel (R S : Relation A) : Relation A := fun a b => R a b + S a b.

  Example union_rel_inl (R S : Relation A) (a b : A) (r : R a b) : union_rel R S a b := inl r.

  (** An element reduces in [R] or in [S]. *)
  Local Definition either_reduces (R S : Relation A) : Relation A
    := fun a b => reduces R a b + reduces S a b.

  Lemma isdiamond_either_reduces {R S : Relation A} (hR : IsConfluent R) (hS : IsConfluent S)
    (hRS : Commute R S)
    : IsDiamond (either_reduces R S).
  Proof.
    intros a b c [p | p] [q | q].
    - destruct (hR a b c p q) as [d [pb pc]]. exact (d; (inl pb, inl pc)).
    - destruct (hRS a b c p q) as [d [pb pc]]. exact (d; (inr pb, inl pc)).
    - destruct (hRS a c b q p) as [d [pc pb]]. exact (d; (inl pb, inr pc)).
    - destruct (hS a b c p q) as [d [pb pc]]. exact (d; (inr pb, inr pc)).
  Defined. (* data: returns a common reduct *)

  Theorem hindley_rosen {R S : Relation A} (hR : IsConfluent R) (hS : IsConfluent S)
    (hRS : Commute R S)
    : IsConfluent (union_rel R S).
  Proof.
    refine (confluent_of_same_reduces _ _ (confluent_of_diamond
              (isdiamond_either_reduces hR hS hRS))).
    - intros a b p. refine (reduces_flatten (reduces_map (fun u v q => _) p)).
      destruct q as [q | q].
      + exact (reduces_map (fun _ _ r => inl r) q).
      + exact (reduces_map (fun _ _ r => inr r) q).
    - intros a b p. refine (reduces_map (fun u v s => _) p).
      destruct s as [r | r].
      + exact (inl (reduces_step r)).
      + exact (inr (reduces_step r)).
  Defined. (* data: returns a common reduct *)

End Diamond.
