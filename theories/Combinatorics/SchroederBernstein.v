(** The Cantor–Schröder–Bernstein theorem, in Escardó's form for types:
    under excluded middle, two types that embed into each other are
    equivalent. For [f : A → B] and [g : B → A], a point [a] of [A] is
    a perfect image of [g] relative to [f] when every [a₀] with
    [(g ∘ f)ⁿ a₀ = a] lies in the image of [g]; when [g] is an
    embedding this is a proposition, so excluded middle decides it.
    König's map sends a perfect image [a] to its preimage under [g] and
    any other [a] to [f a]. It is injective when [f] is, and has a
    section when [f] and [g] are embeddings: the section sends [b] to
    [g b] when [g b] is a perfect image, and otherwise to the point of
    the fiber of [f] over [b], which excluded middle shows is there and
    is not a perfect image. An injective map with a section is an
    equivalence. Between sets the injections are the embeddings, which
    gives the classical theorem.

    Adapted from agda-unimath (commit 75518656), modules
    foundation.perfect-images ([is-perfect-image],
    [is-prop-is-perfect-image], [fiber-is-perfect-image],
    [inverse-of-perfect-image], [previous-perfect-image],
    [perfect-image-has-distinct-image], [has-not-perfect-fiber],
    [has-not-perfect-fiber-is-nonperfect-image]),
    foundation.cantor-schroder-bernstein-decidable-embeddings
    ([map-construction-Cantor-Schröder-Bernstein],
    [map-section-construction-Cantor-Schröder-Bernstein],
    [is-injective-map-construction-Cantor-Schröder-Bernstein'],
    [is-equiv-map-construction-Cantor-Schröder-Bernstein]) and
    foundation.cantor-schroder-bernstein-escardo
    ([Cantor-Schröder-Bernstein-Escardó], [Cantor-Schröder-Bernstein]);
    Egbert Rijke, Fredrik Bakke, Elisabeth Stenholm and the agda-unimath
    contributors, after Martín Escardó's TypeTopology formalisation and
    König (1906). agda-unimath decides perfect images under the weak
    limited principle of omniscience for decidable embeddings; here
    excluded middle decides them for all embeddings, so the refinement
    is not ported. The Cantor–Schröder–Bernstein theorem is the 25th of
    Freek Wiedijk's list of 100 theorems, as agda-unimath records.

    Contents:
    1. Perfect images
    2. König's construction
    3. The theorem

    Layer: Combinatorics.
    Dependencies: HoTT Basics, Types, Truncations.Core,
    Universes.HSet, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet
  ExcludedMiddle Spaces.Nat.Core.

(** * 1. Perfect images *)

Section PerfectImages.

Context {A B : Type} (f : A -> B) (g : B -> A).

(** [a] is a perfect image when every origin [a₀] of [a] under the
    iterates of [g ∘ f] is in the image of [g]. *)
Definition IsPerfectImage (a : A) : Type
  := forall (a0 : A) (n : nat), nat_iter n (g o f) a0 = a -> hfiber g a0.

Instance ishprop_isperfectimage `{Funext} `{IsEmbedding g} (a : A)
  : IsHProp (IsPerfectImage a)
  := _.

(** A perfect image is in the image of [g]: take [n = 0]. *)
Definition perfect_image_hfiber {a : A} (r : IsPerfectImage a)
  : hfiber g a
  := r a 0%nat idpath.

Definition perfect_image_inv {a : A} (r : IsPerfectImage a) : B
  := (perfect_image_hfiber r).1.

Definition perfect_image_inv_beta {a : A} (r : IsPerfectImage a)
  : g (perfect_image_inv r) = a
  := (perfect_image_hfiber r).2.

(** If [g (f a)] is a perfect image, so is [a]. *)
Definition perfect_image_previous (a : A)
  (r : IsPerfectImage (g (f a))) : IsPerfectImage a
  := fun a0 n p => r a0 (S n) (ap (g o f) p).

(** [f] never sends a point outside the perfect images to the inverse
    of a perfect image. *)
Lemma perfect_image_distinct (a a0 : A) (nr : ~ IsPerfectImage a)
  (r : IsPerfectImage a0)
  : f a <> perfect_image_inv r.
Proof.
  intro p. apply nr, perfect_image_previous.
  exact (transport IsPerfectImage
           (ap g p @ perfect_image_inv_beta r)^ r).
Qed.

(** [b] has a fiber of [f] outside the perfect images. *)
Definition HasNonPerfectFiber (b : B) : Type
  := {s : hfiber f b & ~ IsPerfectImage s.1}.

Instance ishprop_hasnonperfectfiber `{Funext} `{IsEmbedding f} (b : B)
  : IsHProp (HasNonPerfectFiber b)
  := _.

(** If some origin of [g b] lies outside the image of [g], the origin
    one step later is a point of the fiber of [f] over [b] that is not
    a perfect image. *)
Lemma hasnonperfectfiber_origin (b : B) (n : nat) (a0 : A)
  (p : nat_iter n (g o f) a0 = g b) (na : ~ hfiber g a0)
  `{IsInjective B A g}
  : HasNonPerfectFiber b.
Proof.
  destruct n as [|n].
  - exact (Empty_rec (na (b; p^))).
  - exists (nat_iter n (g o f) a0; injective g _ _ p).
    intro r. exact (na (r a0 n idpath)).
Defined. (* data: the point of the fiber *)

End PerfectImages.

(** The successor [S] embeds [nat] into itself; [1] is a
    perfect image of [S] relative to [S] only if [0] is, and [0] is
    not, being outside the image of [S]. *)
Example not_perfect_image_succ_zero : ~ IsPerfectImage S S 0%nat.
Proof.
  intro r. destruct (perfect_image_hfiber S S r) as [b p].
  exact (neq_nat_zero_succ b p^).
Qed.

Example perfect_image_idmap {X : Type} (x : X)
  : IsPerfectImage idmap idmap x
  := fun a0 _ _ => (a0; idpath).

(** * 2. König's construction *)

Section Construction.

Context `{ExcludedMiddle} `{Funext} {A B : Type} (f : A -> B) (g : B -> A)
  `{IsEmbedding f} `{IsEmbedding g}.

(** König's map, by the case of a decision on perfect images. *)
Definition schroeder_bernstein_map' (a : A)
  (d : IsPerfectImage f g a + ~ IsPerfectImage f g a) : B
  := match d with
     | inl r => perfect_image_inv f g r
     | inr _ => f a
     end.

Definition schroeder_bernstein_map (a : A) : B
  := schroeder_bernstein_map' a (LEM (IsPerfectImage f g a) _).

Lemma isinj_schroeder_bernstein_map : IsInjective schroeder_bernstein_map.
Proof.
  intros x x'. unfold schroeder_bernstein_map.
  destruct (LEM (IsPerfectImage f g x) _) as [r|nr],
    (LEM (IsPerfectImage f g x') _) as [r'|nr']; cbn; intro p.
  - exact ((perfect_image_inv_beta f g r)^ @ ap g p
             @ perfect_image_inv_beta f g r').
  - exact (Empty_rec (perfect_image_distinct f g x' x nr' r p^)).
  - exact (Empty_rec (perfect_image_distinct f g x x' nr r' p)).
  - exact (injective f _ _ p).
Qed.

(** Outside the perfect images, the fiber of [f] over [b] has a point
    that is not a perfect image. *)
Lemma hasnonperfectfiber_not_perfect_image (b : B)
  (nr : ~ IsPerfectImage f g (g b))
  : HasNonPerfectFiber f g b.
Proof.
  destruct (LEM (HasNonPerfectFiber f g b) _) as [s|ns]; [exact s|].
  apply Empty_rec, nr. intros a0 n p.
  destruct (LEM (hfiber g a0) _) as [t|nt]; [exact t|].
  exact (Empty_rec (ns (hasnonperfectfiber_origin f g b n a0 p nt))).
Defined. (* data: the point of the fiber, used by the section *)

(** The section of König's map. *)
Definition schroeder_bernstein_section (b : B) : A
  := match LEM (IsPerfectImage f g (g b)) _ with
     | inl _ => g b
     | inr nr => (hasnonperfectfiber_not_perfect_image b nr).1.1
     end.

Lemma schroeder_bernstein_sect (b : B)
  : schroeder_bernstein_map (schroeder_bernstein_section b) = b.
Proof.
  unfold schroeder_bernstein_section.
  destruct (LEM (IsPerfectImage f g (g b)) _) as [r|nr].
  - unfold schroeder_bernstein_map.
    destruct (LEM (IsPerfectImage f g (g b)) _) as [r'|nr']; cbn.
    + exact (injective g _ _ (perfect_image_inv_beta f g r')).
    + exact (Empty_rec (nr' r)).
  - destruct (hasnonperfectfiber_not_perfect_image b nr) as [[a p] na].
    cbn. unfold schroeder_bernstein_map.
    destruct (LEM (IsPerfectImage f g a) _) as [r'|nr']; cbn.
    + exact (Empty_rec (na r')).
    + exact p.
Qed.

(** An injective map with a section is an equivalence. *)
Definition isequiv_schroeder_bernstein_map
  : IsEquiv schroeder_bernstein_map.
Proof.
  snapply isequiv_adjointify.
  - exact schroeder_bernstein_section.
  - exact schroeder_bernstein_sect.
  - intro a. apply isinj_schroeder_bernstein_map.
    apply schroeder_bernstein_sect.
Defined. (* data: the inverse map *)

End Construction.

(** * 3. The theorem *)

(** Escardó's Cantor–Schröder–Bernstein theorem: types that embed into
    each other are equivalent. *)
Theorem schroeder_bernstein `{ExcludedMiddle} `{Funext} {A B : Type}
  (f : A -> B) (g : B -> A) `{IsEmbedding f} `{IsEmbedding g}
  : A <~> B.
Proof.
  exact (Build_Equiv _ _ _ (isequiv_schroeder_bernstein_map f g)).
Defined. (* data: the equivalence *)

(** The classical theorem: sets that inject into each other are
    equivalent. *)
Theorem schroeder_bernstein_hset `{ExcludedMiddle} `{Funext} {A B : Type}
  `{IsHSet A} `{IsHSet B} (f : A -> B) (g : B -> A)
  `{IsInjective A B f} `{IsInjective B A g}
  : A <~> B.
Proof.
  rapply (schroeder_bernstein f g).
  - apply isembedding_isinj_hset. exact _.
  - apply isembedding_isinj_hset. exact _.
Defined. (* data: the equivalence *)

(** Mere embeddings both ways give a mere equivalence. *)
Theorem schroeder_bernstein_merely `{ExcludedMiddle} `{Funext}
  {A B : Type}
  : merely {f : A -> B & IsEmbedding f}
    -> merely {g : B -> A & IsEmbedding g} -> merely (A <~> B).
Proof.
  intros e e'. strip_truncations.
  destruct e as [f ef], e' as [g eg].
  apply tr. exact (schroeder_bernstein f g).
Qed.
