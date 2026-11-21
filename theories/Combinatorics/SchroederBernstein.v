(** The Cantor–Schröder–Bernstein theorem, in Escardó's form for types:
    under excluded middle, two types that embed into each other are
    equivalent. For [f : A → B] and [g : B → A], a point [a] of [A] is
    a perfect image of [g] relative to [f] when every [a₀] with
    [(g ∘ f)ⁿ a₀ = a] lies in the image of [g]; when [g] is an
    embedding this is a proposition. Given a decision for each point
    whether it is a perfect image, König's map sends a perfect image
    [a] to its preimage under [g] and any other [a] to [f a]. It is
    injective when [f] and [g] are, and when moreover the fibers of [f]
    are decidable it has a section: [b] goes to [g b] when [g b] is a
    perfect image, and otherwise to the point of the fiber of [f] over
    [b], which is there and is not a perfect image. An injective map
    with a section is an equivalence. Excluded middle decides the
    fibers of an embedding and the perfect images, which gives the
    theorem; between sets the injections are the embeddings, which
    gives the classical theorem. [Combinatorics/SchroederBernsteinWLPO]
    decides perfect images by WLPO instead.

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
    König (1906). Differences: the construction assumes the fibers of
    [f] decidable, where agda-unimath assumes double negation
    elimination on the fibers of [f] and [g] and double-negation-dense
    equality of [f]; decidable fibers then give the point of the fiber
    of [f] over [b] outside the perfect images directly, without
    double negation. agda-unimath decides perfect images under the weak
    limited principle of omniscience for decidable embeddings; here
    excluded middle decides them for all embeddings, and the refinement
    is [Combinatorics/SchroederBernsteinWLPO]. The Cantor–Schröder–Bernstein theorem is the 25th of
    Freek Wiedijk's list of 100 theorems, as agda-unimath records.

    Contents:
    1. Perfect images
    2. König's construction, from a decision on perfect images
    3. The theorem

    Layer: Combinatorics.

    Provenance: agda-unimath; module foundation.perfect-images,
    foundation.cantor-schroder-bernstein-decidable-embeddings,
    foundation.cantor-schroder-bernstein-escardo; commit
    75518656f287c203b41cb7f71df46e02b987a084; 520, 351, 110 upstream lines;
    adapted.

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

(** * 2. König's construction, from a decision on perfect images *)

Section Decided.

Context {A B : Type} (f : A -> B) (g : B -> A)
  `{IsInjective A B f} `{IsInjective B A g}
  (df : forall b, Decidable (hfiber f b))
  (D : forall a, Decidable (IsPerfectImage f g a)).

(** König's map, by the given decision: a perfect image goes to its
    preimage under [g], any other point [a] to [f a]. *)
Definition schroeder_bernstein_decided_map (a : A) : B
  := match D a with
     | inl r => perfect_image_inv f g r
     | inr _ => f a
     end.

Lemma isinj_schroeder_bernstein_decided_map
  : IsInjective schroeder_bernstein_decided_map.
Proof.
  intros x x'. unfold schroeder_bernstein_decided_map.
  destruct (D x) as [r|nr], (D x') as [r'|nr']; cbn; intro p.
  - exact ((perfect_image_inv_beta f g r)^ @ ap g p
             @ perfect_image_inv_beta f g r').
  - exact (Empty_rec (perfect_image_distinct f g x' x nr' r p^)).
  - exact (Empty_rec (perfect_image_distinct f g x x' nr r' p)).
  - exact (injective f _ _ p).
Qed.

(** If [g b] is not a perfect image, the fiber of [f] over [b] has a
    point, and it is not a perfect image: were the fiber empty, or its
    point a perfect image, [g b] would be one. *)
Definition hasnonperfectfiber_decided (b : B)
  (nr : ~ IsPerfectImage f g (g b))
  : HasNonPerfectFiber f g b.
Proof.
  destruct (df b) as [[a p]|np].
  - exists (a; p). intro r. apply nr. intros a0 n q. destruct n as [|n].
    + exact (b; q^).
    + apply (r a0 n). apply (injective f).
      exact (injective g _ _ q @ p^).
  - apply Empty_rec, nr. intros a0 n q. destruct n as [|n].
    + exact (b; q^).
    + exact (Empty_rec (np (nat_iter n (g o f) a0; injective g _ _ q))).
Defined. (* data: the point of the fiber, used by the section *)

(** The section of König's map. *)
Definition schroeder_bernstein_decided_section (b : B) : A
  := match D (g b) with
     | inl _ => g b
     | inr nr => (hasnonperfectfiber_decided b nr).1.1
     end.

Lemma schroeder_bernstein_decided_sect (b : B)
  : schroeder_bernstein_decided_map
      (schroeder_bernstein_decided_section b) = b.
Proof.
  unfold schroeder_bernstein_decided_section.
  destruct (D (g b)) as [r|nr].
  - unfold schroeder_bernstein_decided_map.
    destruct (D (g b)) as [r'|nr']; cbn.
    + exact (injective g _ _ (perfect_image_inv_beta f g r')).
    + exact (Empty_rec (nr' r)).
  - destruct (hasnonperfectfiber_decided b nr) as [[a p] na].
    cbn. unfold schroeder_bernstein_decided_map.
    destruct (D a) as [r'|nr']; cbn.
    + exact (Empty_rec (na r')).
    + exact p.
Qed.

(** An injective map with a section is an equivalence. *)
Definition isequiv_schroeder_bernstein_decided_map
  : IsEquiv schroeder_bernstein_decided_map.
Proof.
  snapply isequiv_adjointify.
  - exact schroeder_bernstein_decided_section.
  - exact schroeder_bernstein_decided_sect.
  - intro a. apply isinj_schroeder_bernstein_decided_map.
    apply schroeder_bernstein_decided_sect.
Defined. (* data: the inverse map *)

End Decided.

(** On the identity every point is a perfect image, and König's map is
    the identity. *)
Example schroeder_bernstein_decided_idmap {X : Type} (x : X)
  : schroeder_bernstein_decided_map idmap idmap
      (fun a => inl (perfect_image_idmap a)) x = x
  := idpath.

(** * 3. The theorem *)

(** Escardó's Cantor–Schröder–Bernstein theorem: types that embed into
    each other are equivalent. The fibers of [f] and the perfect images
    are propositions, so excluded middle decides them. *)
Theorem schroeder_bernstein `{ExcludedMiddle} `{Funext} {A B : Type}
  (f : A -> B) (g : B -> A) `{IsEmbedding f} `{IsEmbedding g}
  : A <~> B.
Proof.
  pose proof (isinj_embedding f _). pose proof (isinj_embedding g _).
  exact (Build_Equiv _ _ _
    (isequiv_schroeder_bernstein_decided_map f g
       (fun b => LEM (hfiber f b) _) (fun a => LEM (IsPerfectImage f g a) _))).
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
