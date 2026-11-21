(** The Cantor–Schröder–Bernstein theorem for decidable embeddings,
    under the weak limited principle of omniscience (WLPO): if
    [f : A → B] and [g : B → A] are embeddings whose fibers are
    decidable, then [A] and [B] are equivalent. No excluded middle is
    used: König's construction of [Combinatorics/SchroederBernstein]
    needs only a decision, for each point of [A], whether it is a
    perfect image of [g] relative to [f], and WLPO gives it. A point
    [a] is a perfect image when for every [n] every point of the fiber
    of [(g ∘ f)ⁿ] over [a] is in the image of [g]. For each [n] that is
    a decidable proposition, because the iterate is a decidable
    embedding; WLPO decides the statement for all [n].

    Adapted from agda-unimath (commit 75518656), modules
    foundation.cantor-schroder-bernstein-decidable-embeddings
    ([Cantor-Schröder-Bernstein-WLPO]; its construction,
    [map-construction-Cantor-Schröder-Bernstein] and the lemmas after
    it, is [Combinatorics/SchroederBernstein]'s section 2) and
    foundation.perfect-images
    ([is-decidable-prop-is-perfect-image-at'],
    [is-decidable-is-perfect-image-WLPO]); WLPO as in
    foundation.weak-limited-principle-of-omniscience ([level-WLPO]);
    Egbert Rijke, Fredrik Bakke, Elisabeth Stenholm and the
    agda-unimath contributors, after Martín Escardó's TypeTopology
    formalisation ([CantorSchroederBernstein.CSB-WLPO]) and König
    (1906). Differences: the construction assumes the fibers of [f]
    decidable, as [Combinatorics/SchroederBernstein] says. The
    decidability of a perfect image assumes [f] and [g] decidable
    embeddings, where agda-unimath needs of [f] only a decidable map
    with double-negation-dense equality. WLPO is
    stated for families of decidable propositions over [nat], as
    agda-unimath's [has-decidable-∀-Level].

    Contents:
    1. Decidable fibers of composites and iterates
    2. WLPO decides perfect images
    3. The theorem

    Layer: Combinatorics.

    Provenance: agda-unimath; module
    foundation.cantor-schroder-bernstein-decidable-embeddings,
    foundation.perfect-images (lines 432–515),
    foundation.weak-limited-principle-of-omniscience; commit
    75518656f287c203b41cb7f71df46e02b987a084; 351, 520, 175 upstream lines;
    adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types HFiber Truncations.Core
  Modalities.Modality Universes.HSet ExcludedMiddle Spaces.Nat.Core.
From Quince.Combinatorics Require Import SchroederBernstein.

(** * 1. Decidable fibers of composites and iterates *)

(** The iterates of an embedding are embeddings. *)
Lemma isembedding_nat_iter {A : Type} (h : A -> A) `{IsEmbedding h}
  (n : nat)
  : IsEmbedding (fun x => nat_iter n h x).
Proof.
  induction n as [|n IH].
  - intro y; exact _.
  - exact (mapinO_compose (O:=Tr (-1)) (fun x => nat_iter n h x) h).
Qed.

(** When [h] is an embedding with decidable fibers and [k] has
    decidable fibers, so does [h ∘ k]. *)
Definition decidable_hfiber_compose {X Y Z : Type} (k : X -> Y)
  (h : Y -> Z) `{IsEmbedding h}
  (dh : forall z, Decidable (hfiber h z))
  (dk : forall y, Decidable (hfiber k y)) (z : Z)
  : Decidable (hfiber (h o k) z).
Proof.
  apply (decidable_equiv' _ (hfiber_compose k h z)^-1).
  destruct (dh z) as [w|nw].
  - destruct (dk w.1) as [v|nv].
    + exact (inl (w; v)).
    + right. intros [w' v']. apply nv.
      exact (transport (fun w0 : hfiber h z => hfiber k w0.1)
               (path_ishprop w' w) v').
  - right. intros [w' _]. exact (nw w').
Defined. (* data: the decision *)

Definition decidable_hfiber_nat_iter {X : Type} (h : X -> X)
  {eh : IsEmbedding h} (dh : forall x, Decidable (hfiber h x)) (n : nat)
  (x : X)
  : Decidable (hfiber (fun x => nat_iter n h x) x).
Proof.
  revert x; induction n as [|n IH]; intro x.
  - exact (inl (x; idpath)).
  - exact (decidable_hfiber_compose (fun x => nat_iter n h x) h dh IH x).
Defined. (* data: the decision *)

(** A family of decidable types over a decidable proposition has a
    decidable product. *)
Definition decidable_forall_hprop_dom {P : Type} {Q : P -> Type}
  {hP : IsHProp P} (dP : Decidable P) (dQ : forall p, Decidable (Q p))
  : Decidable (forall p, Q p).
Proof.
  destruct dP as [p|np].
  - destruct (dQ p) as [q|nq].
    + left. intro p'. exact (transport Q (path_ishprop p p') q).
    + right. intro s. exact (nq (s p)).
  - left. intro p. exact (Empty_rec (np p)).
Defined. (* data: the decision *)

(** The successor is an embedding of [nat] with decidable fibers; the
    fiber of [S ∘ S] over [3] is decided by the point [1]. *)
Example decidable_hfiber_nat_iter_succ
  : match decidable_hfiber_nat_iter S
            (eh := isembedding_isinj_hset S path_nat_succ)
            (fun x => match x with
                      | O => inr (fun s => neq_nat_zero_succ s.1 s.2^)
                      | S m => inl (m; idpath)
                      end) 2 3%nat
    with
    | inl s => s.1
    | inr _ => O
    end = 1%nat
  := idpath.

(** * 2. WLPO decides perfect images *)

(** The weak limited principle of omniscience: whether a family of
    decidable propositions over [nat] holds everywhere is decidable. *)
Definition WLPO : Type
  := forall P : nat -> Type, (forall n, IsHProp (P n))
       -> (forall n, Decidable (P n)) -> Decidable (forall n, P n).

(** Excluded middle gives WLPO. *)
Definition wlpo_excludedmiddle `{Funext} `{ExcludedMiddle} : WLPO
  := fun P _ _ => LEM (forall n, P n) _.

Definition decidable_perfect_image_wlpo `{Funext} (w : WLPO)
  {A B : Type} (f : A -> B) (g : B -> A)
  `{IsEmbedding f} `{IsEmbedding g}
  (df : forall b, Decidable (hfiber f b))
  (dg : forall a, Decidable (hfiber g a)) (a : A)
  : Decidable (IsPerfectImage f g a).
Proof.
  pose (h := g o f).
  assert (eh : IsEmbedding h)
    by exact (mapinO_compose (O:=Tr (-1)) f g).
  assert (dh : forall x, Decidable (hfiber h x))
    by exact (decidable_hfiber_compose f g dg df).
  apply (decidable_iff
           (A:=forall n (q : hfiber (fun x => nat_iter n h x) a),
                 hfiber g q.1)).
  - split.
    + intros s a0 n p. exact (s n (a0; p)).
    + intros r n [a0 p]. exact (r a0 n p).
  - apply w.
    + intro n. exact _.
    + intro n.
      exact (decidable_forall_hprop_dom (hP:=isembedding_nat_iter h n a)
               (decidable_hfiber_nat_iter h dh n a) (fun q => dg q.1)).
Defined. (* data: the decision *)

(** * 3. The theorem *)

(** The Cantor–Schröder–Bernstein theorem for decidable embeddings
    under WLPO. *)
Theorem schroeder_bernstein_wlpo `{Funext} (w : WLPO) {A B : Type}
  (f : A -> B) (g : B -> A) `{IsEmbedding f} `{IsEmbedding g}
  (df : forall b, Decidable (hfiber f b))
  (dg : forall a, Decidable (hfiber g a))
  : A <~> B.
Proof.
  pose proof (isinj_embedding f _). pose proof (isinj_embedding g _).
  exact (Build_Equiv _ _ _
    (isequiv_schroeder_bernstein_decided_map f g df
       (decidable_perfect_image_wlpo w f g df dg))).
Defined. (* data: the equivalence *)
