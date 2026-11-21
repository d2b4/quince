(** Cantor's theorem and Lawvere's fixed point theorem. If [f : A → (A →
    B)] is onto, or only double-negation dense (every [g] not not in its
    image), then every endomap of [B] has, not not, a fixed point; on a
    surjection the fixed point exists merely. An endomap without fixed
    points therefore rules out every such [f]: negation of [Bool] gives
    Cantor's theorem for [A → Bool], negation of propositions gives it
    for the power type [A → HProp], and on a type [X] with two distinct
    points [m] and [w], where each [m = x] is merely inhabited or empty,
    the endomap sending [m] to [w] and the rest to [m] gives Cantor's
    diagonal argument: no [N → (N → X)] is onto. A type with decidable
    paths, such as [nat], is such an [X], so the sequences [nat → nat]
    are not the image of [nat].

    Adapted from agda-unimath (commit 75518656), modules
    foundation.lawveres-fixed-point-theorem
    ([fixed-point-theorem-Lawvere]), foundation.cantors-theorem
    ([subtype-theorem-Cantor], [not-in-image-subtype-theorem-Cantor],
    [theorem-double-negation-dense-Cantor], [theorem-Cantor],
    [theorem-decidable-Cantor]) and set-theory.cantors-diagonal-argument
    ([endomap-diagonal-argument-Cantor],
    [has-no-fixed-points-endomap-diagonal-argument-Cantor],
    [map-diagonal-argument-Cantor], [diagonal-argument-Cantor]); Egbert
    Rijke, Fredrik Bakke and the agda-unimath contributors. Cantor's
    theorem is the 63rd of Freek Wiedijk's list of 100 theorems, as
    agda-unimath records. The decidable subtypes of agda-unimath are
    here the maps to [Bool]; its variants for double-negation-stable and
    De Morgan subtypes ([theorem-double-negation-stable-Cantor],
    [theorem-de-morgan-Cantor]) are ported in
    [Combinatorics/CantorStable], and Lawvere's theorem for
    double-negation dense maps is added here, upstream stating it
    for surjections only. [OrderTheory/CantorVariants] states the
    diagonal's escape from the image for [OrderTheory/], which may not
    import this layer; this file states surjectivity and density.

    Contents:
    1. Lawvere's fixed point theorem
    2. Cantor's theorem for [A → Bool]
    3. Cantor's theorem for the power type
    4. Cantor's diagonal argument

    Layer: Combinatorics.

    Provenance: agda-unimath; module foundation.lawveres-fixed-point-theorem,
    foundation.cantors-theorem, set-theory.cantors-diagonal-argument; commit
    75518656f287c203b41cb7f71df46e02b987a084; 65, 223, 195 upstream lines;
    adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness
  Universes.HProp Spaces.Nat.Core.

(** * 1. Lawvere's fixed point theorem *)

(** A map is double-negation dense when no element of the codomain is
    provably outside its image. *)
Definition IsNotNotDense {A B : Type} (f : A -> B) : Type
  := forall b : B, ~ ~ hfiber f b.

Lemma notnot_dense_surjection {A B : Type} (f : A -> B) `{IsSurjection f}
  : IsNotNotDense f.
Proof.
  intros b nb. pose proof (@center (merely (hfiber f b)) _) as h.
  strip_truncations. exact (nb h).
Qed.

(** The diagonal [x ↦ h (f x x)], hit at [x], gives the fixed point
    [f x x]. *)
Lemma lawvere_fixed_point_hfiber {A B : Type} (f : A -> A -> B) (h : B -> B)
  (x : hfiber f (fun a => h (f a a)))
  : {b : B & h b = b}.
Proof.
  exists (f x.1 x.1). exact (ap10 x.2 x.1)^.
Defined. (* data: the fixed point [f x x] *)

Theorem lawvere_fixed_point {A B : Type} (f : A -> A -> B) `{IsSurjection f}
  (h : B -> B)
  : merely {b : B & h b = b}.
Proof.
  pose proof (@center (merely (hfiber f (fun a => h (f a a)))) _) as x.
  strip_truncations. exact (tr (lawvere_fixed_point_hfiber f h x)).
Qed.

Theorem lawvere_fixed_point_dense {A B : Type} (f : A -> A -> B)
  (d : IsNotNotDense f) (h : B -> B)
  : ~ ~ {b : B & h b = b}.
Proof.
  intro n. exact (d _ (fun x => n (lawvere_fixed_point_hfiber f h x))).
Qed.

(** An endomap without fixed points rules out every dense [f]. *)
Corollary not_dense_fixed_point_free {A B : Type} (h : B -> B)
  (nh : forall b, h b <> b) (f : A -> A -> B)
  : ~ IsNotNotDense f.
Proof.
  intro d. exact (lawvere_fixed_point_dense f d h (fun bp => nh bp.1 bp.2)).
Qed.

Corollary not_surjection_fixed_point_free {A B : Type} (h : B -> B)
  (nh : forall b, h b <> b) (f : A -> A -> B)
  : ~ IsSurjection f.
Proof.
  intro s. exact (not_dense_fixed_point_free h nh f (notnot_dense_surjection f)).
Qed.

(** * 2. Cantor's theorem for [A → Bool] *)

Lemma negb_no_fixed_point (b : Bool) : negb b <> b.
Proof.
  destruct b; [exact false_ne_true | exact true_ne_false].
Qed.

(** The map to [Bool] that disagrees with [f x] at [x]. *)
Definition cantor_diagonal_bool {A : Type} (f : A -> A -> Bool) : A -> Bool
  := fun x => negb (f x x).

Example cantor_diagonal_bool_example
  : cantor_diagonal_bool (fun m n : nat => match n with O => true | _ => false end) O
    = false
  := idpath.

Lemma cantor_diagonal_bool_not_in_image {A : Type} (f : A -> A -> Bool) (x : A)
  : f x <> cantor_diagonal_bool f.
Proof.
  intro e. exact (negb_no_fixed_point (f x x) (ap10 e x)^).
Qed.

Theorem cantor_bool_not_dense {A : Type} (f : A -> A -> Bool)
  : ~ IsNotNotDense f.
Proof.
  exact (not_dense_fixed_point_free negb negb_no_fixed_point f).
Qed.

Theorem cantor_bool {A : Type} (f : A -> A -> Bool) : ~ IsSurjection f.
Proof.
  exact (not_surjection_fixed_point_free negb negb_no_fixed_point f).
Qed.

(** * 3. Cantor's theorem for the power type *)

Section PowerType.
  Context `{Funext}.

  (** Negation of propositions; it has no fixed point. *)
  Definition hprop_not (P : HProp) : HProp := Build_HProp (~ P).

  Example hprop_not_example : (hprop_not (Build_HProp Unit) : Type) = ~ Unit
    := idpath.

  Lemma hprop_not_no_fixed_point (P : HProp) : hprop_not P <> P.
  Proof.
    intro e.
    assert (hp : ~ P <-> P)
      by exact (transport (fun Q : HProp => ~ P <-> Q) e (idmap, idmap)).
    pose (np := fun p : P => snd hp p p). exact (np (fst hp np)).
  Qed.

  (** The subset [{x | x ∉ f x}]. *)
  Definition cantor_diagonal {A : Type} (f : A -> A -> HProp) : A -> HProp
    := fun x => hprop_not (f x x).

  Example cantor_diagonal_example
    : (cantor_diagonal (fun _ _ : nat => Build_HProp Unit) O : Type) = ~ Unit
    := idpath.

  Lemma cantor_diagonal_not_in_image {A : Type} (f : A -> A -> HProp) (x : A)
    : f x <> cantor_diagonal f.
  Proof.
    intro e. exact (hprop_not_no_fixed_point (f x x) (ap10 e x)^).
  Qed.

  Theorem cantor_power_not_dense {A : Type} (f : A -> A -> HProp)
    : ~ IsNotNotDense f.
  Proof.
    exact (not_dense_fixed_point_free hprop_not hprop_not_no_fixed_point f).
  Qed.

  Theorem cantor_power {A : Type} (f : A -> A -> HProp) : ~ IsSurjection f.
  Proof.
    exact (not_surjection_fixed_point_free hprop_not hprop_not_no_fixed_point f).
  Qed.
End PowerType.

(** * 4. Cantor's diagonal argument *)

Section Diagonal.
  Context {X : Type} {m w : X} (H : forall x : X, merely (m = x) + ~ (m = x))
    (d : m <> w).

  (** [m] goes to [w], everything apart from [m] to [m]. *)
  Definition diagonal_endomap (x : X) : X
    := match H x with inl _ => w | inr _ => m end.

  Lemma diagonal_endomap_no_fixed_point (x : X) : diagonal_endomap x <> x.
  Proof.
    unfold diagonal_endomap. destruct (H x) as [q | nq]; intro e.
    - strip_truncations. exact (d (q @ e^)).
    - exact (nq e).
  Qed.

  Theorem cantor_diagonal_argument {N : Type} (E : N -> N -> X)
    : ~ IsSurjection E.
  Proof.
    exact (not_surjection_fixed_point_free _ diagonal_endomap_no_fixed_point E).
  Qed.

  Theorem cantor_diagonal_argument_dense {N : Type} (E : N -> N -> X)
    : ~ IsNotNotDense E.
  Proof.
    exact (not_dense_fixed_point_free _ diagonal_endomap_no_fixed_point E).
  Qed.
End Diagonal.

(** On a type with decidable paths every [m = x] is decided. *)
Definition decide_merely_paths {X : Type} `{DecidablePaths X} (m x : X)
  : merely (m = x) + ~ (m = x)
  := match dec_paths m x with inl p => inl (tr p) | inr np => inr np end.

Example diagonal_endomap_bool
  : (diagonal_endomap (m := true) (w := false) (decide_merely_paths true) true,
     diagonal_endomap (m := true) (w := false) (decide_merely_paths true) false)
    = (false, true)
  := idpath.

Corollary cantor_diagonal_decidable {X N : Type} `{DecidablePaths X} (m w : X)
  (d : m <> w) (E : N -> N -> X)
  : ~ IsSurjection E.
Proof.
  exact (cantor_diagonal_argument (decide_merely_paths m) d E).
Qed.

(** The sequences of natural numbers are not the image of [nat]. *)
Corollary nat_sequences_not_surjection (E : nat -> nat -> nat) : ~ IsSurjection E.
Proof.
  exact (cantor_diagonal_decidable 0%nat 1%nat (fun e => neq_nat_zero_succ 0%nat e) E).
Qed.
