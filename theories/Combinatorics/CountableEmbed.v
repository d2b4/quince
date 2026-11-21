(** Countable types as decidable subprojections of [nat], and the
    embedding of a countable type with decidable paths into [nat]. A
    decidable subprojection of [nat] onto [X] is a decidable family of
    propositions [P] on [nat] with a surjection from [{n : nat & P n}]
    onto [X] ([IsSubprojection]); [X] is countable, in Countable.v's
    sense of a surjection [nat -> maybe X], exactly when it merely is one
    ([countable_iff_subprojection]). A countable type with decidable
    paths merely embeds into [nat] ([countable_embeds_nat]): each point
    goes to the least index at which an enumeration hits it.

    Adapted from agda-unimath (commit 75518656), module
    set-theory.countable-sets: [is-countable'] (the second definition),
    [is-countable'-is-countable], [is-countable-is-countable'] and
    [exists-emb-ℕ-countable-discrete-Set]; Egbert Rijke, Fredrik Bakke
    and the agda-unimath contributors. Upstream states them for sets;
    here [X] is any type, and the embedding's [X] has decidable paths,
    so it is a set. The family [P] lives in [HProp] with its
    decidability beside it, for upstream's [decidable-subtype].

    Contents:
    1. Decidable subprojections of [nat]
    2. Countable types are subprojections
    3. Subprojections are countable
    4. The embedding into [nat]

    Layer: Combinatorics.

    Provenance: agda-unimath; module set-theory.countable-sets (lines 97–120,
    185–303, 523–599); commit 75518656f287c203b41cb7f71df46e02b987a084; 609
    upstream lines; adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Universes.HSet Truncations.Core
  Truncations.Connectedness Spaces.Nat.Core.
From Quince.Combinatorics Require Import Maybe Countable BoundedSearch.
Local Open Scope nat_scope.

(** * 1. Decidable subprojections of [nat] *)

(** A decidable family of propositions on [nat] and a surjection from
    the numbers it holds at onto [X]. *)
Definition Subprojection (X : Type) : Type
  := {P : nat -> HProp & ((forall n, Decidable (P n))
       * {f : {n : nat & P n} -> X & IsSurjection f})%type}.

Definition IsSubprojection (X : Type) : Type := merely (Subprojection X).

(** The value of an element of [maybe X] other than [nothing]. *)
Definition maybe_value {X : Type} (z : maybe X) : ~ (z = nothing) -> X
  := match z with
     | inl x => fun _ => x
     | inr t => fun np => Empty_rec (np (ap inr (path_unit t tt)))
     end.

Example maybe_value_example : maybe_value (just 3) (fun p => inl_ne_inr _ _ p) = 3
  := idpath.

Lemma maybe_value_just {X : Type} (z : maybe X) (np : ~ (z = nothing)) (x : X)
  (q : z = just x)
  : maybe_value z np = x.
Proof. destruct q^. reflexivity. Qed.

Global Instance decidable_not_nothing {X : Type} (z : maybe X)
  : Decidable (~ (z = nothing)).
Proof.
  destruct z as [x | []].
  - left. exact (inl_ne_inr _ _).
  - right. intro np. exact (np idpath).
Defined. (* computes: enum_subprojection_example *)

(** * 2. Countable types are subprojections *)

Section ToSubprojection.

  Context `{Funext} {X : Type} (f : nat -> maybe X) `{IsSurjection f}.

  (** The numbers at which [f] is not [nothing], and [f]'s values there. *)
  Definition enum_support (n : nat) : HProp
    := Build_HProp (~ (f n = nothing)).

  Definition enum_values (m : {n : nat & enum_support n}) : X
    := maybe_value (f m.1) m.2.

  Lemma issurj_enum_values : IsSurjection enum_values.
  Proof.
    apply BuildIsSurjection. intro x.
    refine (Trunc_functor (-1) _ (center (merely (hfiber f (just x))))).
    intros [n p].
    assert (np : ~ (f n = nothing)).
    { intro q. exact (inl_ne_inr _ _ (p^ @ q)). }
    exact ((n; np); maybe_value_just (f n) np x p).
  Qed.

  Definition enum_subprojection : Subprojection X
    := (enum_support; (fun n => decidable_not_nothing (f n),
                       (enum_values; issurj_enum_values))).

End ToSubprojection.

Example enum_values_example `{Funext}
  : enum_values (maybe_shift idmap) (2; fun p => inl_ne_inr _ _ p) = 1
  := idpath.

(** [maybe_shift idmap] is onto, by a transparent witness, so that the
    examples below compute. *)
Definition issurj_shift_nat : IsSurjection (maybe_shift (idmap : nat -> nat))
  := BuildIsSurjection _
       (fun z => match z with inl n => tr (S n; idpath) | inr tt => tr (O; idpath) end).
Local Existing Instance issurj_shift_nat.

(** The support of [maybe_shift idmap] decides [0] out and [2] in. *)
Example enum_subprojection_example `{Funext}
  : (let d := fst (enum_subprojection (maybe_shift (idmap : nat -> nat))).2 in
     (match d 0 with inl _ => true | inr _ => false end,
      match d 2 with inl _ => true | inr _ => false end))
    = (false, true)
  := idpath.

Theorem subprojection_countable `{Funext} {X : Type}
  : IsCountable X -> IsSubprojection X.
Proof.
  intro c. strip_truncations. destruct c as [f s].
  exact (tr (enum_subprojection f)).
Qed.

(** * 3. Subprojections are countable *)

Section FromSubprojection.

  Context {X : Type} (P : nat -> HProp) `{forall n, Decidable (P n)}
    (f : {n : nat & P n} -> X).

  (** [0] goes to [nothing] and [n + 1] to [f n] where [P n] holds. *)
  Definition subprojection_enum (n : nat) : maybe X
    := match n with
       | O => nothing
       | S n => match dec (P n) with inl p => just (f (n; p)) | inr _ => nothing end
       end.

  Lemma issurj_subprojection_enum `{IsSurjection f}
    : IsSurjection subprojection_enum.
  Proof.
    apply BuildIsSurjection. intros [x | []].
    - refine (Trunc_functor (-1) _ (center (merely (hfiber f x)))).
      intros [[n p] q]. exists (S n). simpl.
      destruct (dec (P n)) as [p' | np].
      + exact (ap just (ap f (path_sigma_hprop (n; p') (n; p) idpath) @ q)).
      + exact (Empty_rec (np p)).
    - exact (tr (O; idpath)).
  Qed.

End FromSubprojection.

Example subprojection_enum_example
  : subprojection_enum (fun n => Build_HProp (n = 1)) (fun m => S m.1) 2 = just 2
  := idpath.

Theorem countable_subprojection {X : Type} : IsSubprojection X -> IsCountable X.
Proof.
  intro c. strip_truncations. destruct c as [P [d [f s]]].
  exact (tr (subprojection_enum P f; issurj_subprojection_enum P f)).
Qed.

Theorem countable_iff_subprojection `{Funext} {X : Type}
  : IsCountable X <-> IsSubprojection X.
Proof. exact (subprojection_countable, countable_subprojection). Qed.

(** * 4. The embedding into [nat] *)

Section Embedding.

  Context {X : Type} `{DecidablePaths X} (f : nat -> maybe X) `{IsSurjection f}.

  (** The kernel's [decidablepaths_sum] is stated at [Type0]. *)
  Local Instance decidablepaths_maybe : DecidablePaths (maybe X).
  Proof.
    intros [x | []] [y | []].
    - destruct (dec_paths x y) as [p | np].
      + left. exact (ap just p).
      + right. intro q. exact (np (just_injective q)).
    - right. exact (inl_ne_inr _ _).
    - right. exact (inr_ne_inl _ _).
    - left. reflexivity.
  Defined. (* computes: least_index_example *)

  (** The least index at which [f] hits [x]. *)
  Definition least_index (x : X) : {n : nat & f n = just x}
    := minimal_n (fun n => f n = just x) (fun n => _) (center (merely (hfiber f (just x)))).

  Lemma least_index_inj : IsInjective (fun x => (least_index x).1).
  Proof.
    intros x y p.
    apply just_injective.
    exact ((least_index x).2^ @ ap f p @ (least_index y).2).
  Qed.

  Definition least_index_embedding : IsEmbedding (fun x => (least_index x).1)
    := isembedding_isinj_hset _ least_index_inj.

End Embedding.

(** [maybe_shift idmap] first hits [3] at [4]. *)
Example least_index_example : (least_index (maybe_shift idmap) 3).1 = 4
  := idpath.

Theorem countable_embeds_nat {X : Type} `{DecidablePaths X}
  : IsCountable X -> merely {g : X -> nat & IsEmbedding g}.
Proof.
  intro c. strip_truncations. destruct c as [f s].
  exact (tr (_; least_index_embedding f)).
Qed.
