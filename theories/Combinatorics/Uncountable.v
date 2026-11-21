(** Uncountable types. A type is uncountable when it is not countable
    in the sense of Countable.v. By Cantor's diagonal argument (Cantor.v)
    the sequences [nat → X] in a type with decidable paths and two
    distinct points are uncountable, so the Cantor space [nat → Bool]
    and the Baire space [nat → nat] are.

    Adapted from agda-unimath (commit 75518656), modules
    set-theory.uncountable-sets ([is-uncountable]),
    set-theory.cantor-space ([is-uncountable-cantor-space]) and
    set-theory.baire-space ([is-uncountable-baire-space']); Egbert Rijke,
    Fredrik Bakke and the agda-unimath contributors.

    Contents:
    1. Uncountable types
    2. Sequences

    Layer: Combinatorics.

    Provenance: agda-unimath; module set-theory.uncountable-sets,
    set-theory.cantor-space, set-theory.baire-space; commit
    75518656f287c203b41cb7f71df46e02b987a084; 45, 96, 125 upstream lines;
    adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Combinatorics Require Import Countable Cantor.
Local Open Scope nat_scope.

(** * 1. Uncountable types *)

Definition IsUncountable (X : Type) : Type := ~ IsCountable X.

(** * 2. Sequences *)

(** A countable type of sequences would be the image of [nat]. *)
Lemma uncountable_sequences {X : Type} `{DecidablePaths X} (m w : X) (d : m <> w)
  : IsUncountable (nat -> X).
Proof.
  intro c. pose proof (surjection_countable (fun _ => m) c) as h.
  strip_truncations. destruct h as [E s].
  exact (cantor_diagonal_decidable m w d E s).
Qed.

Theorem uncountable_cantor_space : IsUncountable (nat -> Bool).
Proof.
  exact (uncountable_sequences true false true_ne_false).
Qed.

Theorem uncountable_baire_space : IsUncountable (nat -> nat).
Proof.
  exact (uncountable_sequences 0 1 (fun e => neq_nat_zero_succ 0 e)).
Qed.
