(** Injections between sets, stated directly, without truncating to
    cardinals: [Injection X Y] is an injective map with its proof of
    injectivity, [InjectsInto] its mere existence, and a set is
    [infinite] when [nat] injects into it. Both relations are
    reflexive and transitive. OrderTheory/Cardinal has the cardinals,
    where the order "merely injects into" is stated on [Card].

    Re-proved from Coq-HoTT (commit fd312335), module Spaces.Card, its
    sections "Cardinality comparisons" and "Infinity"; the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md). Differences: [InjectsInto_trans]
    strips the truncations and uses [Injection_trans], where upstream
    destructs them with Classes' [merely_destruct]. The other proofs
    are upstream's.

    Contents:
    1. Injections
    2. Infinite sets
    3. Examples

    Layer: OrderTheory.

    Provenance: Coq-HoTT; module HoTT.Spaces.Card (lines 148–194: Injection to
    infinite); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 35 upstream
    lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.

(** * 1. Injections *)

Definition Injection X Y :=
  { f : X -> Y | IsInjective f }.

Instance Injection_refl : Reflexive Injection.
Proof.
  intros X. exists (fun x => x). intros x x'. exact idmap.
Qed.

Lemma Injection_trans X Y Z
  : Injection X Y -> Injection Y Z -> Injection X Z.
Proof.
  intros [f Hf] [g Hg]. exists (fun x => g (f x)).
  intros x x' H. by apply Hf, Hg.
Qed.

Definition InjectsInto X Y :=
  merely (Injection X Y).

Instance InjectsInto_refl : Reflexive InjectsInto.
Proof.
  intros X. apply tr. reflexivity.
Qed.

Lemma InjectsInto_trans X Y Z
  : InjectsInto X Y -> InjectsInto Y Z -> InjectsInto X Z.
Proof.
  intros H1 H2.
  strip_truncations.
  exact (tr (Injection_trans X Y Z H1 H2)).
Qed.

(** * 2. Infinite sets *)

(** A set is infinite when [nat] injects into it. *)
Definition infinite X :=
  Injection nat X.

(** * 3. Examples *)

Example infinite_nat_example : infinite nat.
Proof. exists idmap. exact (fun _ _ => idmap). Qed.

Example injectsinto_bool_example : InjectsInto Bool Bool.
Proof. exact (InjectsInto_refl Bool). Qed.
