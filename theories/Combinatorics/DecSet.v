(** Decidable sets: types with decidable equality, bundled as a
    record; they are sets by Hedberg's theorem.

    Translated from UniMath.Combinatorics.DecSet (Gianluca Amato,
    Marco Maggesi, Cosimo Perini Brogi) into the Coq-HoTT foundation,
    using Coq-HoTT's [DecidablePaths] class in place of [isdeceq].

    Contents:
    1. The record [DecSet]
    2. Every decidable set is a set
    3. Bool as a decidable set

    Layer: Combinatorics (self-contained).

    Provenance: UniMath; module UniMath.Combinatorics.DecSet; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 18 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.

(** * 1. The record *)

Record DecSet := {
  decset_carrier :> Type ;
  decset_decidable : DecidablePaths decset_carrier
}.

Existing Instance decset_decidable.

(** * 2. Every decidable set is a set *)

Global Instance ishset_decset (X : DecSet) : IsHSet X.
Proof.
  apply hset_decpaths. exact _.
Qed.

(** * 3. Bool as a decidable set *)

Definition bool_decset : DecSet := Build_DecSet Bool _.

Example bool_decset_ishset : IsHSet bool_decset := _.
