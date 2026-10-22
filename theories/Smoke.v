(** Smoke test: verify Coq-HoTT is installed and usable.

    Layer: none; the build's smoke test, at the root of theories/.
    Dependencies: HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.

Definition hello : Type := Unit.

Lemma unit_is_contr : Contr Unit.
Proof. exact contr_unit. Qed.

(** Verify path algebra works. *)
Lemma concat_paths {A : Type} {x y z : A} (p : x = y) (q : y = z) : x = z.
Proof. exact (p @ q). Qed.

(** Verify hSet reasoning works. *)
Lemma nat_is_hset : IsHSet nat.
Proof. exact _. Qed.
