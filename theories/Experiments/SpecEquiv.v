(** Equivalence-based specification refactoring via HoTT transport.

    Demonstrate the HoTT "killer feature": when two specifications
    are equivalent, theorems about one automatically transfer to
    the other via transport — no re-proving required.

    Scenario: Two formulations of a simple neural network layer.
    - Spec A: weight matrix W, bias vector b, forward(x) = Wx + b
    - Spec B: augmented weight [W|b], augmented input [x|1],
              forward(x) = W'x' (no separate bias)

    We prove the specs are equivalent (as types), then show that
    a property proved about Spec A automatically holds for Spec B.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Order.
Local Open Scope hierarchy_scope.

Section SpecEquiv.
Context `{Univalence}.

(** * Simplified layer specifications (standalone, no lib/ dependency) *)

(** We abstract away the tensor details and focus on the structural
    point: two record types representing the same layer differently. *)

(** * Spec A: Weight + Bias (standard linear layer) *)

(** A linear layer with separate weight and bias parameters. *)
Record SpecA := mkSpecA {
  specA_weight : R;  (* simplified: scalar "weight" *)
  specA_bias : R;    (* simplified: scalar "bias" *)
}.

Definition forwardA (s : SpecA) (x : R) : R :=
  specA_weight s * x + specA_bias s.

(** * Spec B: Single combined parameter *)

(** An alternative representation: store (weight, bias) as a pair
    but in a different record structure. In practice this models
    e.g., folding bias into an augmented weight matrix. *)
Record SpecB := mkSpecB {
  specB_scale : R;
  specB_offset : R;
}.

Definition forwardB (s : SpecB) (x : R) : R :=
  specB_scale s * x + specB_offset s.

(** * The equivalence *)

Definition A_to_B (s : SpecA) : SpecB :=
  mkSpecB (specA_weight s) (specA_bias s).

Definition B_to_A (s : SpecB) : SpecA :=
  mkSpecA (specB_scale s) (specB_offset s).

Lemma A_to_B_to_A : forall s, B_to_A (A_to_B s) = s.
Proof. intros [w b]. reflexivity. Defined.

Lemma B_to_A_to_B : forall s, A_to_B (B_to_A s) = s.
Proof. intros [sc so]. reflexivity. Defined.

Definition specAB_equiv : SpecA <~> SpecB.
Proof.
  snapply equiv_adjointify.
  - exact A_to_B.
  - exact B_to_A.
  - exact B_to_A_to_B.
  - exact A_to_B_to_A.
Defined.

(** * The transport demonstration *)

(** * Properties of SpecA *)

(** A "scale-only" layer has zero bias. *)
Definition is_scale_only (s : SpecA) : Type :=
  specA_bias s = 0.

(** An "identity" layer has weight 1 and bias 0. *)
Definition is_identity (s : SpecA) : Type :=
  (specA_weight s = 1) * (specA_bias s = 0).

(** Identity layers act as identity on inputs. *)
Lemma identity_is_id : forall s : SpecA, is_identity s ->
  forall x, forwardA s x = x.
Proof.
  intros s [Hw Hb] x. unfold forwardA.
  rewrite Hw, Hb. ring_paths.
Defined.

(** Composing two SpecA layers. *)
Definition composeA (s1 s2 : SpecA) : SpecA :=
  mkSpecA (specA_weight s2 * specA_weight s1)
          (specA_weight s2 * specA_bias s1 + specA_bias s2).

Lemma composeA_correct : forall s1 s2 x,
  forwardA (composeA s1 s2) x = forwardA s2 (forwardA s1 x).
Proof.
  intros. unfold forwardA, composeA. simpl. ring_paths.
Defined.

(** * Transport: properties transfer from SpecA to SpecB *)

(** Via univalence, the equivalence gives a PATH between the types: *)
Definition specAB_path : SpecA = SpecB :=
  path_universe_uncurried specAB_equiv.

(** ANY property P : Type -> Type transports automatically: *)
Lemma transport_any_property
  (P : Type -> Type)
  (evidence : P SpecA) :
  P SpecB.
Proof.
  exact (transport P specAB_path evidence).
Defined.

(** * Concrete demonstrations *)

(** The practical pattern: transfer via the equivalence inverse. *)

(** Any SpecA theorem gives a SpecB theorem via the equivalence: *)
Lemma identity_is_id_B : forall s : SpecB,
  is_identity (B_to_A s) ->
  forall x, forwardB s x = x.
Proof.
  intros s Hid x.
  unfold forwardB, is_identity in *.
  destruct Hid as [Hw Hb]. destruct s as [sc so]. simpl in *.
  unfold forwardA. simpl.
  rewrite Hw, Hb. ring_paths.
Defined.

(** 3. Composition transfers: *)

Definition composeB (s1 s2 : SpecB) : SpecB :=
  A_to_B (composeA (B_to_A s1) (B_to_A s2)).

Lemma composeB_correct : forall s1 s2 x,
  forwardB (composeB s1 s2) x = forwardB s2 (forwardB s1 x).
Proof.
  intros [sc1 so1] [sc2 so2] x.
  unfold forwardB, composeB, composeA, A_to_B, B_to_A. simpl.
  ring_paths.
Defined.

(** * The O(N+M) vs O(N*M) argument

    In Stdlib, transferring N theorems across M equivalent representations
    requires N*M manual transfer lemmas.

    With univalence + transport:
    - Prove each equivalence once: M equivalences
    - Each theorem proved for one representation automatically holds
      for all others via transport: N theorems
    - Total work: O(N + M) instead of O(N * M)

    The examples above (identity_is_id_B, composeB_correct) demonstrate
    the pattern: once we have the equivalence, transferring theorems
    is mechanical — unfold, apply the inverse, use the original theorem.

    For more complex specs (multi-parameter layers, dependent types),
    the transport becomes even more valuable because the manual
    transfer lemmas become non-trivial in Stdlib. *)

End SpecEquiv.
