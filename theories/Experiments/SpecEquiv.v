(** Theorem transport between equivalent specifications.

    Two records specify the same affine layer x ↦ w x + b: [SpecA]
    stores a weight and a bias, [SpecB] a scale and an offset, and each
    has its forward map. The records are equivalent, and the
    equivalence carries [forwardA] to [forwardB]. Univalence turns that
    into a path between the layer structures
    [(SpecA; forwardA) = (SpecB; forwardB)] in [Layer], the type of
    carriers with a forward map, so any property of a layer proved for
    A holds for B by transport, with no second proof:
    [fixes_zero_one_B] is [fixes_zero_one_A] moved along the path.
    Without univalence the equivalence still moves single theorems, as
    [identity_is_id_B] and [composeB_correct] show, each derived from
    its A counterpart through the commuting triangle; transport is what
    makes the move uniform in the property.

    The reals here are the Dedekind cuts of Reals/Dedekind, the first
    file moved onto them (2026-11-18): the ring identities take
    excluded middle and univalence as section hypotheses, and the
    definitions and the path of layers take none and univalence alone.

    Layer: Experiments.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Dedekind.
Local Open Scope hierarchy_scope.

(** * The two specifications *)

(** A layer with a weight and a bias. *)
Record SpecA := mkSpecA {
  specA_weight : R;
  specA_bias : R;
}.

Definition forwardA (s : SpecA) (x : R) : R :=
  specA_weight s * x + specA_bias s.

Example forwardA_example : forwardA (mkSpecA 1 0) 0 = 1 * 0 + 0.
Proof. reflexivity. Qed.

(** The same layer stored as a scale and an offset. *)
Record SpecB := mkSpecB {
  specB_scale : R;
  specB_offset : R;
}.

Definition forwardB (s : SpecB) (x : R) : R :=
  specB_scale s * x + specB_offset s.

Example forwardB_example : forwardB (mkSpecB 1 0) 0 = 1 * 0 + 0.
Proof. reflexivity. Qed.

(** * The equivalence, and the forward maps along it *)

Definition A_to_B (s : SpecA) : SpecB :=
  mkSpecB (specA_weight s) (specA_bias s).

Definition B_to_A (s : SpecB) : SpecA :=
  mkSpecA (specB_scale s) (specB_offset s).

Example A_to_B_example : A_to_B (mkSpecA 1 0) = mkSpecB 1 0.
Proof. reflexivity. Qed.

Example B_to_A_example : B_to_A (mkSpecB 1 0) = mkSpecA 1 0.
Proof. reflexivity. Qed.

Lemma A_to_B_to_A : forall s, B_to_A (A_to_B s) = s.
Proof. intros [w b]. reflexivity. Qed.

Lemma B_to_A_to_B : forall s, A_to_B (B_to_A s) = s.
Proof. intros [sc so]. reflexivity. Qed.

Definition specAB_equiv : SpecA <~> SpecB.
Proof.
  snapply equiv_adjointify.
  - exact A_to_B.
  - exact B_to_A.
  - exact B_to_A_to_B.
  - exact A_to_B_to_A.
Defined. (* data: its value is computed with *)

(** The commuting triangles: the equivalence carries one forward map
    to the other. *)
Lemma forwardB_A_to_B (s : SpecA) (x : R) :
  forwardB (A_to_B s) x = forwardA s x.
Proof. reflexivity. Qed.

Lemma forwardA_B_to_A (s : SpecB) (x : R) :
  forwardA (B_to_A s) x = forwardB s x.
Proof. destruct s. reflexivity. Qed.

(** * Theorems about A *)

(** The ring laws of [R] take excluded middle and univalence
    (Reals/Dedekind); a statement that uses them takes both. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** An identity layer has weight 1 and bias 0. *)
Definition is_identity (s : SpecA) : Type :=
  (specA_weight s = 1) * (specA_bias s = 0).

Lemma identity_is_id : forall s : SpecA, is_identity s ->
  forall x, forwardA s x = x.
Proof.
  intros s [Hw Hb] x. unfold forwardA.
  rewrite Hw, Hb. cring_paths.
Qed.

(** Composing two layers, the first applied first. *)
Definition composeA (s1 s2 : SpecA) : SpecA :=
  mkSpecA (specA_weight s2 * specA_weight s1)
          (specA_weight s2 * specA_bias s1 + specA_bias s2).

Example composeA_example :
  composeA (mkSpecA 1 0) (mkSpecA 1 0) = mkSpecA (1 * 1) (1 * 0 + 0).
Proof. reflexivity. Qed.

Lemma composeA_correct : forall s1 s2 x,
  forwardA (composeA s1 s2) x = forwardA s2 (forwardA s1 x).
Proof.
  intros. unfold forwardA, composeA. simpl. cring_paths.
Qed.

(** * Single theorems moved along the equivalence *)

Lemma identity_is_id_B : forall s : SpecB,
  is_identity (B_to_A s) ->
  forall x, forwardB s x = x.
Proof.
  intros s Hid x.
  rewrite <- forwardA_B_to_A.
  exact (identity_is_id _ Hid x).
Qed.

Definition composeB (s1 s2 : SpecB) : SpecB :=
  A_to_B (composeA (B_to_A s1) (B_to_A s2)).

Lemma composeB_correct : forall s1 s2 x,
  forwardB (composeB s1 s2) x = forwardB s2 (forwardB s1 x).
Proof.
  intros s1 s2 x. unfold composeB.
  rewrite forwardB_A_to_B, composeA_correct, !forwardA_B_to_A.
  reflexivity.
Qed.

(** * Every property moved along a path of layers *)

(** A layer: a carrier of parameters with a forward map. *)
Definition Layer : Type := { T : Type & T -> R -> R }.

Definition layerA : Layer := (SpecA; forwardA).

Definition layerB : Layer := (SpecB; forwardB).

(** The path of carriers, from univalence. *)
Definition specAB_path : SpecA = SpecB :=
  path_universe_uncurried specAB_equiv.

(** The equivalence and the commuting triangle give a path of layers:
    transporting [forwardA] along [path_universe] precomposes it with
    [B_to_A]. *)
Definition layerAB_path : layerA = layerB.
Proof.
  snapply path_sigma.
  - exact specAB_path.
  - funext s x.
    rewrite transport_arrow_toconst, transport_path_universe_V_uncurried.
    exact (forwardA_B_to_A s x).
Qed.

Definition transfer (P : Layer -> Type) : P layerA -> P layerB :=
  transport P layerAB_path.

(** A property stated for every layer: a forward map fixing 0 and 1
    is the identity. *)
Definition FixesZeroOne (L : Layer) : Type :=
  forall t : L.1, L.2 t 0 = 0 -> L.2 t 1 = 1 -> forall x, L.2 t x = x.

Lemma fixes_zero_one_A : FixesZeroOne layerA.
Proof.
  intros [w b] H0 H1 x. cbn in *. unfold forwardA in *; cbn in *.
  assert (Hb : b = 0). { rewrite <- H0. cring_paths. }
  assert (Hw : w = 1). { rewrite <- H1, Hb. cring_paths. }
  rewrite Hw, Hb. cring_paths.
Qed.

(** The same theorem for B, by transport alone. *)
Lemma fixes_zero_one_B : forall s : SpecB,
  forwardB s 0 = 0 -> forwardB s 1 = 1 -> forall x, forwardB s x = x.
Proof. exact (transfer FixesZeroOne fixes_zero_one_A). Qed.

End Classical.
