(** Updating a dependent function at one point. For an index type
    with decidable paths, [update f i a] is [f] with its value at [i]
    replaced by [a : X i]: at a [j] equal to [i] it is [a] carried
    along the path, elsewhere [f j]. It reads back [a] at [i]
    ([update_same]) and [f j] at any [j] apart from [i]
    ([update_other]); updating by the value already there changes
    nothing ([update_self]); updates at two distinct points commute
    ([update_comm]); a second update at the same point overrides the
    first ([update_update]). For a constant family the transport drops out
    ([update_const]). Products of connected subsets, multilinear maps,
    the rows of a matrix and sequences of events all change one
    coordinate through it.

    Original; the statement shapes are Mathlib's [Function.update],
    [Function.update_self], [Function.update_of_ne],
    [Function.update_eq_self], [Function.update_comm],
    [Function.update_idem] and
    [Function.update_apply] (Mathlib, commit
    56a005855ea17e0b0958f73ec801ae140b0a1679,
    [Logic.Function.Basic]), with decidable paths in place of
    [DecidableEq].

    Contents:
    1. Updating one point
    2. Examples

    Layer: Hierarchy.
    Dependencies: HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.

(** * 1. Updating one point *)

Section Update.

  Context {I : Type} `{DecidablePaths I} (X : I -> Type).

  Definition update (f : forall i, X i) (i : I) (a : X i) : forall j, X j
    := fun j => match dec_paths i j with
                | inl p => transport X p a
                | inr _ => f j
                end.

  Lemma update_same (f : forall i, X i) (i : I) (a : X i) : update f i a i = a.
  Proof.
    unfold update. destruct (dec_paths i i) as [p | n]; [| elim (n idpath)].
    exact (ap (fun q => transport X q a) (path_ishprop p idpath)).
  Qed.

  Lemma update_other (f : forall i, X i) (i j : I) (a : X i) (q : i <> j)
    : update f i a j = f j.
  Proof.
    unfold update. destruct (dec_paths i j) as [p | _]; [elim (q p) | reflexivity].
  Qed.

  Lemma update_cases (f : forall i, X i) (i : I) (a : X i) (j : I)
    : (update f i a j = f j) + {p : i = j & update f i a j = transport X p a}.
  Proof.
    unfold update. destruct (dec_paths i j) as [p | n]; [right; exact (p; idpath) | left].
    reflexivity.
  Qed.

  Lemma update_self `{Funext} (f : forall i, X i) (i : I) : update f i (f i) = f.
  Proof.
    apply path_forall. intro j.
    destruct (update_cases f i (f i) j) as [e | [p e]]; [exact e | exact (e @ apD f p)].
  Qed.

  Lemma update_comm `{Funext} (f : forall i, X i) (i j : I) (q : i <> j)
    (a : X i) (b : X j)
    : update (update f i a) j b = update (update f j b) i a.
  Proof.
    apply path_forall. intro k. unfold update.
    destruct (dec_paths j k) as [p | _], (dec_paths i k) as [p' | _]; try reflexivity.
    destruct p, p'. elim (q idpath).
  Qed.

  Lemma update_update `{Funext} (f : forall i, X i) (i : I) (a b : X i)
    : update (update f i a) i b = update f i b.
  Proof.
    apply path_forall. intro j. unfold update. destruct (dec_paths i j); reflexivity.
  Qed.

End Update.

Arguments update {I _ X} f i a j.

(** For a constant family the update is a choice between [a] and
    [f j]. *)
(** A map after an updated family updates the family of images. *)
Lemma update_after `{Funext} {I A B : Type} `{DecidablePaths I} (g : A -> B) (f : I -> A) (i : I)
  (a : A) : (fun j => g (update f i a j)) = update (fun j => g (f j)) i (g a).
Proof.
  apply path_forall. intro j. unfold update. destruct (dec_paths i j) as [q | q].
  - destruct q. reflexivity.
  - reflexivity.
Qed.

Lemma update_const {I A : Type} `{DecidablePaths I} (f : I -> A) (i : I) (a : A) (j : I)
  : update f i a j = match dec_paths i j with inl _ => a | inr _ => f j end.
Proof.
  unfold update. destruct (dec_paths i j) as [p | _]; [exact (transport_const p a) | reflexivity].
Qed.

(** * 2. Examples *)

Example update_nat_at : update (fun _ : nat => 0%nat) 2%nat 5%nat 2%nat = 5%nat := idpath.

Example update_bool_other : update (X := fun _ : Bool => nat) (fun _ => 0%nat) true 5%nat false = 0%nat
  := idpath.

Example update_nat_other : update (fun _ : nat => 0%nat) 2%nat 5%nat 3%nat = 0%nat := idpath.

Example update_bool_dep
  : update (X := fun b : Bool => if b then nat else Bool) (fun b => match b with true => 0%nat | false => true end)
      true 7%nat true = 7%nat
  := idpath.
