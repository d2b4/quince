(** The Lindelöf property of a space with a countable base. Let every
    open set of [X] be open for [open_base B], with [B : nat -> X -> HProp].
    Then an open cover [G : A -> X -> HProp] over a set [A] has a
    countable subcover, given as a sequence [s : nat -> option A]
    whose members cover [X] ([lindelof_seq]). For each [k], when some
    [G a] contains [B k], choice over [nat] picks one such [a]; every
    point lies in some [B k] inside a member of the cover, so in the
    picked one. The sequence is [None] at the other [k]: no member of
    the cover need exist when [X] is empty. Example: the trivial
    cover of a space by itself.

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), proof of 1.5 (p. 4),
    where the countable base is the metric balls about a countable
    dense set.

    Contents:
    1. The countable subcover
    2. Examples

    Layer: Topology.
    Dependencies: Space, Base; Hierarchy Operations, Subsets,
    Projective; HoTT Basics, Types, Truncations, ExcludedMiddle,
    Universes.TruncType.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType.
From Quince.Hierarchy Require Import Operations Subsets Projective.
From Quince.Topology Require Import Space Base.

Section Lindelof.

  Context `{ExcludedMiddle} `{Funext} {X : Type} `{Open X} (B : nat -> X -> HProp)
    (hB : forall U, is_open U -> @is_open X (open_base B) U).

  (** * 1. The countable subcover *)

  Theorem lindelof_seq `{HasTrChoice 0 nat} {A : Type} `{IsHSet A} (G : A -> X -> HProp)
    (oG : forall a, is_open (G a)) (cG : forall x, merely {a : A & G a x})
    : merely {s : nat -> option A
        & forall x, merely {k : nat & {a : A & ((s k = Some a) * G a x)%type}}}.
  Proof.
    pose (P := fun k => merely {a : A & subset (B k) (G a)}).
    assert (hc : forall k, merely (P k -> {a : A & subset (B k) (G a)})).
    { intro k. destruct (LEM (P k) _) as [h | nh].
      - strip_truncations. exact (tr (fun _ => h)).
      - exact (tr (fun h => Empty_rec (nh h))). }
    refine (Trunc_functor (-1) (fun ch : forall k, P k -> {a : A & subset (B k) (G a)} => _)
              (hasochoice (fun k => P k -> {a : A & subset (B k) (G a)}) (fun k => _) hc)).
    refine (fun k => match LEM (P k) _ with inl h => Some (ch k h).1 | inr _ => None end; _).
    intro x. pose proof (cG x) as c. strip_truncations. destruct c as [a g].
    pose proof (hB _ (oG a) x g) as b. strip_truncations. destruct b as [k [bk sk]].
    refine (tr (k; _)). destruct (LEM (P k) _) as [h | nh].
    - exact ((ch k h).1; (idpath, (ch k h).2 x bk)).
    - destruct (nh (tr (a; sk))).
  Qed.

End Lindelof.

(** * 2. Examples *)

(** A space covered by itself: the base [fun _ => ⊤] and the cover
    indexed by [Unit]. *)
Example lindelof_unit `{ExcludedMiddle} `{Funext} `{HasTrChoice 0 nat} {X : Type} `{Open X}
  (hB : forall U, is_open U -> @is_open X (open_base (fun _ : nat => fun _ : X => Build_HProp Unit)) U)
  (oT : is_open (fun _ : X => Build_HProp Unit))
  : merely {s : nat -> option Unit
      & forall x : X, merely {k : nat & {a : Unit & ((s k = Some a) * Unit)%type}}}
  := lindelof_seq _ hB (fun _ _ => Build_HProp Unit) (fun _ => oT) (fun _ => tr (tt; tt)).
