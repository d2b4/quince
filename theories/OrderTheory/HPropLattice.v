(** Propositions as a bounded lattice: conjunction is meet,
    disjunction is join, Empty is the bottom and Unit the top.

    Translated from [hProp_lattice] in UniMath.OrderTheory.Lattice.Lattice
    and [hProp_bounded_lattice] in UniMath.OrderTheory.Lattice.Bounded
    (Catherine Lelay, 2016) into the Coq-HoTT foundation.

    Equalities between propositions are paths in [HProp], so the file
    assumes Univalence throughout.

    Contents:
    1. Meet and join on [HProp]
    2. The lattice laws
    3. The bounded lattice [hprop_bounded_lattice]

    Layer: OrderTheory.
    Dependencies: Lattice, BoundedLattice, HoTT Basics, Types,
    Truncations, Universes.TruncType.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType.
From Quince.OrderTheory Require Import Lattice BoundedLattice.

Section HPropLattice.

  Context `{Univalence}.

  (** * 1. Meet and join on [HProp] *)

  Definition hprop_and (P Q : HProp) : HProp := Build_HProp (P * Q).

  Definition hprop_or (P Q : HProp) : HProp := hor P Q.

  (** A biimplication between propositions is a path. *)
  Local Definition path_iff {P Q : HProp} (f : P -> Q) (g : Q -> P)
    : P = Q := path_hprop (equiv_iff_hprop f g).

  (** * 2. The lattice laws *)

  Lemma hprop_and_assoc (P Q R : HProp)
    : hprop_and P (hprop_and Q R) = hprop_and (hprop_and P Q) R.
  Proof.
    apply path_iff.
    - intros [p [q r]]. exact ((p, q), r).
    - intros [[p q] r]. exact (p, (q, r)).
  Qed.

  Lemma hprop_and_comm (P Q : HProp) : hprop_and P Q = hprop_and Q P.
  Proof.
    apply path_iff; intros [p q]; exact (q, p).
  Qed.

  Lemma hprop_or_assoc (P Q R : HProp)
    : hprop_or P (hprop_or Q R) = hprop_or (hprop_or P Q) R.
  Proof.
    apply path_iff.
    - intro x. strip_truncations. destruct x as [p | x].
      + exact (tr (inl (tr (inl p)))).
      + strip_truncations. destruct x as [q | r].
        * exact (tr (inl (tr (inr q)))).
        * exact (tr (inr r)).
    - intro x. strip_truncations. destruct x as [x | r].
      + strip_truncations. destruct x as [p | q].
        * exact (tr (inl p)).
        * exact (tr (inr (tr (inl q)))).
      + exact (tr (inr (tr (inr r)))).
  Qed.

  Lemma hprop_or_comm (P Q : HProp) : hprop_or P Q = hprop_or Q P.
  Proof.
    apply path_iff; intro x; strip_truncations; destruct x as [p | q].
    - exact (tr (inr p)).
    - exact (tr (inl q)).
    - exact (tr (inr p)).
    - exact (tr (inl q)).
  Qed.

  Lemma hprop_and_absorb (P Q : HProp) : hprop_and P (hprop_or P Q) = P.
  Proof.
    apply path_iff.
    - exact fst.
    - intro p. exact (p, tr (inl p)).
  Qed.

  Lemma hprop_or_absorb (P Q : HProp) : hprop_or P (hprop_and P Q) = P.
  Proof.
    apply path_iff.
    - intro x. strip_truncations. destruct x as [p | [p q]]; exact p.
    - intro p. exact (tr (inl p)).
  Qed.

  Definition hprop_lattice : Lattice :=
    Build_Lattice HProp _ hprop_and hprop_or
      hprop_and_assoc hprop_and_comm hprop_or_assoc hprop_or_comm
      hprop_and_absorb hprop_or_absorb.

  (** * 3. The bounded lattice *)

  Lemma hprop_or_empty (P : HProp) : hprop_or (Build_HProp Empty) P = P.
  Proof.
    apply path_iff.
    - intro x. strip_truncations. destruct x as [e | p].
      + elim e.
      + exact p.
    - intro p. exact (tr (inr p)).
  Qed.

  Lemma hprop_and_unit (P : HProp) : hprop_and (Build_HProp Unit) P = P.
  Proof.
    apply path_iff.
    - exact snd.
    - intro p. exact (tt, p).
  Qed.

  Definition hprop_bounded_lattice : BoundedLattice :=
    Build_BoundedLattice hprop_lattice
      (Build_HProp Empty) (Build_HProp Unit)
      hprop_or_empty hprop_and_unit.

  Example hprop_empty_le_unit
    : lattice_le (L := hprop_lattice) (Build_HProp Empty) (Build_HProp Unit)
    := bot_le hprop_bounded_lattice _.

End HPropLattice.
