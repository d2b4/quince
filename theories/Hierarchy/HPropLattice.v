(** Propositions as a bounded lattice: conjunction is meet,
    disjunction is join, Empty is the bottom and Unit the top.

    Translated from [hProp_lattice] in UniMath.OrderTheory.Lattice.Lattice
    and [hProp_bounded_lattice] in UniMath.OrderTheory.Lattice.Bounded
    (Catherine Lelay, 2016) into the Coq-HoTT foundation; refounded on
    2026-10-17 as instances of the lattice classes.

    The operations are instances without hypotheses; the laws are
    equalities between propositions, so the instances of the classes
    assume Univalence.

    Contents:
    1. Meet, join, top and bottom on [HProp]
    2. The lattice laws and [islattice_hprop]
    3. The bounded lattice [isboundedlattice_hprop]

    Layer: Hierarchy.

    Provenance: UniMath; module UniMath.OrderTheory.Lattice.Lattice and
    Lattice.Bounded; commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 55
    upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType.
From Quince.Hierarchy Require Import
  Operations Notations Lattice BoundedLattice.
Local Open Scope hierarchy_scope.

(** * 1. The operations *)

Definition hprop_and (P Q : HProp) : HProp := Build_HProp (P * Q).

Definition hprop_or (P Q : HProp) : HProp := hor P Q.

Global Instance meet_hprop : Meet HProp := hprop_and.
Global Instance join_hprop : Join HProp := hprop_or.
Global Instance top_hprop : Top HProp := Build_HProp Unit.
Global Instance bot_hprop : Bot HProp := Build_HProp Empty.

Example hprop_top_example : (⊤ : HProp) := tt.

Example hprop_meet_example : (⊤ ⊓ ⊤ : HProp) := (tt, tt).

Example hprop_join_example : (⊥ ⊔ ⊤ : HProp) := tr (inr tt).

(** Swapping the disjuncts, a map that needs no Univalence;
    [hprop_or_comm] below is the path it gives. *)

Definition hprop_or_swap (P Q : HProp) : hprop_or P Q -> hprop_or Q P
  := Trunc_functor (-1) (fun x => match x with inl p => inr p | inr q => inl q end).

Example hprop_or_swap_example : hprop_or_swap ⊥ ⊤ (tr (inr tt)) = tr (inl tt)
  := idpath.

Section HPropLattice.

  Context `{Univalence}.

  (** * 2. The lattice laws *)

  (** Each law is a biimplication, so a path by the kernel's
      [path_iff_hprop]. *)

  Lemma hprop_and_assoc (P Q R : HProp)
    : hprop_and P (hprop_and Q R) = hprop_and (hprop_and P Q) R.
  Proof.
    apply path_iff_hprop.
    - intros [p [q r]]. exact ((p, q), r).
    - intros [[p q] r]. exact (p, (q, r)).
  Qed.

  Lemma hprop_and_comm (P Q : HProp) : hprop_and P Q = hprop_and Q P.
  Proof.
    apply path_iff_hprop; intros [p q]; exact (q, p).
  Qed.

  Lemma hprop_or_assoc (P Q R : HProp)
    : hprop_or P (hprop_or Q R) = hprop_or (hprop_or P Q) R.
  Proof.
    apply path_iff_hprop.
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
    exact (path_iff_hprop (hprop_or_swap P Q) (hprop_or_swap Q P)).
  Qed.

  Lemma hprop_and_absorb (P Q : HProp) : hprop_and P (hprop_or P Q) = P.
  Proof.
    apply path_iff_hprop.
    - exact fst.
    - intro p. exact (p, tr (inl p)).
  Qed.

  Lemma hprop_or_absorb (P Q : HProp) : hprop_or P (hprop_and P Q) = P.
  Proof.
    apply path_iff_hprop.
    - intro x. strip_truncations. destruct x as [p | [p q]]; exact p.
    - intro p. exact (tr (inl p)).
  Qed.

  Global Instance islattice_hprop : IsLattice HProp :=
    islattice_of_absorb
      hprop_and_assoc hprop_and_comm hprop_or_assoc hprop_or_comm
      hprop_and_absorb hprop_or_absorb.

  (** * 3. The bounded lattice *)

  Lemma hprop_or_empty (P : HProp) : hprop_or (Build_HProp Empty) P = P.
  Proof.
    apply path_iff_hprop.
    - intro x. strip_truncations. destruct x as [e | p].
      + elim e.
      + exact p.
    - intro p. exact (tr (inr p)).
  Qed.

  Lemma hprop_and_unit (P : HProp) : hprop_and (Build_HProp Unit) P = P.
  Proof.
    apply path_iff_hprop.
    - exact snd.
    - intro p. exact (tt, p).
  Qed.

  Global Instance isboundedlattice_hprop : IsBoundedLattice HProp :=
    {| bounded_lattice_lattice := islattice_hprop ;
       join_bot_l := hprop_or_empty ;
       meet_top_l := hprop_and_unit |}.

  Example hprop_empty_le_unit : (⊥ : HProp) ≤ ⊤ := bot_le ⊤.

End HPropLattice.
