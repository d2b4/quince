(** Dedekind cuts are an Archimedean ordered field, under the section
    hypotheses [ExcludedMiddle], [PropExt] and [Funext]. Hierarchy/OrderedRing's
    ordered fields carry decidable trichotomy, which is classical for
    cuts. The cuts are a constructive ordered field
    (CutsConstructiveField), and under excluded middle a constructive
    ordered field is an ordered field
    (Hierarchy/ClassicalOrderedField): the inverse is the reciprocal of
    CutsConstructiveField where a cut is apart from zero and zero
    elsewhere, and trichotomy decides both strict orders. Excluded
    middle is the kernel's, taken as a hypothesis here and never as a
    global axiom. The Archimedean property is CutsOrderAlg's.

    Original. The HoTT Book, first edition, Theorem 11.2.8, p. 381, says
    that the Dedekind reals form an ordered archimedean field in the
    sense of Definition 11.2.7, with the proof omitted. This file proves
    instead, under [ExcludedMiddle], [PropExt] and [Funext], a decidable field and
    an Archimedean strictly ordered ring; the constructive form, with
    apartness, is CutsConstructiveField's. The proofs are written fresh.

    Contents:
    1. Trichotomy and the inverse
    2. The decidable field
    3. The strictly ordered ring
    4. The Archimedean ordered field

    Layer: Numbers.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import PropExt.
From Quince.Hierarchy Require Import Operations Notations Field OrderedRing ClassicalOrderedField.
From Quince.Numbers Require Import Cuts CutsMult CutsOrder CutsOrderAlg CutsInv CutsRing CutsApart
  CutsMinMax CutsConstructiveField.
Local Open Scope hierarchy_scope.

Section Field.

  Context `{ExcludedMiddle} `{PropExt} `{Funext}.

  (** * 1. Trichotomy and the inverse *)

  (** Excluded middle decides the strict order, a proposition. *)
  #[local] Instance decidable_cut_lt (x y : Cut) : Decidable (x < y) := LEM _ _.

  Definition cut_trichotomy (x y : Cut) : ((cut_lt x y) + (x = y)) + (cut_lt y x)
    := trichotomy_dec_lt x y.

  Definition cut_inv : Cut -> Cut := inv_of_recip.

  #[local] Instance inv_cut : Inv Cut := cut_inv.

  Example inv_cut_unfold (x : Cut) : / x = cut_inv x := idpath.

  (** The inverse of a positive cut is CutsInv's. *)
  Example cut_inv_pos_eq (x : Cut) (p : 0 < x) : cut_inv x = cut_inv_pos x p
    := inv_of_recip_apart x (inr p).

  (** * 2. The decidable field *)

  Global Instance isdecfield_cut : IsDecField Cut := isdecfield_recip.

  (** * 3. The strictly ordered ring *)

  Global Instance isstrictorderedring_cut : IsStrictOrderedRing Cut
    := isstrictorderedring_pseudo.

  (** * 4. The Archimedean ordered field *)

  Global Instance isarchimedeanfield_cut : IsArchimedeanField Cut.
  Proof.
    snapply Build_IsArchimedeanField.
    - exact isorderedfield_dec_lt.
    - intro x. refine (Trunc_functor (-1) _ (cut_archimedean x)). intros [n h].
      exists n. exact (transport (cut_lt x) (of_nat_cut n)^ h).
  Defined. (* data: an instance whose fields are computed with *)

End Field.
