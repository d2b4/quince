(** HProp as a DCPO, ordered by implication: the Sierpinski space.
    Directed joins are mere existence over the index; the bottom is
    the empty proposition.

    Translated from UniMath.OrderTheory.DCPOs.Examples.Propositions
    (Niels van der Weide) into the Coq-HoTT foundation.  Antisymmetry
    of implication on HProp is propositional univalence, so the file
    assumes Univalence, as HPropLattice.v does.

    Contents:
    1. The implication order on HProp
    2. Least upper bounds of families [hprop_lub]
    3. The DCPO [hprop_dcpo]
    4. The pointed DCPO [hprop_pdcpo]

    Layer: OrderTheory.
    Dependencies: DirectedSets, DCPOs, HoTT Basics, Types,
    Truncations, Universes.TruncType.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType.
From Quince.OrderTheory Require Import DirectedSets DCPOs.

Section HPropDCPO.

  Context `{Univalence}.

  (** * 1. The implication order *)

  Definition hprop_le : Relation HProp := fun P Q => P -> Q.

  Global Instance preorder_hprop_le : PreOrder hprop_le.
  Proof.
    constructor.
    - intros P p. exact p.
    - intros P Q R f g p. exact (g (f p)).
  Defined.

  Global Instance ishprop_hprop_le (P Q : HProp) : IsHProp (hprop_le P Q).
  Proof.
    unfold hprop_le. exact _.
  Qed.

  Lemma antisymm_hprop_le (P Q : HProp)
    : hprop_le P Q -> hprop_le Q P -> P = Q.
  Proof.
    intros f g. apply path_hprop. exact (equiv_iff_hprop f g).
  Qed.

  (** * 2. Least upper bounds of families *)

  Definition hprop_exists {I : Type} (D : I -> HProp) : HProp :=
    Build_HProp (merely { i : I & D i }).

  (** Every family, directed or not, has a least upper bound. *)
  Lemma is_least_upperbound_hprop_exists {I : Type} (D : I -> HProp)
    : is_least_upperbound hprop_le D (hprop_exists D).
  Proof.
    split.
    - intros i p. exact (tr (i; p)).
    - intros Q HQ. unfold hprop_le, hprop_exists. cbn.
      refine (Trunc_rec _). intros [i p]. exact (HQ i p).
  Qed.

  Definition hprop_lub {I : Type} (D : I -> HProp) : Lub hprop_le D :=
    Build_Lub (hprop_exists D) (is_least_upperbound_hprop_exists D).

  (** * 3. The DCPO *)

  Lemma is_dcpo_hprop : is_dcpo hprop_le.
  Proof.
    intros I D _. exact (hprop_lub D).
  Defined.

  Definition hprop_dcpo : DCPO :=
    Build_DCPO HProp hprop_le _ antisymm_hprop_le _ is_dcpo_hprop.

  Example hprop_dcpo_lub_is_exists (D : DirectedSet hprop_le)
    : dcpo_lub (X := hprop_dcpo) D = hprop_exists (ds_map D).
  Proof.
    reflexivity.
  Qed.

  (** * 4. The pointed DCPO *)

  Definition hprop_pdcpo : PointedDCPO :=
    Build_PointedDCPO hprop_dcpo (Build_HProp Empty)
      (fun P (e : Empty) => Empty_rec e).

End HPropDCPO.
