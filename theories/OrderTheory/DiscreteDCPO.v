(** Discrete DCPOs: every set is a DCPO under equality, every map out
    of it is Scott-continuous, and the identity from the discrete DCPO
    on a DCPO's carrier is the counit of the discrete adjunction.

    Translated from UniMath.OrderTheory.DCPOs.Examples.Discrete
    (Niels van der Weide), sections 1 to 3, into the Coq-HoTT
    foundation.  Section 4 (a basis) needs the unported Basis module.

    Contents:
    1. The discrete DCPO [discrete_dcpo] and its suprema
    2. Maps from the discrete DCPO
    3. The counit [discrete_counit_scm]

    Layer: OrderTheory.
    Dependencies: DirectedSets, DCPOs, ScottContinuous,
    ScottContinuousMaps, HoTT Basics, Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets DCPOs ScottContinuous ScottContinuousMaps.

Local Open Scope dcpo_scope.

(** * 1. The discrete DCPO *)

Section DiscreteDCPO.

  Context `{Funext} (A : Type) `{IsHSet A}.

  Definition discrete_rel : Relation A := paths.

  Global Instance preorder_discrete_rel : PreOrder discrete_rel.
  Proof.
    constructor.
    - intro x. exact idpath.
    - intros x y z p q. exact (p @ q).
  Defined.

  Global Instance ishprop_discrete_rel (x y : A) : IsHProp (discrete_rel x y).
  Proof.
    unfold discrete_rel. exact _.
  Qed.

  (** A directed family in a discrete order is constant, so any of its
      elements is its supremum. *)
  Lemma is_dcpo_discrete : is_dcpo discrete_rel.
  Proof.
    intros I D HD.
    pose proof (ishprop_lub_sig discrete_rel (fun x y p _ => p) D) as HL.
    refine (Trunc_rec _ (fst HD)). intro i.
    exists (D i). split.
    - intro j.
      refine (Trunc_rec _ (snd HD i j)). intros [k [p q]].
      exact (q @ p^).
    - intros a Ha. exact (Ha i).
  Defined.

  Definition discrete_dcpo : DCPO :=
    Build_DCPO A discrete_rel _ (fun x y p _ => p) _ is_dcpo_discrete.

  Lemma discrete_dcpo_lub (D : directed_set (dcpo_rel discrete_dcpo))
      (i : ds_index D)
    : dcpo_lub D = ds_map D i.
  Proof.
    apply (dcpo_antisymm discrete_dcpo).
    - apply dcpo_lub_le. intro j.
      refine (Trunc_rec _ (ds_upper D i j)). intros [k [p q]].
      exact (q @ p^).
    - exact (le_dcpo_lub D i).
  Qed.

  (** * 2. Maps from the discrete DCPO *)

  Lemma from_discrete_is_scott_continuous {X : DCPO} (f : A -> X)
    : is_scott_continuous (f : discrete_dcpo -> X).
  Proof.
    apply (is_scott_continuous_chosen_lub (f : discrete_dcpo -> X)
             (fun x y p => eq_to_le_dcpo (ap f p))).
    intro D.
    refine (Trunc_rec _ (ds_inhabited D)). intro i.
    rewrite (discrete_dcpo_lub D i).
    apply (dcpo_antisymm X).
    - exact (le_dcpo_lub (directed_set_image _ D) i).
    - apply dcpo_lub_le. intro j.
      refine (Trunc_rec _ (ds_upper D i j)). intros [k [p q]].
      exact (eq_to_le_dcpo (ap f (q @ p^))).
  Qed.

  Definition from_discrete_scm {X : DCPO} (f : A -> X)
    : ScottContinuousMap discrete_dcpo X :=
    Build_ScottContinuousMap (f : discrete_dcpo -> X)
      (from_discrete_is_scott_continuous f).

End DiscreteDCPO.

(** Every map between sets is Scott-continuous for the discrete orders. *)
Definition discrete_mor_scm `{Funext} {A B : Type} `{IsHSet A} `{IsHSet B}
    (f : A -> B) : ScottContinuousMap (discrete_dcpo A) (discrete_dcpo B) :=
  from_discrete_scm A (f : A -> discrete_dcpo B).

(** * 3. The counit *)

Definition discrete_counit_scm `{Funext} (X : DCPO)
  : ScottContinuousMap (discrete_dcpo X) X :=
  from_discrete_scm X (idmap : X -> X).

Example discrete_counit_id `{Funext} (X : DCPO) (x : X)
  : discrete_counit_scm X x = x := idpath.
