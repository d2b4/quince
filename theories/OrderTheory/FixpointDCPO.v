(** The DCPO of fixpoints of a Scott-continuous endomap: fixpoints are
    closed under directed suprema, so they form a sub-DCPO.

    Translated from UniMath.OrderTheory.DCPOs.Examples.Fixpoints
    (Niels van der Weide) into the Coq-HoTT foundation.

    Contents:
    1. Fixpoints are closed under least upper bounds [lub_fixpoint]
    2. The DCPO of fixpoints [fixpoint_dcpo]

    Layer: OrderTheory.
    Dependencies: Preorders, DirectedSets, DCPOs, ScottContinuous,
    ScottContinuousMaps, SubDCPO, HoTT Basics, Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  Preorders DirectedSets DCPOs ScottContinuous ScottContinuousMaps SubDCPO.

Local Open Scope dcpo_scope.

Section FixpointDCPO.

  Context `{Funext}.
  Context {X : DCPO} (f : ScottContinuousMap X X).

  (** The predicate "x is a fixpoint of f"; a mere proposition because
      the carrier of a DCPO is a set. *)
  Definition is_fixpoint : hsubtype X := fun x => Build_HProp (f x = x).

  (** * 1. Fixpoints are closed under least upper bounds *)

  Lemma lub_fixpoint (D : directed_set (dcpo_rel X))
      (HD : forall i, f (ds_map D i) = ds_map D i)
    : f (dcpo_lub D) = dcpo_lub D.
  Proof.
    rewrite scm_on_lub.
    apply (dcpo_antisymm X).
    - apply dcpo_lub_le. intro i. cbn.
      exact (transport (fun y => y ⊑ _) (HD i)^ (le_dcpo_lub D i)).
    - apply dcpo_lub_le. intro i.
      exact (transport (fun y => y ⊑ _) (HD i) (le_dcpo_lub (scm_image f D) i)).
  Qed.

  (** * 2. The DCPO of fixpoints *)

  Definition fixpoint_dcpo : DCPO :=
    sub_dcpo X is_fixpoint (fun D HD => lub_fixpoint D HD).

  Example fixpoint_dcpo_carrier : fixpoint_dcpo = { x : X & f x = x } :> Type
    := idpath.

End FixpointDCPO.
