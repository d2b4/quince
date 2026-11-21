(** The DCPO of fixpoints of a Scott-continuous endomap: fixpoints are
    closed under directed suprema, so they form a sub-DCPO.

    Translated from UniMath.OrderTheory.DCPOs.Examples.Fixpoints
    (Niels van der Weide) into the Coq-HoTT foundation.

    Contents:
    1. Fixpoints are closed under least upper bounds [lub_fixpoint]
    2. The DCPO of fixpoints [fixpoint_dcpo]

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Examples.Fixpoints;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 60 upstream lines;
    mechanical.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.OrderTheory Require Import
  DirectedSets DCPOs ScottContinuousMaps SubDCPO.

Local Open Scope dcpo_scope.

Section FixpointDCPO.

  Context `{Funext}.
  Context {X : DCPO} (f : ScottContinuousMap X X).

  (** The predicate "x is a fixpoint of f"; a mere proposition because
      the carrier of a DCPO is a set. *)
  Definition is_fixpoint : X -> HProp := fun x => Build_HProp (f x = x).

  (** * 1. Fixpoints are closed under least upper bounds *)

  Lemma lub_fixpoint (D : DirectedSet (dcpo_rel X))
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
