(** The least fixpoint of a Scott-continuous endomap of a pointed DCPO:
    the supremum of the chain ⊥ ⊑ f ⊥ ⊑ f (f ⊥) ⊑ ... is a fixpoint and
    is below every fixpoint (Kleene's fixpoint theorem).

    Translated from UniMath.OrderTheory.DCPOs.FixpointTheorems.LeastFixpoint
    (Niels van der Weide), sections 1 and 2, into the Coq-HoTT
    foundation.  Section 3 upstream (the least fixpoint as a
    Scott-continuous map on the function space) needs the unported
    exponentials of DCPOs.

    Contents:
    1. The bottom iteration chain [bot_iteration_map]
    2. The least fixpoint [least_fixpoint] and its two properties
    3. The pointed DCPO of fixpoints [fixpoint_pdcpo]

    Layer: OrderTheory.
    Dependencies: DirectedSets, DCPOs, ScottContinuous,
    ScottContinuousMaps, SubDCPO, FixpointDCPO, HoTT Basics, Types,
    Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets DCPOs ScottContinuous ScottContinuousMaps SubDCPO FixpointDCPO.

Local Open Scope dcpo_scope.

Section LeastFixpoint.

  Context `{Funext}.
  Context {X : PointedDCPO} (f : ScottContinuousMap X X).

  (** * 1. The bottom iteration chain *)

  Fixpoint bot_iteration_map (n : nat) : X :=
    match n with
    | O => pdcpo_bottom X
    | S n => f (bot_iteration_map n)
    end.

  Lemma bot_iteration_map_le_S (n : nat)
    : bot_iteration_map n ⊑ f (bot_iteration_map n).
  Proof.
    induction n as [|n IH].
    - apply pdcpo_is_bottom.
    - exact (scm_monotone f IH).
  Qed.

  Definition bot_iteration_directed_set : directed_set (dcpo_rel X) :=
    nat_directed_set bot_iteration_map bot_iteration_map_le_S.

  (** * 2. The least fixpoint *)

  Definition least_fixpoint : X := dcpo_lub bot_iteration_directed_set.

  Lemma is_fixpoint_least_fixpoint : f least_fixpoint = least_fixpoint.
  Proof.
    unfold least_fixpoint. rewrite scm_on_lub.
    apply (dcpo_antisymm X).
    - apply dcpo_lub_le. intro i.
      exact (le_dcpo_lub bot_iteration_directed_set (S i)).
    - apply dcpo_lub_le. intro i.
      exact (transitivity (bot_iteration_map_le_S i)
               (le_dcpo_lub (scm_image f bot_iteration_directed_set) i)).
  Qed.

  Theorem is_least_fixpoint_least_fixpoint (x : X) (p : f x = x)
    : least_fixpoint ⊑ x.
  Proof.
    apply dcpo_lub_le. intro n.
    induction n as [|n IH].
    - apply pdcpo_is_bottom.
    - exact (transport (fun y => _ ⊑ y) p (scm_monotone f IH)).
  Qed.

  (** * 3. The pointed DCPO of fixpoints *)

  Definition fixpoint_pdcpo : PointedDCPO :=
    Build_PointedDCPO (fixpoint_dcpo f)
      (least_fixpoint; is_fixpoint_least_fixpoint)
      (fun x => is_least_fixpoint_least_fixpoint x.1 x.2).

  Example bot_iteration_map_1 : bot_iteration_map 1 = f (pdcpo_bottom X)
    := idpath.

End LeastFixpoint.
