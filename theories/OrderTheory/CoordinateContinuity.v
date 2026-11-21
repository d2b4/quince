(** Scott continuity on a binary product can be checked one coordinate
    at a time: a map out of X × Y that is Scott-continuous in each
    argument separately is Scott-continuous.

    Translated from UniMath.OrderTheory.DCPOs.Core.CoordinateContinuity
    (Niels van der Weide) into the Coq-HoTT foundation.  Upstream goes
    through the Fubini theorem; here the supremum is compared directly
    by antisymmetry.

    Contents:
    1. Coordinatewise continuity gives monotonicity
    2. Coordinatewise continuity preserves suprema
    3. The bundled map [coordinates_scm]

    Layer: OrderTheory.

    Provenance: UniMath; module
    UniMath.OrderTheory.DCPOs.Core.CoordinateContinuity; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 93 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets DCPOs ScottContinuous ScottContinuousMaps ProductDCPO.

Local Open Scope dcpo_scope.

Section Coordinates.

  Context `{Funext} {X Y Z : DCPO} (f : X × Y -> Z).
  Context (Hf1 : forall x : X, is_scott_continuous (fun y : Y => f (x, y))).
  Context (Hf2 : forall y : Y, is_scott_continuous (fun x : X => f (x, y))).

  (** * 1. Monotonicity *)

  Lemma coordinates_monotone : is_monotone f.
  Proof.
    intros [x1 y1] [x2 y2] [p q].
    exact (transitivity (is_scott_continuous_monotone (Hf1 x1) y1 y2 q)
             (is_scott_continuous_monotone (Hf2 y2) x1 x2 p)).
  Qed.

  (** * 2. Preservation of suprema *)

  Lemma coordinates_lub (D : DirectedSet (dcpo_rel (X × Y)))
    : f (dcpo_lub D) = dcpo_lub (directed_set_image coordinates_monotone D).
  Proof.
    pose (D1 := scm_image pr1_scm D).
    pose (D2 := scm_image pr2_scm D).
    apply (dcpo_antisymm Z).
    - refine (transport (fun z => z ⊑ _)
                (ap f (prod_dcpo_lub D)
                 @ is_scott_continuous_on_lub (Hf2 (dcpo_lub D2)) D1)^ _).
      refine (dcpo_lub_le (directed_set_image
                (is_scott_continuous_monotone (Hf2 (dcpo_lub D2))) D1) (fun i => _)).
      refine (transport (fun z => z ⊑ _)
                (is_scott_continuous_on_lub (Hf1 (ds_map D1 i)) D2)^ _).
      refine (dcpo_lub_le (directed_set_image
                (is_scott_continuous_monotone (Hf1 (ds_map D1 i))) D2) (fun j => _)).
      refine (Trunc_rec _ (ds_upper D i j)). intros [k [p q]].
      refine (transitivity _ (le_dcpo_lub (directed_set_image coordinates_monotone D) k)).
      refine (transitivity (coordinates_monotone
                              (ds_map D1 i, ds_map D2 j)
                              (fst (ds_map D k), snd (ds_map D k)) (fst p, snd q)) _).
      exact (eq_to_le_dcpo (ap f (eta_prod (ds_map D k)))).
    - refine (dcpo_lub_le (directed_set_image coordinates_monotone D) (fun k =>
                coordinates_monotone (ds_map D k) (dcpo_lub D) (le_dcpo_lub D k))).
  Qed.

  (** * 3. The bundled map *)

  Definition coordinates_scm : ScottContinuousMap (X × Y) Z :=
    Build_ScottContinuousMap_lub f coordinates_monotone coordinates_lub.

  Example coordinates_scm_apply (x : X) (y : Y) : coordinates_scm (x, y) = f (x, y)
    := idpath.

End Coordinates.
