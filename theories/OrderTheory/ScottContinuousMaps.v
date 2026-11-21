(** Scott-continuous maps between DCPOs, bundled: a function together
    with a proof of Scott continuity, with builders, extensionality,
    the action on least upper bounds, and the identity, composition,
    and constant maps.

    Translated from UniMath.OrderTheory.DCPOs.Core.ScottContinuous
    (Niels van der Weide), sections 5 to 7, into the Coq-HoTT
    foundation.  The unbundled notion is in ScottContinuous.v.

    Contents:
    1. Bundled maps [ScottContinuousMap], [StrictScottContinuousMap]
    2. Accessors and extensionality
    3. Builders from a chosen-lub condition
    4. Action on least upper bounds
    5. Identity, composition, and constant maps

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Core.ScottContinuous
    (sections 5-7); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 619
    upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.OrderTheory Require Import DirectedSets DCPOs ScottContinuous.

Local Open Scope dcpo_scope.

(** * 1. Bundled maps *)

Record ScottContinuousMap `{Funext} (X Y : DCPO) := {
  scm_map :> X -> Y ;
  scm_is_scott_continuous : is_scott_continuous scm_map
}.

Arguments scm_map {_ _ _} _ _.
Arguments scm_is_scott_continuous {_ _ _} _.
Arguments Build_ScottContinuousMap {_ _ _} _ _.

Record StrictScottContinuousMap `{Funext} (X Y : PointedDCPO) := {
  sscm_map :> X -> Y ;
  sscm_is_strict_scott_continuous : is_strict_scott_continuous sscm_map
}.

Arguments sscm_map {_ _ _} _ _.
Arguments sscm_is_strict_scott_continuous {_ _ _} _.
Arguments Build_StrictScottContinuousMap {_ _ _} _ _.

Definition sscm_to_scm `{Funext} {X Y : PointedDCPO}
    (f : StrictScottContinuousMap X Y) : ScottContinuousMap X Y :=
  Build_ScottContinuousMap f (fst (sscm_is_strict_scott_continuous f)).

Coercion sscm_to_scm : StrictScottContinuousMap >-> ScottContinuousMap.

(** * 2. Accessors and extensionality *)

Section Accessors.

  Context `{Funext}.

  Definition scm_monotone {X Y : DCPO} (f : ScottContinuousMap X Y)
      {x y : X} (p : x ⊑ y) : f x ⊑ f y :=
    is_scott_continuous_monotone (scm_is_scott_continuous f) x y p.

  Definition scm_image {X Y : DCPO} (f : ScottContinuousMap X Y)
      (D : DirectedSet (dcpo_rel X)) : DirectedSet (dcpo_rel Y) :=
    directed_set_image
      (is_scott_continuous_monotone (scm_is_scott_continuous f)) D.

  Definition sscm_on_bot {X Y : PointedDCPO}
      (f : StrictScottContinuousMap X Y)
    : f (pdcpo_bottom X) = pdcpo_bottom Y :=
    snd (sscm_is_strict_scott_continuous f).

  (** Two Scott-continuous maps agreeing pointwise are equal. *)
  Lemma path_scm {X Y : DCPO} {f g : ScottContinuousMap X Y}
      (p : forall x, f x = g x) : f = g.
  Proof.
    destruct f as [f Hf], g as [g Hg].
    assert (q : f = g) by (apply path_forall; exact p).
    destruct q.
    apply ap. apply path_ishprop.
  Qed.

  Lemma path_sscm {X Y : PointedDCPO} {f g : StrictScottContinuousMap X Y}
      (p : forall x, f x = g x) : f = g.
  Proof.
    destruct f as [f Hf], g as [g Hg].
    assert (q : f = g) by (apply path_forall; exact p).
    destruct q.
    apply ap. apply path_ishprop.
  Qed.

End Accessors.

(** * 3. Builders from a chosen-lub condition *)

Section Builders.

  Context `{Funext}.

  Definition Build_ScottContinuousMap_lub {X Y : DCPO} (f : X -> Y)
      (Hf1 : is_monotone f)
      (Hf2 : forall D : DirectedSet (dcpo_rel X),
          f (dcpo_lub D) = dcpo_lub (directed_set_image Hf1 D))
    : ScottContinuousMap X Y :=
    Build_ScottContinuousMap f (is_scott_continuous_chosen_lub f Hf1 Hf2).

  Definition Build_StrictScottContinuousMap_lub {X Y : PointedDCPO}
      (f : X -> Y) (Hf1 : is_monotone f)
      (Hf2 : forall D : DirectedSet (dcpo_rel X),
          f (dcpo_lub D) = dcpo_lub (directed_set_image Hf1 D))
      (Hf3 : f (pdcpo_bottom X) = pdcpo_bottom Y)
    : StrictScottContinuousMap X Y :=
    Build_StrictScottContinuousMap f
      (is_scott_continuous_chosen_lub f Hf1 Hf2, Hf3).

End Builders.

(** * 4. Action on least upper bounds *)

Lemma scm_on_lub `{Funext} {X Y : DCPO} (f : ScottContinuousMap X Y)
    (D : DirectedSet (dcpo_rel X))
  : f (dcpo_lub D) = dcpo_lub (scm_image f D).
Proof.
  exact (is_scott_continuous_on_lub (scm_is_scott_continuous f) D).
Qed.

(** * 5. Identity, composition, and constant maps *)

Section Examples.

  Context `{Funext}.

  Definition id_scm (X : DCPO) : ScottContinuousMap X X :=
    Build_ScottContinuousMap idmap (id_is_scott_continuous X).

  Definition comp_scm {X Y Z : DCPO}
      (f : ScottContinuousMap X Y) (g : ScottContinuousMap Y Z)
    : ScottContinuousMap X Z :=
    Build_ScottContinuousMap (g o f)
      (comp_is_scott_continuous (scm_is_scott_continuous f)
         (scm_is_scott_continuous g)).

  Definition const_scm (X : DCPO) {Y : DCPO} (y : Y)
    : ScottContinuousMap X Y :=
    Build_ScottContinuousMap (fun _ => y) (const_is_scott_continuous X y).

  Definition id_sscm (X : PointedDCPO) : StrictScottContinuousMap X X :=
    Build_StrictScottContinuousMap idmap (id_is_strict_scott_continuous X).

  Definition comp_sscm {X Y Z : PointedDCPO}
      (f : StrictScottContinuousMap X Y) (g : StrictScottContinuousMap Y Z)
    : StrictScottContinuousMap X Z :=
    Build_StrictScottContinuousMap (g o f)
      (comp_is_strict_scott_continuous (sscm_is_strict_scott_continuous f)
         (sscm_is_strict_scott_continuous g)).

  Definition const_sscm (X : PointedDCPO) {Y : PointedDCPO}
    : StrictScottContinuousMap X Y :=
    Build_StrictScottContinuousMap (fun _ => pdcpo_bottom Y)
      (const_is_strict_scott_continuous X).

  Example comp_scm_id_l {X Y : DCPO} (f : ScottContinuousMap X Y)
    : comp_scm (id_scm X) f = f.
  Proof.
    apply path_scm. intro x. reflexivity.
  Qed.

End Examples.

Notation "f · g" := (comp_scm f g) (at level 40) : dcpo_scope.
