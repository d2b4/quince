(** Scott-continuous maps between DCPOs, unbundled: monotone maps that
    send least upper bounds of directed families to least upper bounds.

    Translated from UniMath.OrderTheory.DCPOs.Core.ScottContinuous
    (Niels van der Weide), sections 1 to 3, into the Coq-HoTT
    foundation.  Upstream states the property for a dcpo_struct on an
    hSet; here the DCPO is the record of DCPOs.v, so the structure
    identity section (4) has no counterpart.  Sections 5 to 7 (bundled
    maps) are in ScottContinuousMaps.v; section 8 (preimages of Scott
    opens) is in ScottTopology.v and section 9 (reflecting apartness)
    in IntrinsicApartness.v.

    Contents:
    1. Monotone maps [is_monotone], the monotone maps of
       [MonotoneMaps] between the underlying partial orders
    2. Scott continuity [is_scott_continuous], strict variant for
       pointed DCPOs
    3. Accessors
    4. Identity, composition, and constant maps

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Core.ScottContinuous
    (sections 1-3); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 619
    upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets LeastUpperBounds DCPOs MonotoneMaps.

Local Open Scope dcpo_scope.

(** * 1. Monotone maps *)

(** A map between DCPOs is monotone when it is monotone between their
    partial orders: [forall x y, x ⊑ y -> f x ⊑ f y]. *)
Definition is_monotone `{Funext} {X Y : DCPO} (f : X -> Y) : Type :=
  is_monotone_po (dcpo_partial_order X) (dcpo_partial_order Y) f.

Example is_monotone_unfold `{Funext} {X Y : DCPO} (f : X -> Y)
  : is_monotone f = (forall x y : X, x ⊑ y -> f x ⊑ f y) := idpath.

Global Instance ishprop_is_monotone `{Funext} {X Y : DCPO} (f : X -> Y)
  : IsHProp (is_monotone f).
Proof.
  unfold is_monotone. exact _.
Qed.

(** * 2. Scott continuity *)

Section ScottContinuity.

  Context `{Funext}.
  Context {X Y : DCPO}.

  Definition is_scott_continuous (f : X -> Y) : Type :=
    is_monotone f *
    (forall (I : Type) (D : I -> X),
        is_directed (dcpo_rel X) D ->
        forall x : X, is_least_upperbound (dcpo_rel X) D x ->
        is_least_upperbound (dcpo_rel Y) (fun i => f (D i)) (f x)).

  Global Instance ishprop_is_scott_continuous (f : X -> Y)
    : IsHProp (is_scott_continuous f).
  Proof.
    unfold is_scott_continuous. exact _.
  Qed.

  (** * 3. Accessors *)

  Definition is_scott_continuous_monotone {f : X -> Y}
      (Hf : is_scott_continuous f) : is_monotone f := fst Hf.

  Definition is_scott_continuous_lub {f : X -> Y}
      (Hf : is_scott_continuous f)
      {I : Type} {D : I -> X} (HD : is_directed (dcpo_rel X) D)
      (x : X) (Hx : is_least_upperbound (dcpo_rel X) D x)
    : is_least_upperbound (dcpo_rel Y) (fun i => f (D i)) (f x) :=
    snd Hf I D HD x Hx.

  (** The image of a directed set under a monotone map. *)
  Definition directed_set_image {f : X -> Y} (Hf : is_monotone f)
      (D : DirectedSet (dcpo_rel X)) : DirectedSet (dcpo_rel Y) :=
    Build_DirectedSet (ds_index D) (fun i => f (ds_map D i))
      (is_directed_comp f Hf (ds_is_directed D)).

  (** Scott continuity can be checked against the chosen lubs. *)
  Lemma is_scott_continuous_chosen_lub (f : X -> Y)
      (Hf1 : is_monotone f)
      (Hf2 : forall D : DirectedSet (dcpo_rel X),
          f (dcpo_lub D) = dcpo_lub (directed_set_image Hf1 D))
    : is_scott_continuous f.
  Proof.
    split.
    - exact Hf1.
    - intros I D HD x Hx.
      pose (Ds := Build_DirectedSet I D HD).
      assert (p : x = dcpo_lub Ds).
      { exact (eq_lub (dcpo_rel X) (dcpo_antisymm X) D Hx
                 (dcpo_lub_is_least_ub Ds)). }
      rewrite p, (Hf2 Ds).
      exact (dcpo_lub_is_least_ub (directed_set_image Hf1 Ds)).
  Qed.

  Lemma is_scott_continuous_on_lub {f : X -> Y}
      (Hf : is_scott_continuous f) (D : DirectedSet (dcpo_rel X))
    : f (dcpo_lub D)
      = dcpo_lub (directed_set_image (is_scott_continuous_monotone Hf) D).
  Proof.
    refine (eq_lub (dcpo_rel Y) (dcpo_antisymm Y) _ _
              (dcpo_lub_is_least_ub _)).
    exact (is_scott_continuous_lub Hf (ds_is_directed D) _
             (dcpo_lub_is_least_ub D)).
  Qed.

End ScottContinuity.

(** Strict Scott continuity between pointed DCPOs. *)
Definition is_strict_scott_continuous `{Funext} {X Y : PointedDCPO}
    (f : X -> Y) : Type :=
  is_scott_continuous f * (f (pdcpo_bottom X) = pdcpo_bottom Y).

Definition is_strict_scott_continuous_on_bot `{Funext} {X Y : PointedDCPO}
    {f : X -> Y} (Hf : is_strict_scott_continuous f)
  : f (pdcpo_bottom X) = pdcpo_bottom Y := snd Hf.

Global Instance ishprop_is_strict_scott_continuous `{Funext}
    {X Y : PointedDCPO} (f : X -> Y)
  : IsHProp (is_strict_scott_continuous f).
Proof.
  unfold is_strict_scott_continuous. exact _.
Qed.

(** * 4. Identity, composition, and constant maps *)

Section Examples.

  Context `{Funext}.

  Lemma id_is_scott_continuous (X : DCPO) : is_scott_continuous (idmap : X -> X).
  Proof.
    split.
    - intros x y p. exact p.
    - intros I D HD x Hx. exact Hx.
  Qed.

  Lemma comp_is_scott_continuous {X Y Z : DCPO} {f : X -> Y} {g : Y -> Z}
      (Hf : is_scott_continuous f) (Hg : is_scott_continuous g)
    : is_scott_continuous (g o f).
  Proof.
    split.
    - intros x y p.
      exact (is_scott_continuous_monotone Hg _ _
               (is_scott_continuous_monotone Hf _ _ p)).
    - intros I D HD x Hx.
      exact (is_scott_continuous_lub Hg
               (is_directed_comp f (is_scott_continuous_monotone Hf) HD) _
               (is_scott_continuous_lub Hf HD x Hx)).
  Qed.

  Lemma const_is_scott_continuous (X : DCPO) {Y : DCPO} (y : Y)
    : is_scott_continuous (fun _ : X => y).
  Proof.
    split.
    - intros x1 x2 _. reflexivity.
    - intros I D HD x _. split.
      + intro i. reflexivity.
      + intros z Hz.
        refine (Trunc_rec _ (fst HD)). exact Hz.
  Qed.

  Lemma id_is_strict_scott_continuous (X : PointedDCPO)
    : is_strict_scott_continuous (idmap : X -> X).
  Proof.
    exact (id_is_scott_continuous X, idpath).
  Qed.

  Lemma comp_is_strict_scott_continuous {X Y Z : PointedDCPO}
      {f : X -> Y} {g : Y -> Z}
      (Hf : is_strict_scott_continuous f) (Hg : is_strict_scott_continuous g)
    : is_strict_scott_continuous (g o f).
  Proof.
    split.
    - exact (comp_is_scott_continuous (fst Hf) (fst Hg)).
    - exact (ap g (is_strict_scott_continuous_on_bot Hf)
             @ is_strict_scott_continuous_on_bot Hg).
  Qed.

  Lemma const_is_strict_scott_continuous (X : PointedDCPO) {Y : PointedDCPO}
    : is_strict_scott_continuous (fun _ : X => pdcpo_bottom Y).
  Proof.
    exact (const_is_scott_continuous X _, idpath).
  Qed.

End Examples.
