(** Discrete DCPOs: every set is a DCPO under equality, every map out
    of it is Scott-continuous, and the identity from the discrete DCPO
    on a DCPO's carrier is Scott-continuous.  Upstream calls this map
    the counit of the discrete adjunction; the adjunction itself
    (upstream's displayed-category files) is not ported.

    Translated from UniMath.OrderTheory.DCPOs.Examples.Discrete
    (Niels van der Weide), sections 1 to 4, into the Coq-HoTT
    foundation.

    Contents:
    1. The discrete DCPO [discrete_dcpo] and its suprema
    2. Maps from the discrete DCPO
    3. The counit [discrete_counit_scm]
    4. Way-below is equality; a basis and a continuity structure

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Examples.Discrete;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 323 upstream lines;
    adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets LeastUpperBounds DCPOs ScottContinuous ScottContinuousMaps
  WayBelow ContinuousDCPO DCPOBasis.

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
  Qed.

  Global Instance ishprop_discrete_rel (x y : A) : IsHProp (discrete_rel x y).
  Proof.
    unfold discrete_rel. exact _.
  Qed.

  (** A directed family in a discrete order is constant, so any of its
      elements is its supremum. *)
  Lemma is_dcpo_discrete : is_dcpo discrete_rel.
  Proof.
    intros I D HD.
    pose proof (ishprop_lub discrete_rel (fun x y p _ => p) D) as HL.
    refine (Trunc_rec _ (fst HD)). intro i.
    exists (D i). split.
    - intro j.
      refine (Trunc_rec _ (snd HD i j)). intros [k [p q]].
      exact (q @ p^).
    - intros a Ha. exact (Ha i).
  Defined. (* data: the least upper bounds, which the lub examples reduce *)

  Definition discrete_dcpo : DCPO :=
    make_dcpo A discrete_rel _ (fun x y p _ => p) _ is_dcpo_discrete.

  Lemma discrete_dcpo_lub (D : DirectedSet (dcpo_rel discrete_dcpo))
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

(** * 4. Way-below is equality; a basis and a continuity structure *)

Section DiscreteBasis.

  Context `{Funext} (A : Type) `{IsHSet A}.

  Lemma discrete_eq_to_way_below {x y : discrete_dcpo A} (p : x = y) : x ≪ y.
  Proof.
    destruct p. intros D q.
    refine (Trunc_rec _ (ds_inhabited D)). intro i.
    exact (tr (i; q @ discrete_dcpo_lub A D i)).
  Qed.

  Definition discrete_way_below_to_eq {x y : discrete_dcpo A} (p : x ≪ y) : x = y :=
    way_below_le p.

  Definition discrete_dcpo_basis_data : dcpo_basis_data (discrete_dcpo A) :=
    Build_dcpo_basis_data A (idmap : A -> discrete_dcpo A) paths
      (fun b x => equiv_iff_hprop discrete_eq_to_way_below discrete_way_below_to_eq).

  Lemma discrete_dcpo_basis_laws : dcpo_basis_laws discrete_dcpo_basis_data.
  Proof.
    intro x. split.
    - split.
      + exact (tr (x; idpath)).
      + intros [y1 p1] [y2 p2]. exact (tr ((x; idpath); (p1, p2))).
    - split.
      + intros [y p]. exact p.
      + intros y Hy. exact (Hy (x; idpath)).
  Qed.

  Definition discrete_dcpo_basis : dcpo_basis (discrete_dcpo A) :=
    Build_dcpo_basis _ discrete_dcpo_basis_laws.

  Definition discrete_continuous_struct : continuous_dcpo_struct (discrete_dcpo A) :=
    continuous_struct_from_basis discrete_dcpo_basis.

End DiscreteBasis.
