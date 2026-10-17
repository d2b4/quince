(** Scott-continuous maps out of a DCPO with a basis: two maps are
    ordered when they are ordered on the basis and equal when they
    agree on it, and a map on the basis that is monotone along
    way-below extends to a Scott-continuous map, the greatest one below
    the given values.

    Translated from UniMath.OrderTheory.DCPOs.Basis.Basis
    (Niels van der Weide), sections 6 to 8, into the Coq-HoTT
    foundation.  Split from DCPOBasis.v for the file-size budget; the
    rewriting along suprema upstream is replaced by chains of
    [transitivity].

    Contents:
    1. The order on maps via the basis
    2. Equality of maps via the basis
    3. Extension of a map on the basis [scm_from_basis]

    Layer: OrderTheory.
    Dependencies: DirectedSets, DCPOs, WayBelow, ScottContinuous,
    ScottContinuousMaps, ContinuousDCPO, ContinuousInterpolation,
    DCPOBasis, HoTT Basics, Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets DCPOs WayBelow ScottContinuous ScottContinuousMaps
  ContinuousDCPO ContinuousInterpolation DCPOBasis.

Local Open Scope dcpo_scope.

Section MapsViaBasis.

  Context `{Funext} {X : DCPO} (B : dcpo_basis X) {Y : DCPO}.

  (** * 1. The order on maps via the basis *)

  Lemma scm_le_on_basis {f g : ScottContinuousMap X Y}
      (p : forall i : B, f (B i) ⊑ g (B i)) (x : X)
    : f x ⊑ g x.
  Proof.
    refine (transitivity (scm_monotone f (le_approximating_basis_lub B x)) _).
    refine (transitivity (eq_to_le_dcpo (scm_on_lub f (directed_set_from_basis B x))) _).
    refine (transitivity _ (scm_monotone g (eq_to_le_dcpo (approximating_basis_lub B x)))).
    refine (transitivity _ (eq_to_le_dcpo (scm_on_lub g (directed_set_from_basis B x))^)).
    apply dcpo_lub_le. intro i.
    exact (transitivity (p i.1)
             (le_dcpo_lub (scm_image g (directed_set_from_basis B x)) i)).
  Qed.

  Definition map_le_on_basis_if_scott_continuous {f g : X -> Y}
      (p : forall i : B, f (B i) ⊑ g (B i))
      (Hf : is_scott_continuous f) (Hg : is_scott_continuous g) (x : X)
    : f x ⊑ g x :=
    scm_le_on_basis (f := Build_ScottContinuousMap f Hf)
      (g := Build_ScottContinuousMap g Hg) p x.

  (** * 2. Equality of maps via the basis *)

  Lemma scm_eq_on_basis {f g : ScottContinuousMap X Y}
      (p : forall i : B, f (B i) = g (B i))
    : f = g.
  Proof.
    apply path_scm. intro x. apply (dcpo_antisymm Y).
    - apply scm_le_on_basis. intro i. exact (eq_to_le_dcpo (p i)).
    - apply scm_le_on_basis. intro i. exact (eq_to_le_dcpo (p i)^).
  Qed.

  Definition map_eq_on_basis_if_scott_continuous {f g : X -> Y}
      (p : forall i : B, f (B i) = g (B i))
      (Hf : is_scott_continuous f) (Hg : is_scott_continuous g) (x : X)
    : f x = g x :=
    ap (fun h : ScottContinuousMap X Y => h x)
      (scm_eq_on_basis (f := Build_ScottContinuousMap f Hf)
         (g := Build_ScottContinuousMap g Hg) p).

  (** * 3. Extension of a map on the basis *)

  Section ScottContinuousFromBasis.

    Context (f : B -> Y) (Hf : forall i1 i2 : B, B i1 ≪ B i2 -> f i1 ⊑ f i2).

    Lemma is_directed_map_from_basis (x : X)
      : is_directed (dcpo_rel Y) (fun i : basis_below_element B x => f i.1).
    Proof.
      split.
      - refine (Trunc_rec _ (ds_inhabited (directed_set_from_basis B x))).
        intro i. exact (tr i).
      - intros [i Hi] [j Hj].
        refine (Trunc_rec _ (basis_binary_interpolation B
                               (basis_wb_to Hi) (basis_wb_to Hj))).
        intros [k [[p q] r]].
        exact (tr ((k; basis_wb_from r); (Hf _ _ p, Hf _ _ q))).
    Qed.

    Definition map_directed_set_from_basis (x : X) : directed_set (dcpo_rel Y) :=
      Build_directed_set _ _ (is_directed_map_from_basis x).

    (** The extension sends [x] to the supremum of [f] over the basis
        elements way-below [x]. *)
    Definition map_from_basis (x : X) : Y :=
      dcpo_lub (map_directed_set_from_basis x).

    Lemma map_from_basis_monotone : is_monotone map_from_basis.
    Proof.
      intros x1 x2 p. apply dcpo_lub_le. intros [i q].
      exact (le_dcpo_lub (map_directed_set_from_basis x2)
               (i; basis_wb_from (trans_way_below_le (basis_wb_to q) p))).
    Qed.

    Lemma map_from_basis_lub (D : directed_set (dcpo_rel X))
      : map_from_basis (dcpo_lub D)
        = dcpo_lub (directed_set_image map_from_basis_monotone D).
    Proof.
      apply (dcpo_antisymm Y).
      - apply dcpo_lub_le. intros [i p].
        refine (Trunc_rec _ (unary_interpolation (continuous_struct_from_basis B)
                               (basis_wb_to p))).
        intros [j [q1 q2]].
        refine (Trunc_rec _ (q2 D (reflexivity _))). intros [k r].
        refine (transitivity _
                  (le_dcpo_lub (directed_set_image map_from_basis_monotone D) k)).
        exact (le_dcpo_lub (map_directed_set_from_basis (ds_map D k))
                 (i; basis_wb_from (trans_way_below_le q1 r))).
      - apply dcpo_lub_le. intro k. apply dcpo_lub_le. intros [j p].
        exact (le_dcpo_lub (map_directed_set_from_basis (dcpo_lub D))
                 (j; basis_wb_from
                       (trans_way_below_le (basis_wb_to p) (le_dcpo_lub D k)))).
    Qed.

    Definition scm_from_basis : ScottContinuousMap X Y :=
      Build_ScottContinuousMap_lub map_from_basis map_from_basis_monotone
        map_from_basis_lub.

    Lemma scm_from_basis_le (i : B) : scm_from_basis (B i) ⊑ f i.
    Proof.
      apply dcpo_lub_le. intros [j p]. exact (Hf _ _ (basis_wb_to p)).
    Qed.

    Lemma scm_from_basis_greatest (g : ScottContinuousMap X Y)
        (Hg : forall i : B, g (B i) ⊑ f i) (x : X)
      : g x ⊑ scm_from_basis x.
    Proof.
      refine (transitivity (scm_monotone g (le_approximating_basis_lub B x)) _).
      refine (transitivity (eq_to_le_dcpo (scm_on_lub g _)) _).
      apply dcpo_lub_le. intro i.
      exact (transitivity (Hg i.1) (le_dcpo_lub (map_directed_set_from_basis x) i)).
    Qed.

  End ScottContinuousFromBasis.

End MapsViaBasis.
