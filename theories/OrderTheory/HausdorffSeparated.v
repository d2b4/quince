(** Hausdorff separated elements of a DCPO: two elements with disjoint
    Scott open neighbourhoods.  Separated elements are not ordered,
    and in a DCPO with a basis separation is witnessed by two basis
    approximants with no common upper bound in the basis.

    Translated from UniMath.OrderTheory.DCPOs.Elements.Maximal
    (Niels van der Weide), sections 2 to 4, into the Coq-HoTT
    foundation.  Split from MaximalElements.v for the file-size budget.
    Two predicates are disjoint when their meet in Hierarchy/Subsets
    lies in the empty subset.

    Contents:
    1. Disjoint predicates [are_disjoint]
    2. Hausdorff separated elements [is_hausdorff_separated]
    3. Properties: irreflexive, symmetric, excludes the order
    4. Characterisation through a basis

    Layer: OrderTheory.
    Dependencies: Preorders, DirectedSets, DCPOs, WayBelow,
    ScottTopology, ContinuousDCPO, DCPOBasis; Hierarchy Operations,
    Subsets; HoTT Basics, Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Subsets.
From Quince.OrderTheory Require Import
  Preorders DirectedSets DCPOs WayBelow ScottTopology ContinuousDCPO DCPOBasis.

Local Open Scope dcpo_scope.

(** * 1. Disjoint predicates *)

Definition are_disjoint {X : Type} (P Q : X -> HProp) : Type :=
  subset (meet P Q) bot.

Global Instance ishprop_are_disjoint `{Funext} {X : Type} (P Q : X -> HProp)
  : IsHProp (are_disjoint P Q).
Proof.
  unfold are_disjoint. exact _.
Qed.

Definition symm_are_disjoint {X : Type} {P Q : X -> HProp} (H : are_disjoint P Q)
  : are_disjoint Q P := fun z pq => H z (snd pq, fst pq).

(** * 2. Hausdorff separated elements *)

Definition is_hausdorff_separated `{Funext} {X : DCPO} (x y : X) : HProp :=
  merely { P : ScottOpen X & { Q : ScottOpen X & (P x * Q y) * are_disjoint P Q } }.

(** * 3. Properties *)

Section Properties.

  Context `{Funext} {X : DCPO}.

  Lemma irrefl_is_hausdorff_separated (x : X) : ~ is_hausdorff_separated x x.
  Proof.
    refine (Trunc_rec _). intros [P [Q [[Px Qx] Hd]]]. exact (Hd x (Px, Qx)).
  Qed.

  Lemma symm_is_hausdorff_separated {x y : X} (Hs : is_hausdorff_separated x y)
    : is_hausdorff_separated y x.
  Proof.
    revert Hs. refine (Trunc_rec _). intros [P [Q [[Px Qy] Hd]]].
    exact (tr (Q; (P; ((Qy, Px), symm_are_disjoint Hd)))).
  Qed.

  Lemma is_hausdorff_separated_not_le {x y : X} (Hs : is_hausdorff_separated x y)
    : ~ (x ⊑ y).
  Proof.
    intro p. revert Hs. refine (Trunc_rec _). intros [P [Q [[Px Qy] Hd]]].
    exact (Hd y (scott_open_upper (scott_open_is_open P) Px p, Qy)).
  Qed.

  Lemma is_hausdorff_separated_le {x y z : X} (p : y ⊑ z)
      (Hs : is_hausdorff_separated y x)
    : is_hausdorff_separated z x.
  Proof.
    revert Hs. refine (Trunc_rec _). intros [P [Q [[Py Qx] Hd]]].
    exact (tr (P; (Q; ((scott_open_upper (scott_open_is_open P) Py p, Qx), Hd)))).
  Qed.

End Properties.

(** * 4. Characterisation through a basis *)

Section BasisCharacterisation.

  Context `{Funext} {X : DCPO} (B : dcpo_basis X).

  (** Two basis approximants of [x] and [y] with no common upper bound
      in the basis. *)
  Definition basis_separated (x y : X) : HProp :=
    merely { b1 : B & { b2 : B &
      ((B b1 ≪ x) * (B b2 ≪ y)) * (~ merely { t : B & (B b1 ≪ B t) * (B b2 ≪ B t) }) } }.

  Lemma is_hausdorff_separated_to_basis {x y : X} (Hs : is_hausdorff_separated x y)
    : basis_separated x y.
  Proof.
    revert Hs. refine (Trunc_rec _). intros [P [Q [[Px Qy] Hd]]].
    pose (HP := scott_open_is_open P). pose (HQ := scott_open_is_open Q).
    refine (Trunc_rec _ (scott_open_inaccessible HP (directed_set_from_basis B x)
                           (transport (fun z => P z) (approximating_basis_lub B x)^ Px))).
    intros [[b1 p1] Pb1].
    refine (Trunc_rec _ (scott_open_inaccessible HQ (directed_set_from_basis B y)
                           (transport (fun z => Q z) (approximating_basis_lub B y)^ Qy))).
    intros [[b2 p2] Qb2].
    apply tr. exists b1, b2. refine ((basis_wb_to p1, basis_wb_to p2), _).
    refine (Trunc_rec _). intros [t [q1 q2]].
    exact (Hd (B t) (scott_open_upper HP Pb1 (way_below_le q1),
                    scott_open_upper HQ Qb2 (way_below_le q2))).
  Qed.

  Lemma basis_to_is_hausdorff_separated {x y : X} (Hs : basis_separated x y)
    : is_hausdorff_separated x y.
  Proof.
    revert Hs. refine (Trunc_rec _). intros [b1 [b2 [[p1 p2] n]]].
    pose (CX := continuous_struct_from_basis B).
    apply tr.
    exists (way_below_upper_scott_open CX (B b1)).
    exists (way_below_upper_scott_open CX (B b2)).
    refine ((p1, p2), _).
    intros z [q1 q2]. apply n.
    refine (Trunc_rec _ (basis_binary_interpolation B q1 q2)). intros [t [[r1 r2] _]].
    exact (tr (t; (r1, r2))).
  Qed.

  Definition is_hausdorff_separated_iff_basis (x y : X)
    : is_hausdorff_separated x y <~> basis_separated x y :=
    equiv_iff_hprop is_hausdorff_separated_to_basis basis_to_is_hausdorff_separated.

End BasisCharacterisation.
