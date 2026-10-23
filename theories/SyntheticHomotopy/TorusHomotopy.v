(** The torus is a connected 1-type, its fundamental group is [ℤ × ℤ],
    and its loop space is [Int * Int]: transport along the pointed
    equivalence with [Circle * Circle] and use that the fundamental
    group of a product is the product of the fundamental groups.

    Re-proved from Coq-HoTT Spaces.Torus.TorusHomotopy onto Quince's
    [Pi1], [GroupIso], [grp_prod] and [grp_iso_pi1_circle]. Upstream's
    [grp_iso_pi_prod] and [grp_iso_prod] (from its WildCat and
    Algebra.Groups) are [grp_iso_pi1_prod] and [group_iso_prod] here,
    stated for [Pi1] and Quince's groups.

    Contents:
    1. The torus is a connected 1-type
    2. Products of groups and the fundamental group of a product
    3. The fundamental group and loop space of the torus

    Layer: SyntheticHomotopy.
    Dependencies: TorusCircles, LoopsFunctor, Pi1, PiSpheres; Algebra
    Biproduct, GroupHom, SubgroupFactor; Hierarchy AlgebraStructures,
    Monoid; HoTT Basics, Types, Pointed (Core, Loops,
    pEquiv), Truncations, Spaces.Int,
    Spaces.Circle, Spaces.Torus.Torus.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops Pointed.pEquiv
  Truncations.Core Truncations.Connectedness
  Spaces.Int Spaces.Circle Spaces.Torus.Torus.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import Biproduct GroupHom SubgroupFactor.
From Quince.SyntheticHomotopy Require Import LoopsFunctor Pi1 PiSpheres TorusCircles.

Local Open Scope pointed_scope.

(** * 1. The torus is a connected 1-type *)

Global Instance is1type_torus `{Univalence} : IsTrunc 1 Torus
  := istrunc_equiv_istrunc _ equiv_torus_prod_Circle^-1.

Global Instance isconnected_torus `{Univalence} : IsConnected 0 Torus.
Proof.
  srapply (isconnected_equiv' _ _ equiv_torus_prod_Circle^-1).
  srapply (isconnected_equiv' _ _ (equiv_sigma_prod0 _ _)).
Qed.

Local Notation T := ([Torus, tbase]).
Local Notation S1 := ([Circle, base]).

(** The equivalence of TorusCircles, pointed. *)
Definition pequiv_torus_prod_circles `{Funext} : T <~>* S1 * S1.
Proof.
  srapply Build_pEquiv'.
  1: exact equiv_torus_prod_Circle.
  reflexivity.
Defined. (* data: a pointed equivalence, computed with *)

Example pequiv_torus_prod_circles_tbase `{Funext}
  : pequiv_torus_prod_circles tbase = (base, base) := idpath.

(** * 2. Products of groups and the fundamental group of a product *)

(** The direct product of two bundled groups. *)
Definition group_prod (G H : Group) : Group
  := grp_prod (opA := group_op G) (eA := group_unit G) (invA := group_inv G)
       (opB := group_op H) (eB := group_unit H) (invB := group_inv H).

Example group_prod_op (G H : Group) (x y : group_prod G H)
  : group_op (group_prod G H) x y = (group_op G (fst x) (fst y), group_op H (snd x) (snd y))
  := idpath.

(** Isomorphisms of the factors give one of the products. *)
Definition group_iso_prod {G G' H H' : Group} (f : GroupIso G G') (g : GroupIso H H')
  : GroupIso (group_prod G H) (group_prod G' H').
Proof.
  refine (equiv_functor_prod' f g; _).
  constructor. intros [a b] [c d].
  exact (path_prod' (grouphom_op f a c) (grouphom_op g b d)).
Defined. (* data: an isomorphism, computed with *)

Example group_iso_prod_apply {G G' H H' : Group} (f : GroupIso G G') (g : GroupIso H H')
  (x : group_prod G H)
  : group_iso_prod f g x = (f (fst x), g (snd x)) := idpath.

Section Pi1Prod.

  Context (X Y : pType).

  (** A loop in [X * Y] is a pair of loops; so is its class. *)
  Definition pi1_prod_map : Pi1 (X * Y) -> group_prod (Pi1 X) (Pi1 Y)
    := Trunc_rec (fun p => (tr (ap fst p), tr (ap snd p))).

  Example pi1_prod_map_tr (p : loops (X * Y))
    : pi1_prod_map (tr p) = (tr (ap fst p), tr (ap snd p)) := idpath.

  Definition grp_iso_pi1_prod : GroupIso (Pi1 (X * Y)) (group_prod (Pi1 X) (Pi1 Y)).
  Proof.
    snrefine (Build_Equiv _ _ pi1_prod_map _; _).
    - refine (isequiv_homotopic
                (equiv_Trunc_prod_cmp 0 o Trunc_functor 0 (equiv_path_prod _ _)^-1) _).
      intro a. strip_truncations. reflexivity.
    - constructor. intros a b. strip_truncations.
      exact (path_prod' (ap tr (ap_pp fst a b)) (ap tr (ap_pp snd a b))).
  Defined. (* data: an isomorphism, computed with *)

End Pi1Prod.

(** * 3. The fundamental group and loop space of the torus *)

Theorem pi1_torus `{Univalence}
  : GroupIso (Pi1 T) (group_prod int_group int_group).
Proof.
  refine (group_iso_compose _ (grp_iso_pi1_pequiv pequiv_torus_prod_circles)).
  refine (group_iso_compose _ (grp_iso_pi1_prod S1 S1)).
  exact (group_iso_prod grp_iso_pi1_circle grp_iso_pi1_circle).
Defined. (* data: an isomorphism *)

(** Since [T] is a 1-type, its loops are a set, equivalent to their
    0-truncation. *)
Theorem loops_torus `{Univalence} : loops T <~>* [Int * Int, (0%int, 0%int)].
Proof.
  srapply Build_pEquiv'.
  1: exact (equiv_compose' (group_iso_equiv pi1_torus) (equiv_tr 0 (loops T))).
  exact (grouphom_unit pi1_torus).
Defined. (* data: a pointed equivalence *)
