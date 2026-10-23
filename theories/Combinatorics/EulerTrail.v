(** Trails from the parity of the degrees. When the degree of [G] is
    odd exactly at [u] and [v], if they differ, a trail from [u] that
    takes any edge at its current end and deletes it keeps that parity
    with its end in place of [u], so it can stop only at [v]: by
    induction on the edges, [G] has a trail from [u] to [v]. When every
    degree is even, a vertex with a neighbour [w] has a closed trail
    through [w], the trail from [w] back to it once the edge is
    deleted. Euler's theorem is in [Eulerian].

    Original; the route is Hierholzer's, as in the statement of
    Mathlib's TODO in [Combinatorics.SimpleGraph.Trails], at the commit
    recorded in docs/sources/ledger/Mathlib.md.

    Contents:
    1. A trail from [u] to [v]
    2. A closed trail at a vertex of an even graph

    Layer: Combinatorics.
    Dependencies: EulerParity, GraphTrails, GraphWalks, GraphDelete,
    SimpleGraph, ListSum, FiniteSum, Hierarchy Operations, Notations,
    Monoid; HoTT Basics, Types, Spaces.Nat, Spaces.Finite, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin
  Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum FiniteSum SimpleGraph
  GraphDelete GraphWalks GraphTrails EulerParity.

(** The natural numbers as the carrier of the sums, as in
    [SimpleGraph]; Numbers/Nat registers them globally, one layer up. *)
#[local] Instance plus_nat_euler_trail : Plus nat := nat_add.
#[local] Instance zero_nat_euler_trail : Zero nat := O.
#[local] Instance iscommutativemonoid_nat_euler_trail
  : IsCommutativeMonoid (A := nat) plus zero.
Proof.
  constructor.
  - constructor.
    + constructor.
      * exact _.
      * exact nat_add_assoc.
    + exact nat_add_zero_l.
    + exact nat_add_zero_r.
  - exact nat_add_comm.
Qed.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. A trail from [u] to [v] *)

(** The degree is odd exactly at [u] and [v], when they differ. *)
Definition DegreeParity {n : nat} (G : SimpleGraph n) (u v : Fin n) : Type
  := forall x, oddb (degree G x) = xorb (fin_eqb x u) (fin_eqb x v).

Example degreeparity_path3 : DegreeParity path3 fin_zero fin_last.
Proof. intros [[[[] | []] | []] | []]; reflexivity. Qed.

(** Deleting an edge [(u, w)] moves an end of the parity from [u] to
    [w]. *)
Lemma degreeparity_delete {n : nat} (G : SimpleGraph n) (u w v : Fin n)
  (e : adj G u w = true) (p : DegreeParity G u v)
  : DegreeParity (delete_edge G u w) w v.
Proof.
  intro x. pose proof (p x) as px.
  rewrite (degree_delete_edge G u w e x), !oddb_plus, !oddb_bool_nat in px.
  destruct (oddb (degree (delete_edge G u w) x)), (fin_eqb x u), (fin_eqb x w),
    (fin_eqb x v); cbn in px |- *; first [reflexivity | exact px | exact px^].
Qed.

Definition trail_of_parity (k : nat)
  : forall {n : nat} (G : SimpleGraph n) (u v : Fin n), edges G = k
    -> DegreeParity G u v -> {l : list (Fin n) & (IsTrail G u l * (walk_end u l = v))%type}.
Proof.
  induction k as [| k IH]; intros n G u v h p;
    (destruct (dec (u = v)) as [q | ne]; [exact (nil; (istrail_nil G u, q)) |]);
    (assert (d : degree G u <> 0);
     [ intro z; pose proof (p u) as pu;
       rewrite z, fin_eqb_refl, (fin_eqb_false ne) in pu;
       exact (false_ne_true pu) |]);
    destruct (neighbour_of_degree G u d) as [w e];
    pose proof (edges_delete_edge G u w e) as f.
  - elim (neq_nat_zero_succ _ (h^ @ f)).
  - destruct (IH n (delete_edge G u w) w v (path_nat_succ _ _ (f^ @ h))
               (degreeparity_delete G u w v e p)) as [l [t q]].
    exact (w :: l; (istrail_cons G u w l e t, q)).
Defined. (* data: the trail *)

(** * 2. A closed trail at a vertex of an even graph *)

Definition closed_trail {n : nat} (G : SimpleGraph n)
  (ev : forall y, oddb (degree G y) = false) (x : Fin n) (d : degree G x <> 0)
  : {w : Fin n & {c : list (Fin n)
      & (IsTrail G x (w :: c) * (walk_end w c = x))%type}}.
Proof.
  destruct (neighbour_of_degree G x d) as [w e].
  assert (p : DegreeParity G x x) by (intro y; rewrite ev, xorb_self; reflexivity).
  destruct (trail_of_parity _ (delete_edge G x w) w x idpath
              (degreeparity_delete G x w x e p)) as [c [t q]].
  exact (w; c; (istrail_cons G x w c e t, q)).
Defined. (* data: the closed trail *)
