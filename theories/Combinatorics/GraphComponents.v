(** Connected components of a finite simple graph, counted by their
    least vertices, the roots: a vertex is a root when it reaches no
    smaller vertex. Every vertex reaches a root, found by descending,
    and two joined roots are equal. Graphs with the same reachability
    have the same roots, and with no edges every vertex is a root.
    Deleting an edge whose ends stay joined changes no root; deleting a
    bridge, an edge whose ends are then not joined, splits one
    component in two, the larger of the two roots becoming a root.

    Original; the statements follow Mathlib's
    [Combinatorics.SimpleGraph.Connectivity.Connected]
    ([ConnectedComponent], [IsBridge]), at the commit recorded in
    docs/sources/ledger/Mathlib.md. Mathlib's components are a quotient
    type; here they are counted by their roots, which needs no
    quotient.

    Contents:
    1. Roots and components
    2. Components after deleting an edge

    Layer: Combinatorics.
    Dependencies: SimpleGraph, GraphDelete, GraphReach, FinInjective,
    ListSum, FiniteSum, Counting, Hierarchy Operations, Notations,
    Monoid; HoTT Basics, Types, Truncations.Core, Spaces.Nat,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum FiniteSum Counting FinInjective
  SimpleGraph GraphDelete GraphReach.

(** The natural numbers as the carrier of the sums, as in
    [SimpleGraph]; Numbers/Nat registers them globally, one layer up. *)
#[local] Instance plus_nat_components : Plus nat := nat_add.
#[local] Instance zero_nat_components : Zero nat := O.

Local Open Scope nat_scope.

(** * 1. Roots and components *)

Section Roots.

Context {n : nat} (G : SimpleGraph n).

(** [i] is the least vertex of its component. *)
Definition IsRoot (i : Fin n) : Type
  := forall j : Fin n, fin_to_nat j < fin_to_nat i -> ~ Reach G i j.

Instance decidable_isroot (i : Fin n) : Decidable (IsRoot i).
Proof.
  destruct (fin_forall_dec (fun j => fin_to_nat j < fin_to_nat i -> ~ Reach G i j) _)
    as [a | [j nj]].
  - exact (inl a).
  - exact (inr (fun a => nj (a j))).
Defined. (* data: the decision *)

Definition root_ind (i : Fin n) : nat := if dec (IsRoot i) then 1 else 0.

Definition components : nat := sum_fin n root_ind.

(** Two roots joined to each other are equal. *)
Lemma root_unique {r r' : Fin n} (q : IsRoot r) (q' : IsRoot r')
  (p : Reach G r r') : r = r'.
Proof.
  destruct (fin_trichotomy r r') as [[l | e] | g].
  - elim (q' r l (reach_symm p)).
  - exact e.
  - elim (q r' g p).
Qed.

(** Every vertex reaches a root, found by descending to smaller
    vertices. *)
Definition root_of_bound (m : nat)
  : forall x : Fin n, fin_to_nat x < m -> {r : Fin n & (Reach G x r * IsRoot r)%type}.
Proof.
  induction m as [| m IH]; intros x l.
  - elim (not_lt_zero_r _ l).
  - destruct (dec (IsRoot x)) as [q | nq].
    + exact (x; (reach_refl G x, q)).
    + destruct (fin_forall_dec (fun j => fin_to_nat j < fin_to_nat x -> ~ Reach G x j) _)
        as [a | [j nj]]; [elim (nq a) |].
      destruct (dec (fin_to_nat j < fin_to_nat x)) as [lj | lj];
        [| elim (nj (fun c => Empty_rec (lj c)))].
      destruct (dec (Reach G x j)) as [rj | rj]; [| elim (nj (fun _ => rj))].
      destruct (IH j (leq_trans lj (leq_pred' l))) as [r [rr qr]].
      exact (r; (reach_trans rj rr, qr)).
Defined. (* data: the root found *)

Definition root_of (x : Fin n) : {r : Fin n & (Reach G x r * IsRoot r)%type}
  := root_of_bound (S (fin_to_nat x)) x (leq_refl _).

End Roots.

Arguments root_ind {n} G i.

(** Graphs with the same reachability have the same roots. *)
Lemma components_reach_iff {n : nat} {H G : SimpleGraph n}
  (h : forall x y, Reach H x y <-> Reach G x y)
  : components H = components G.
Proof.
  apply sum_fin_ext. intro i. unfold root_ind.
  destruct (dec (IsRoot H i)) as [q | nq], (dec (IsRoot G i)) as [q' | nq'];
    try reflexivity.
  - elim (nq' (fun j l r => q j l (snd (h i j) r))).
  - elim (nq (fun j l r => q' j l (fst (h i j) r))).
Qed.

(** Without edges every vertex is its own component. *)
Lemma components_edges_zero {n : nat} (G : SimpleGraph n) (h : edges G = 0)
  : components G = n.
Proof.
  refine (@sum_fin_ext nat _ _ n (root_ind G) (fun _ => 1%nat) (fun i => _)
          @ sum_fin_const_nat n 1 @ nat_mul_one_r n).
  unfold root_ind. destruct (dec (IsRoot G i)) as [_ | nq]; [reflexivity |].
  elim nq. intros j l r. destruct (reach_edges_zero G h i j r).
  exact (lt_irrefl _ l).
Qed.

Example components_empty3 : components (delete_edge (delete_edge path3
  fin_zero (fsucc fin_zero)) (fsucc fin_zero) fin_last) = 3
  := components_edges_zero (delete_edge (delete_edge path3
       fin_zero (fsucc fin_zero)) (fsucc fin_zero) fin_last) idpath.

(** * 2. Components after deleting an edge *)

(** Adding a crossing between two components with roots [ra < rb]
    leaves every root but [rb]. *)
Lemma components_merge {n : nat} (G G' : SimpleGraph n) (a b : Fin n)
  (H : forall x y, Reach G x y <-> merely (ReachVia G' a b x y))
  (ra rb : Fin n) (pa : Reach G' a ra) (qa : IsRoot G' ra)
  (pb : Reach G' b rb) (qb : IsRoot G' rb)
  (lt : fin_to_nat ra < fin_to_nat rb)
  : components G' = S (components G).
Proof.
  assert (sub : forall x y, Reach G' x y -> Reach G x y)
    by (intros x y r; exact (snd (H x y) (tr (inl (inl r))))).
  assert (keep : forall i, IsRoot G' i -> i <> rb -> IsRoot G i).
  { intros i q nb j l r. refine (Trunc_rec _ (fst (H i j) r)).
    intro r'. destruct r' as [[r' | [r1 r2]] | [r1 r2]].
    - exact (q j l r').
    - pose proof (root_unique G' q qa (reach_trans r1 pa)) as ia.
      destruct ia.
      exact (qb j (lt_trans l lt) (reach_trans (reach_symm pb) r2)).
    - exact (nb (root_unique G' q qb (reach_trans r1 pb))). }
  unfold components. refine (_ @ nat_add_comm _ 1).
  apply (sum_fin_plus_point _ _ rb). intro i.
  unfold root_ind, fin_eqb.
  destruct (dec (i = rb)) as [p | p].
  - rewrite p.
    destruct (dec (IsRoot G' rb)) as [_ | nq]; [| elim (nq qb)].
    destruct (dec (IsRoot G rb)) as [q | _]; [| reflexivity].
    elim (q ra lt (snd (H rb ra) (tr (inr (reach_symm pb, pa))))).
  - destruct (dec (IsRoot G' i)) as [q | nq], (dec (IsRoot G i)) as [q' | nq'].
    + reflexivity.
    + elim (nq' (keep i q p)).
    + elim (nq (fun j l r => q' j l (sub _ _ r))).
    + reflexivity.
Qed.

(** Deleting a bridge splits one component in two. *)
Theorem components_delete_bridge {n : nat} (G : SimpleGraph n) (a b : Fin n)
  (e : adj G a b = true) (nj : ~ Reach (delete_edge G a b) a b)
  : components (delete_edge G a b) = S (components G).
Proof.
  set (G' := delete_edge G a b).
  destruct (root_of G' a) as [ra [pa qa]], (root_of G' b) as [rb [pb qb]].
  destruct (fin_trichotomy ra rb) as [[l | p] | g].
  - exact (components_merge G G' a b (reach_delete_edge G a b e) ra rb pa qa pb qb l).
  - destruct p. elim (nj (reach_trans pa (reach_symm pb))).
  - refine (components_merge G G' b a _ rb ra pb qb pa qa g).
    intros x y. refine (iff_compose (reach_delete_edge G a b e x y) _).
    split; apply Trunc_functor; exact reachvia_swap.
Qed.

(** Deleting an edge whose ends stay joined changes no component. *)
Lemma components_delete_joined {n : nat} (G : SimpleGraph n) (a b : Fin n)
  (e : adj G a b = true) (j : Reach (delete_edge G a b) a b)
  : components (delete_edge G a b) = components G.
Proof.
  apply components_reach_iff. intros x y.
  exact (iff_inverse (reach_delete_edge_joined G a b e j x y)).
Qed.
