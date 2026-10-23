(** What an Eulerian walk forces. An Eulerian walk of [G] from [u] to
    [v] crosses every edge once, so the degree of [G] at each vertex is
    the walk's degree there: odd exactly at [u] and [v] when they
    differ, even everywhere when the walk is closed. So [G] has no odd
    vertex or exactly two. Each vertex with a neighbour is an end of an
    edge the walk crosses, so it is on the walk and reached from [u].

    Original; the statements follow Mathlib's
    [Combinatorics.SimpleGraph.Trails] ([IsEulerian.even_degree_iff],
    [IsEulerian.card_odd_degree],
    [IsEulerian.connected_of_forall_not_isIsolated]), at the commit
    recorded in docs/sources/ledger/Mathlib.md. Mathlib counts the odd
    vertices as a finite set; here they are summed over [Fin n].

    Contents:
    1. Booleans of vertices, and neighbours
    2. The degrees of a graph with an Eulerian walk
    3. The odd vertices
    4. Reaching the vertices with a neighbour

    Layer: Combinatorics.
    Dependencies: GraphTrails, GraphWalkSplice, GraphWalks, GraphReach,
    GraphDelete, SimpleGraph, FinSearch, ListSum, FiniteSum, Hierarchy
    Operations, Notations, Monoid; HoTT Basics, Types, Truncations,
    Spaces.Nat, Spaces.Finite, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Finite.Fin Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum FiniteSum FinSearch
  SimpleGraph GraphDelete GraphReach GraphWalks GraphWalkSplice GraphTrails.

(** The natural numbers as the carrier of the sums, as in
    [SimpleGraph]; Numbers/Nat registers them globally, one layer up. *)
#[local] Instance plus_nat_euler_parity : Plus nat := nat_add.
#[local] Instance zero_nat_euler_parity : Zero nat := O.
#[local] Instance iscommutativemonoid_nat_euler_parity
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

(** * 1. Booleans of vertices, and neighbours *)

Lemma fin_eqb_false {n : nat} {x y : Fin n} (ne : x <> y) : fin_eqb x y = false.
Proof.
  unfold fin_eqb. destruct (dec (x = y)) as [p | _]; [elim (ne p) | reflexivity].
Qed.

Lemma xorb_self (b : Bool) : xorb b b = false.
Proof. destruct b; reflexivity. Qed.

(** A vertex of non-zero degree has a neighbour, found by search. *)
Definition neighbour_of_degree {n : nat} (G : SimpleGraph n) (x : Fin n)
  (d : degree G x <> 0) : {y : Fin n & adj G x y = true}.
Proof.
  destruct (search_fin (fun y => adj G x y = true) (fun _ => _)) as [s | z];
    [exact s |].
  elim d. refine (sum_fin_ext n _ _ _ @ sum_fin_zero n).
  intro y. pose proof (z y) as zy. destruct (adj G x y); [elim (zy idpath) | reflexivity].
Defined. (* data: the neighbour found *)

Example neighbour_path3
  : (neighbour_of_degree path3 fin_zero (fun p => neq_nat_zero_succ _ p^)).1
    = fsucc fin_zero
  := idpath.

Lemma degree_neq_zero {n : nat} (G : SimpleGraph n) {x y : Fin n}
  (e : adj G x y = true) : degree G x <> 0.
Proof.
  intro z. pose proof (sum_fin_nat_zero _ z y) as h; cbn in h.
  rewrite e in h. exact (neq_nat_zero_succ _ h^).
Qed.

(** * 2. The degrees of a graph with an Eulerian walk *)

Lemma degree_eulerian {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) (e : IsEulerian G u l) (x : Fin n)
  : degree G x = walk_degree u l x.
Proof. exact (sum_fin_ext n _ _ (fun j => (e x j)^)). Qed.

Theorem oddb_degree_eulerian {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) (e : IsEulerian G u l) (x : Fin n)
  : oddb (degree G x) = xorb (fin_eqb x u) (fin_eqb x (walk_end u l)).
Proof.
  rewrite (degree_eulerian G u l e x).
  exact (oddb_walk_degree G u l (iswalk_istrail G u l (istrail_eulerian e)) x).
Qed.

(** Mathlib's form: the degree at [x] is even exactly when [x] is
    neither end of a walk whose ends differ. *)
Corollary even_degree_eulerian {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) (e : IsEulerian G u l) (x : Fin n)
  : (oddb (degree G x) = false)
    <-> (u <> walk_end u l -> (x <> u) * (x <> walk_end u l)).
Proof.
  rewrite (oddb_degree_eulerian G u l e x). unfold fin_eqb.
  destruct (dec (x = u)) as [p | p], (dec (x = walk_end u l)) as [q | q];
    split; cbn.
  - intros _ ne. elim (ne (p^ @ q)).
  - reflexivity.
  - intro h; elim (false_ne_true h^).
  - intro h. elim (fst (h (fun r => q (p @ r))) p).
  - intro h; elim (false_ne_true h^).
  - intro h. elim (snd (h (fun r => p (q @ r^))) q).
  - intros _ _. exact (p, q).
  - reflexivity.
Qed.

(** * 3. The odd vertices *)

Definition odd_vertices {n : nat} (G : SimpleGraph n) : nat
  := sum_fin n (fun x => bool_nat (oddb (degree G x))).

Example odd_vertices_path3 : odd_vertices path3 = 2 := idpath.

(** A graph with an Eulerian walk has no odd vertex, or two. *)
Theorem odd_vertices_eulerian {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) (e : IsEulerian G u l)
  : (odd_vertices G = 0) + (odd_vertices G = 2).
Proof.
  unfold odd_vertices.
  rewrite (sum_fin_ext n _ _ (fun x => ap bool_nat (oddb_degree_eulerian G u l e x))).
  destruct (dec (u = walk_end u l)) as [p | ne].
  - left. refine (sum_fin_ext n _ _ _ @ sum_fin_zero n).
    intro x. rewrite <- p, xorb_self. reflexivity.
  - right. refine (sum_fin_ext n _ _ _ @ sum_fin_plus n _ _
                   @ ap011 nat_add (sum_fin_point u) (sum_fin_point (walk_end u l))).
    intro x. unfold fin_eqb.
    destruct (dec (x = u)) as [p | p], (dec (x = walk_end u l)) as [q | q];
      try reflexivity.
    elim (ne (p^ @ q)).
Qed.

(** * 4. Reaching the vertices with a neighbour *)

Theorem reach_eulerian {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) (e : IsEulerian G u l) (x : Fin n) (d : degree G x <> 0)
  : Reach G u x.
Proof.
  destruct (neighbour_of_degree G x d) as [y a].
  apply tr. apply (gpaths_on_walk G u l (iswalk_istrail G u l (istrail_eulerian e))).
  apply (crossings_on_walk u l y x).
  rewrite (e y x), (adj_symm G y x), a. exact (fun h => neq_nat_zero_succ _ h^).
Qed.
