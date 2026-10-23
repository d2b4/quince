(** Deleting an edge of a finite simple graph. Deleting the edge
    [(u, v)] removes the darts [(u, v)] and [(v, u)] and no others, so
    it lowers the degrees of [u] and [v] by one, the darts by two and,
    by the handshake lemma, the edges by one. The graph with an edge
    deleted is a subgraph, and deleting the same edge from a subgraph
    keeps it a subgraph.

    Original; the statements follow Mathlib's
    [Combinatorics.SimpleGraph.DeleteEdges] and
    [Combinatorics.SimpleGraph.DegreeSum], at the commit recorded in
    docs/sources/ledger/Mathlib.md.

    Contents:
    1. Deleting an edge
    2. Degrees and edges after deleting an edge
    3. Subgraphs

    Layer: Combinatorics.
    Dependencies: SimpleGraph, ListSum, FiniteSum, Hierarchy
    Operations, Notations, Monoid; HoTT Basics, Types, Spaces.Nat,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum FiniteSum SimpleGraph.

(** The natural numbers as the carrier of the sums, as in
    [SimpleGraph]; Numbers/Nat registers them globally, one layer up. *)
#[local] Instance plus_nat_graph_delete : Plus nat := nat_add.
#[local] Instance zero_nat_graph_delete : Zero nat := O.
#[local] Instance iscommutativemonoid_nat_graph_delete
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

(** * 1. Deleting an edge *)

Definition fin_eqb {n : nat} (i j : Fin n) : Bool
  := if dec (i = j) then true else false.

(** [(i, j)] is [(u, v)] or [(v, u)]. *)
Definition is_pair {n : nat} (u v i j : Fin n) : Bool
  := orb (andb (fin_eqb i u) (fin_eqb j v)) (andb (fin_eqb i v) (fin_eqb j u)).

Lemma is_pair_symm {n : nat} (u v i j : Fin n)
  : is_pair u v i j = is_pair u v j i.
Proof.
  unfold is_pair.
  destruct (fin_eqb i u), (fin_eqb j v), (fin_eqb i v), (fin_eqb j u);
    reflexivity.
Qed.

Definition delete_adj {n : nat} (G : SimpleGraph n) (u v : Fin n) (i j : Fin n)
  : Bool
  := andb (adj G i j) (negb (is_pair u v i j)).

Definition delete_edge {n : nat} (G : SimpleGraph n) (u v : Fin n)
  : SimpleGraph n.
Proof.
  snapply Build_SimpleGraph.
  - exact (delete_adj G u v).
  - intros i j. unfold delete_adj.
    exact (ap011 andb (adj_symm G i j) (ap negb (is_pair_symm u v i j))).
  - intro i. unfold delete_adj. rewrite (adj_irrefl G i). reflexivity.
Defined. (* data: the graph *)

Example is_pair_path3
  : (@is_pair 3 fin_zero fin_last fin_last fin_zero,
     @is_pair 3 fin_zero fin_last fin_zero fin_zero) = (true, false) := idpath.

Example edges_delete_path3
  : edges (delete_edge path3 fin_zero (fsucc fin_zero)) = 1 := idpath.

(** The ends of an edge are distinct. *)
Lemma adj_neq {n : nat} (G : SimpleGraph n) {u v : Fin n}
  (e : adj G u v = true) : u <> v.
Proof.
  intro p. destruct p. rewrite (adj_irrefl G u) in e.
  exact (false_ne_true e).
Qed.

(** * 2. Degrees and edges after deleting an edge *)

(** Deleting an edge [(u, v)] of [G] removes the darts [(u, v)] and
    [(v, u)] and no others. *)
Lemma bool_nat_adj_delete {n : nat} (G : SimpleGraph n) (u v : Fin n)
  (e : adj G u v = true) (i j : Fin n)
  : bool_nat (adj G i j)
    = bool_nat (adj (delete_edge G u v) i j)
      + (bool_nat (andb (fin_eqb i u) (fin_eqb j v))
         + bool_nat (andb (fin_eqb i v) (fin_eqb j u))).
Proof.
  pose proof (adj_neq G e) as uv.
  cbn; unfold delete_adj, is_pair, fin_eqb.
  destruct (dec (i = u)) as [p | p], (dec (j = v)) as [q | q],
    (dec (i = v)) as [p' | p'], (dec (j = u)) as [q' | q']; cbn.
  all: first
    [ solve [destruct (adj G i j); reflexivity]
    | elim (uv (p^ @ p'))
    | elim (uv (q'^ @ q))
    | (rewrite p, q, e; reflexivity)
    | (rewrite p', q', (adj_symm G v u), e; reflexivity) ].
Qed.

(** The indicator of one vertex sums to one. *)
Lemma sum_fin_point {n : nat} (u : Fin n)
  : sum_fin n (fun i => bool_nat (fin_eqb i u)) = 1.
Proof.
  refine (sum_fin_single n _ u _ @ _); unfold fin_eqb.
  - intros k nk. destruct (dec (k = u)) as [p | _]; [elim (nk p) | reflexivity].
  - destruct (dec (u = u)) as [_ | np]; [reflexivity | elim (np idpath)].
Qed.

(** A family exceeding another by one at one vertex sums to one
    more. *)
Lemma sum_fin_plus_point {n : nat} (f g : Fin n -> nat) (r : Fin n)
  (h : forall i, f i = g i + bool_nat (fin_eqb i r))
  : sum_fin n f = sum_fin n g + 1.
Proof.
  exact (sum_fin_ext n _ _ h @ sum_fin_plus n _ _ @ ap (plus _) (sum_fin_point r)).
Qed.

Lemma sum_fin_pair {n : nat} (i u v : Fin n)
  : sum_fin n (fun j => bool_nat (andb (fin_eqb i u) (fin_eqb j v)))
    = bool_nat (fin_eqb i u).
Proof.
  destruct (fin_eqb i u); [exact (sum_fin_point v) | exact (sum_fin_zero n)].
Qed.

(** Deleting the edge [(u, v)] lowers the degrees of [u] and [v] by
    one. *)
Lemma degree_delete_edge {n : nat} (G : SimpleGraph n) (u v : Fin n)
  (e : adj G u v = true) (i : Fin n)
  : degree G i = degree (delete_edge G u v) i
      + (bool_nat (fin_eqb i u) + bool_nat (fin_eqb i v)).
Proof.
  unfold degree.
  refine (sum_fin_ext n _ _ (bool_nat_adj_delete G u v e i) @ _).
  refine (sum_fin_plus n _ _ @ ap (plus _) (sum_fin_plus n _ _) @ _).
  exact (ap (plus _) (ap011 plus (sum_fin_pair i u v) (sum_fin_pair i v u))).
Qed.

Lemma darts_delete_edge {n : nat} (G : SimpleGraph n) (u v : Fin n)
  (e : adj G u v = true)
  : darts G = darts (delete_edge G u v) + 2.
Proof.
  unfold darts.
  refine (sum_fin_ext n _ _ (degree_delete_edge G u v e) @ _).
  refine (sum_fin_plus n _ _ @ ap (plus _) (sum_fin_plus n _ _) @ _).
  exact (ap (plus _) (ap011 plus (sum_fin_point u) (sum_fin_point v))).
Qed.

Lemma nat_double_inj (a b : nat) : a + a = b + b -> a = b.
Proof.
  revert b; induction a as [| a IH]; intros [| b] h.
  - reflexivity.
  - elim (neq_nat_zero_succ _ h).
  - elim (neq_nat_zero_succ _ h^).
  - apply (ap S), IH.
    rewrite !nat_add_succ_r in h. exact (path_nat_succ _ _ (path_nat_succ _ _ h)).
Qed.

(** Deleting an edge lowers the edge count by one. *)
Theorem edges_delete_edge {n : nat} (G : SimpleGraph n) (u v : Fin n)
  (e : adj G u v = true)
  : edges G = S (edges (delete_edge G u v)).
Proof.
  apply nat_double_inj.
  refine ((handshake G)^ @ darts_delete_edge G u v e @ _).
  refine (ap (fun d => d + 2) (handshake (delete_edge G u v))
          @ nat_add_comm _ 2 @ _).
  exact (ap S (nat_add_succ_r _ _))^.
Qed.

(** * 3. Subgraphs *)

Lemma issubgraph_delete_edge {n : nat} (G : SimpleGraph n) (u v : Fin n)
  : IsSubgraph (delete_edge G u v) G.
Proof.
  intros i j. cbn; unfold delete_adj.
  destruct (adj G i j); [reflexivity | exact idmap].
Qed.

(** Deleting an edge of a subgraph gives a subgraph of the graph with
    the same edge deleted. *)
Lemma issubgraph_delete_edge_mono {n : nat} {H G : SimpleGraph n}
  (s : IsSubgraph H G) (u v : Fin n)
  : IsSubgraph (delete_edge H u v) (delete_edge G u v).
Proof.
  intros i j. cbn; unfold delete_adj. pose proof (s i j) as si.
  destruct (adj H i j); cbn; [| intro c; elim (false_ne_true c)].
  rewrite (si idpath). exact idmap.
Qed.

Example issubgraph_path3
  : IsSubgraph (delete_edge path3 fin_zero (fsucc fin_zero)) path3
  := issubgraph_delete_edge path3 _ _.
