(** Forests and trees among the finite simple graphs. A graph is
    acyclic when every edge is a bridge, an edge whose ends are not
    joined without it; deleting a bridge adds one component, by
    [GraphComponents]. By induction on the edges, the edges and the
    components together number at least the vertices, exactly when the
    graph is acyclic. A connected graph on [m + 1] vertices has one
    component, so a tree on [m + 1] vertices has [m] edges, and a
    connected graph with [m] edges is a tree. Deleting edges that are
    not bridges, one at a time, leaves a spanning forest with the same
    reachability, and in a connected graph a spanning tree.

    Original; the statements follow Mathlib's
    [Combinatorics.SimpleGraph.Acyclic] ([IsAcyclic], [IsTree],
    [isAcyclic_iff_forall_isBridge], [IsTree.card_edgeFinset],
    [isTree_iff_connected_and_card], the spanning forests and trees),
    at the commit
    recorded in docs/sources/ledger/Mathlib.md. Mathlib defines a graph
    as acyclic when it has no cycle and proves that equivalent to every
    edge being a bridge; here the second form is the definition, since
    it is the one the counting uses. Mathlib's spanning trees come from
    a maximal acyclic subgraph, by Zorn's lemma in general; here they
    come from deleting edges on a finite graph.

    Contents:
    1. Forests: edges plus components
    2. Trees
    3. Spanning forests and spanning trees

    Layer: Combinatorics.
    Dependencies: SimpleGraph, GraphDelete, GraphReach, GraphComponents,
    FinInjective, ListSum, FiniteSum, Hierarchy Operations, Notations,
    Monoid; HoTT Basics, Types, Truncations.Core, Spaces.Nat,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum FiniteSum FinInjective
  SimpleGraph GraphDelete GraphReach GraphComponents.

(** The natural numbers as the carrier of the sums, as in
    [SimpleGraph]; Numbers/Nat registers them globally, one layer up. *)
#[local] Instance plus_nat_forest : Plus nat := nat_add.
#[local] Instance zero_nat_forest : Zero nat := O.

Local Open Scope nat_scope.

(** * 1. Forests: edges plus components *)

(** A graph is acyclic when every edge is a bridge. *)
Definition IsAcyclic {n : nat} (G : SimpleGraph n) : Type
  := forall a b, adj G a b = true -> ~ Reach (delete_edge G a b) a b.

Lemma isacyclic_delete_edge {n : nat} (G : SimpleGraph n) (a b : Fin n)
  (A : IsAcyclic G) : IsAcyclic (delete_edge G a b).
Proof.
  intros c d e r. apply (A c d (issubgraph_delete_edge G a b c d e)).
  exact (reach_mono (issubgraph_delete_edge_mono (issubgraph_delete_edge G a b) c d) r).
Qed.

Lemma isacyclic_edges_zero {n : nat} (G : SimpleGraph n) (h : edges G = 0)
  : IsAcyclic G.
Proof.
  intros a b e. rewrite (adj_edges_zero G h a b) in e. elim (false_ne_true e).
Qed.

(** Each edge joins at most two components. *)
Lemma edges_components_ge_k (k : nat)
  : forall {n : nat} (G : SimpleGraph n), edges G = k -> n <= k + components G.
Proof.
  induction k as [| k IH]; intros n G h.
  - rewrite (components_edges_zero G h). exact (leq_refl n).
  - destruct (edge_of_edges_succ G h) as [a [b e]].
    pose proof (path_nat_succ _ _ ((edges_delete_edge G a b e)^ @ h)) as h'.
    pose proof (IH n _ h') as ge.
    destruct (dec (Reach (delete_edge G a b) a b)) as [j | nj].
    + rewrite (components_delete_joined G a b e j) in ge.
      exact (leq_succ_r ge).
    + rewrite (components_delete_bridge G a b e nj), nat_add_succ_r in ge.
      exact ge.
Qed.

Theorem edges_components_ge {n : nat} (G : SimpleGraph n)
  : n <= edges G + components G.
Proof.
  exact (edges_components_ge_k _ G idpath).
Qed.

(** In a forest every edge joins two components. *)
Lemma forest_edges_components_k (k : nat)
  : forall {n : nat} (G : SimpleGraph n), edges G = k -> IsAcyclic G ->
    k + components G = n.
Proof.
  induction k as [| k IH]; intros n G h A.
  - exact (components_edges_zero G h).
  - destruct (edge_of_edges_succ G h) as [a [b e]].
    pose proof (path_nat_succ _ _ ((edges_delete_edge G a b e)^ @ h)) as h'.
    pose proof (IH n _ h' (isacyclic_delete_edge G a b A)) as c.
    rewrite (components_delete_bridge G a b e (A a b e)), nat_add_succ_r in c.
    exact c.
Qed.

Theorem forest_edges_components {n : nat} (G : SimpleGraph n) (A : IsAcyclic G)
  : edges G + components G = n.
Proof.
  exact (forest_edges_components_k _ G idpath A).
Qed.

(** A graph whose edges and components number its vertices is a
    forest: an edge whose ends stay joined would leave one too many. *)
Theorem isacyclic_edges_components {n : nat} (G : SimpleGraph n)
  (h : edges G + components G = n) : IsAcyclic G.
Proof.
  intros a b e j.
  pose proof (edges_components_ge (delete_edge G a b)) as ge.
  rewrite (components_delete_joined G a b e j) in ge.
  rewrite (edges_delete_edge G a b e) in h.
  exact (lt_irrefl n (transport (fun t => n < t) h (leq_succ ge))).
Qed.

(** * 2. Trees *)

Definition IsConnected {n : nat} (G : SimpleGraph n) : Type
  := forall x y, Reach G x y.

Definition IsTree {n : nat} (G : SimpleGraph n) : Type
  := (IsConnected G * IsAcyclic G)%type.

(** A connected graph has one component, rooted at [0]. *)
Lemma components_connected {m : nat} (G : SimpleGraph (S m)) (c : IsConnected G)
  : components G = 1.
Proof.
  unfold components.
  refine (sum_fin_ext _ _ (fun i => bool_nat (fin_eqb i fin_zero)) (fun i => _)
          @ sum_fin_point fin_zero).
  unfold root_ind, fin_eqb.
  destruct (dec (i = fin_zero)) as [p | p].
  - rewrite p. destruct (dec (IsRoot G fin_zero)) as [_ | nq]; [reflexivity |].
    elim nq. intros j l. rewrite path_nat_fin_zero in l.
    elim (not_lt_zero_r _ l).
  - destruct (dec (IsRoot G i)) as [q | _]; [| reflexivity].
    destruct (fin_trichotomy fin_zero i) as [[l | e] | g].
    + elim (q fin_zero l (c i fin_zero)).
    + elim (p e^).
    + rewrite path_nat_fin_zero in g. elim (not_lt_zero_r _ g).
Qed.

(** A tree on [m + 1] vertices has [m] edges. *)
Theorem tree_edges {m : nat} (G : SimpleGraph (S m)) (T : IsTree G)
  : edges G = m.
Proof.
  pose proof (forest_edges_components G (snd T)) as h.
  rewrite (components_connected G (fst T)), nat_add_comm in h.
  exact (path_nat_succ _ _ h).
Qed.

(** A connected graph on [m + 1] vertices with [m] edges is a tree. *)
Theorem istree_connected_edges {m : nat} (G : SimpleGraph (S m))
  (c : IsConnected G) (h : edges G = m) : IsTree G.
Proof.
  refine (c, isacyclic_edges_components G _).
  rewrite (components_connected G c), h, nat_add_comm. reflexivity.
Qed.

(** The path [0 - 1 - 2] is a tree. *)
Example istree_path3 : IsTree path3.
Proof.
  snapply istree_connected_edges; [| reflexivity].
  assert (z : forall x, Reach path3 x fin_zero).
  { intros [[[[] | []] | []] | []].
    - exact (reach_refl _ _).
    - exact (reach_edge (idpath : adj path3 (fsucc fin_zero) fin_zero = true)).
    - exact (reach_trans (j := fsucc fin_zero)
               (reach_edge (idpath : adj path3 fin_last (fsucc fin_zero) = true))
               (reach_edge (idpath : adj path3 (fsucc fin_zero) fin_zero = true))). }
  intros x y. exact (reach_trans (z x) (reach_symm (z y))).
Qed.

(** * 3. Spanning forests and spanning trees *)

(** A graph is acyclic, or has an edge whose ends stay joined without
    it. *)
Definition acyclic_or_cycle_edge {n : nat} (G : SimpleGraph n)
  : IsAcyclic G
    + {a : Fin n & {b : Fin n &
        ((adj G a b = true) * Reach (delete_edge G a b) a b)%type}}.
Proof.
  pose (P a b := adj G a b = true -> ~ Reach (delete_edge G a b) a b).
  assert (D : forall a, (forall b, P a b) + {b : Fin n & ~ P a b})
    by (intro a; exact (fin_forall_dec (P a) _)).
  destruct (fin_forall_dec (fun a => forall b, P a b)
              (fun a => match D a with
                        | inl x => inl x
                        | inr (b; nb) => inr (fun x => nb (x b))
                        end)) as [A | [a na]].
  - exact (inl A).
  - right. destruct (D a) as [x | [b nb]]; [elim (na x) |].
    exists a, b. unfold P in nb.
    destruct (dec (adj G a b = true)) as [e | ne];
      [| elim (nb (fun e => Empty_rec (ne e)))].
    destruct (dec (Reach (delete_edge G a b) a b)) as [r | nr];
      [| elim (nb (fun _ => nr))].
    exact (e, r).
Defined. (* data: the edge found *)

(** [T] is a spanning forest of [G]: an acyclic subgraph on the same
    vertices with the same reachability. *)
Definition IsSpanningForest {n : nat} (T G : SimpleGraph n) : Type
  := (IsSubgraph T G * IsAcyclic T * (forall x y, Reach T x y <-> Reach G x y))%type.

Lemma spanning_forest_k (k : nat)
  : forall {n : nat} (G : SimpleGraph n), edges G = k ->
    {T : SimpleGraph n & IsSpanningForest T G}.
Proof.
  induction k as [| k IH]; intros n G h.
  - exact (G; (issubgraph_refl G, isacyclic_edges_zero G h, fun x y => iff_reflexive _)).
  - destruct (acyclic_or_cycle_edge G) as [A | [a [b [e j]]]].
    + exact (G; (issubgraph_refl G, A, fun x y => iff_reflexive _)).
    + pose proof (path_nat_succ _ _ ((edges_delete_edge G a b e)^ @ h)) as h'.
      destruct (IH n _ h') as [T [[s A] r]].
      exists T. refine (issubgraph_trans s (issubgraph_delete_edge G a b), A, _).
      intros x y. refine (iff_compose (r x y) _).
      exact (iff_inverse (reach_delete_edge_joined G a b e j x y)).
Defined. (* data: the forest *)

(** Every finite simple graph has a spanning forest. *)
Theorem spanning_forest {n : nat} (G : SimpleGraph n)
  : {T : SimpleGraph n & IsSpanningForest T G}.
Proof.
  exact (spanning_forest_k _ G idpath).
Defined. (* data: the forest *)

(** Every connected finite simple graph has a spanning tree. *)
Theorem spanning_tree {n : nat} (G : SimpleGraph n) (c : IsConnected G)
  : {T : SimpleGraph n & (IsSubgraph T G * IsTree T)%type}.
Proof.
  destruct (spanning_forest G) as [T [[s A] r]].
  exact (T; (s, (fun x y => snd (r x y) (c x y), A))).
Defined. (* data: the tree *)
