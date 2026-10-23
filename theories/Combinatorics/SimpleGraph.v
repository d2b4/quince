(** Finite simple graphs and the handshake lemma. A simple graph on the
    kernel's [Fin n] is an adjacency map to [Bool], symmetric and
    irreflexive. The degree of a vertex counts its neighbours; the
    darts are the ordered adjacent pairs, the sum of the degrees; the
    edges are the adjacent pairs [i < j]. Each dart [(i, j)] is the
    edge [(i, j)] or the edge [(j, i)], one of them exactly, so the
    darts are twice the edges: the handshake lemma. A graph with no
    edges has no adjacent pairs, and otherwise an edge is found by
    search. Deleting an edge is in [GraphDelete].

    Original; the statements follow Mathlib's
    [Combinatorics.SimpleGraph.DegreeSum] ([sum_degrees_eq_twice_card_edges]),
    at the commit recorded
    in docs/sources/ledger/Mathlib.md. Mathlib counts the edges as a
    finite set of unordered pairs; here they are counted over the
    order of [Fin n].

    Contents:
    1. Simple graphs, degrees and edges
    2. The handshake lemma
    3. Graphs without edges, and finding an edge
    4. Subgraphs

    Layer: Combinatorics.
    Dependencies: ListSum, FiniteSum, FinSearch, Hierarchy Operations, Notations,
    Monoid; HoTT Basics, Types, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin
  Spaces.Finite.FinNat.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum FiniteSum FinSearch.

(** The natural numbers as the carrier of the sums; Numbers/Nat
    registers the same operations globally, one layer up. *)
#[local] Instance plus_nat_graph : Plus nat := nat_add.
#[local] Instance zero_nat_graph : Zero nat := O.
#[local] Instance iscommutativemonoid_nat_graph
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

(** * 1. Simple graphs, degrees and edges *)

(** Two vertices of [Fin n] are in order, equal or in the other
    order. *)
Definition fin_trichotomy {n : nat} (i j : Fin n)
  : (fin_to_nat i < fin_to_nat j) + (i = j) + (fin_to_nat j < fin_to_nat i).
Proof.
  destruct (nat_trichotomy (fin_to_nat i) (fin_to_nat j)) as [[l | p] | g].
  - exact (inl (inl l)).
  - left; right.
    refine ((path_fin_to_finnat_to_fin i)^ @ ap finnat_to_fin _
            @ path_fin_to_finnat_to_fin j).
    exact (path_sigma_hprop (fin_to_finnat i) (fin_to_finnat j) p).
  - exact (inr g).
Defined. (* data: the case, used to decide *)

Record SimpleGraph (n : nat) := Build_SimpleGraph {
  adj : Fin n -> Fin n -> Bool;
  adj_symm : forall i j, adj i j = adj j i;
  adj_irrefl : forall i, adj i i = false
}.

Arguments adj {n} _ _ _.
Arguments adj_symm {n} _ _ _.
Arguments adj_irrefl {n} _ _.

Definition bool_nat (b : Bool) : nat := if b then 1 else 0.

(** The number of neighbours of [i]. *)
Definition degree {n : nat} (G : SimpleGraph n) (i : Fin n) : nat
  := sum_fin n (fun j => bool_nat (adj G i j)).

(** The ordered adjacent pairs. *)
Definition darts {n : nat} (G : SimpleGraph n) : nat
  := sum_fin n (degree G).

(** [(i, j)] is an edge, counted once, when [i < j] and they are
    adjacent. *)
Definition edge_ind {n : nat} (G : SimpleGraph n) (i j : Fin n) : nat
  := if dec (fin_to_nat i < fin_to_nat j) then bool_nat (adj G i j) else 0.

Definition edges {n : nat} (G : SimpleGraph n) : nat
  := sum_fin n (fun i => sum_fin n (fun j => edge_ind G i j)).

(** The path [0 - 1 - 2] on three vertices. *)
Definition path3_adj (i j : Fin 3) : Bool
  := match fin_to_nat i, fin_to_nat j with
     | 0, 1 | 1, 0 | 1, 2 | 2, 1 => true
     | _, _ => false
     end.

Definition path3 : SimpleGraph 3.
Proof.
  snapply Build_SimpleGraph.
  - exact path3_adj.
  - intros [[[[] | []] | []] | []] [[[[] | []] | []] | []]; reflexivity.
  - intros [[[[] | []] | []] | []]; reflexivity.
Defined. (* data: the graph *)

Example degree_path3 : (degree path3 fin_zero, degree path3 (fsucc fin_zero),
  degree path3 fin_last) = (1, 2, 1) := idpath.

Example darts_path3 : darts path3 = 4 := idpath.

Example edges_path3 : edges path3 = 2 := idpath.

Example edge_ind_path3 : (edge_ind path3 fin_zero (fsucc fin_zero),
  edge_ind path3 (fsucc fin_zero) fin_zero) = (1, 0) := idpath.

(** * 2. The handshake lemma *)

(** A dart is an edge one way round or the other, not both. *)
Lemma bool_nat_adj_edge_ind {n : nat} (G : SimpleGraph n) (i j : Fin n)
  : bool_nat (adj G i j) = edge_ind G i j + edge_ind G j i.
Proof.
  unfold edge_ind.
  destruct (fin_trichotomy i j) as [[l | p] | g].
  - destruct (dec (fin_to_nat i < fin_to_nat j)) as [_ | nl]; [| elim (nl l)].
    destruct (dec (fin_to_nat j < fin_to_nat i)) as [l' | _];
      [elim (lt_irrefl _ (lt_trans l l')) |].
    exact (nat_add_zero_r _)^.
  - destruct p. rewrite (adj_irrefl G i). cbn. destruct (dec _); reflexivity.
  - destruct (dec (fin_to_nat i < fin_to_nat j)) as [l' | _];
      [elim (lt_irrefl _ (lt_trans g l')) |].
    destruct (dec (fin_to_nat j < fin_to_nat i)) as [_ | ng]; [| elim (ng g)].
    exact (ap bool_nat (adj_symm G i j)).
Qed.

Theorem handshake {n : nat} (G : SimpleGraph n)
  : darts G = edges G + edges G.
Proof.
  unfold darts, degree, edges.
  refine (sum_fin_ext n _ _ (fun i => sum_fin_ext n _ _
            (fun j => bool_nat_adj_edge_ind G i j)) @ _).
  refine (sum_fin_ext n _ _ (fun i => sum_fin_plus n _ _) @ _).
  refine (sum_fin_plus n _ _ @ _).
  exact (ap (plus _) (sum_fin_swap n n (fun j i => edge_ind G i j))).
Qed.

(** * 3. Graphs without edges, and finding an edge *)

(** A sum of natural numbers vanishes only when every term does. *)
Lemma sum_fin_nat_zero {n : nat} (f : Fin n -> nat) (h : sum_fin n f = 0)
  (k : Fin n) : f k = 0.
Proof.
  induction n as [| n IH].
  - destruct k.
  - destruct ((equiv_nat_add_zero _ _)^-1 h) as [h1 h2]. destruct k as [k | []].
    + exact (IH _ h1 k).
    + exact h2.
Qed.

(** With no edges, no two vertices are adjacent. *)
Lemma adj_edges_zero {n : nat} (G : SimpleGraph n) (h : edges G = 0)
  (i j : Fin n) : adj G i j = false.
Proof.
  pose proof (handshake G @ ap (fun m => m + m) h) as d.
  pose proof (sum_fin_nat_zero _ (sum_fin_nat_zero _ d i) j) as z.
  cbn in z. destruct (adj G i j); [exact (Empty_rec (neq_nat_zero_succ _ z^)) | reflexivity].
Qed.

(** An adjacent pair is found by search, or there is none. *)
Definition find_edge {n : nat} (G : SimpleGraph n)
  : {i : Fin n & {j : Fin n & adj G i j = true}}
    + (forall i j, adj G i j = false).
Proof.
  destruct (search_fin (fun i => {j : Fin n & adj G i j = true})
    (fun i => match search_fin (fun j => adj G i j = true) (fun j => _) with
              | inl s => inl s
              | inr z => inr (fun s => z s.1 s.2)
              end)) as [[i [j e]] | z].
  - exact (inl (i; (j; e))).
  - right. intros i j. pose proof ((fun e => z i (j; e)) : adj G i j = true -> Empty) as c.
    destruct (adj G i j); [elim (c idpath) | reflexivity].
Defined. (* data: the edge found *)

(** A graph with an edge has an adjacent pair. *)
Definition edge_of_edges_succ {n : nat} (G : SimpleGraph n) {k : nat}
  (h : edges G = S k) : {i : Fin n & {j : Fin n & adj G i j = true}}.
Proof.
  destruct (find_edge G) as [s | z]; [exact s |].
  assert (h0 : edges G = 0).
  { unfold edges. refine (sum_fin_ext n _ _ (fun i => _) @ sum_fin_zero n).
    refine (sum_fin_ext n _ _ (fun j => _) @ sum_fin_zero n).
    unfold edge_ind. rewrite (z i j). destruct (dec _); reflexivity. }
  exact (Empty_rec (neq_nat_zero_succ _ (h0^ @ h))).
Defined. (* data: the edge found *)

Example find_edge_path3 : match find_edge path3 with
  | inl s => (fin_to_nat s.1, fin_to_nat s.2.1) | inr _ => (0, 0) end = (0, 1)
  := idpath.

(** * 4. Subgraphs *)

(** [H] is a subgraph of [G] on the same vertices when every edge of
    [H] is an edge of [G]. *)
Definition IsSubgraph {n : nat} (H G : SimpleGraph n) : Type
  := forall i j, adj H i j = true -> adj G i j = true.

Definition issubgraph_refl {n : nat} (G : SimpleGraph n) : IsSubgraph G G
  := fun _ _ e => e.

Definition issubgraph_trans {n : nat} {K H G : SimpleGraph n}
  (s : IsSubgraph K H) (t : IsSubgraph H G) : IsSubgraph K G
  := fun i j e => t i j (s i j e).
