(** Walks in a finite simple graph, as a start vertex and the list of
    the vertices after it. A walk crosses the pair [{i, j}] some number
    of times, in either direction; summed over [j], that is the walk's
    degree at [i]. Each step adds one to the degree at both of its
    ends, so the degree at [x] of a walk from [u] to [v] is odd exactly
    when [x] is one of [u] and [v] and they differ. Splitting and
    splicing walks is in [GraphWalkSplice].

    Original; the statements follow Mathlib's
    [Combinatorics.SimpleGraph.Trails] ([IsTrail.even_countP_edges_iff]),
    at the commit recorded in docs/sources/ledger/Mathlib.md. Mathlib's
    walks are an inductive family over [Adj]; here a walk is a list,
    and being a walk of [G] is a predicate on it.

    Contents:
    1. Parity
    2. Walks and their crossings
    3. The degree of a walk

    Layer: Combinatorics.
    Dependencies: SimpleGraph, GraphDelete, ListSum,
    FiniteSum, Hierarchy Operations, Notations, Monoid; HoTT Basics,
    Types, Spaces.Nat, Spaces.Finite, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin
  Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum FiniteSum SimpleGraph
  GraphDelete.

(** The natural numbers as the carrier of the sums, as in
    [SimpleGraph]; Numbers/Nat registers them globally, one layer up. *)
#[local] Instance plus_nat_graph_walks : Plus nat := nat_add.
#[local] Instance zero_nat_graph_walks : Zero nat := O.
#[local] Instance iscommutativemonoid_nat_graph_walks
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

(** * 1. Parity *)

Fixpoint oddb (m : nat) : Bool
  := match m with O => false | S m => negb (oddb m) end.

Example oddb_values : (oddb 0, oddb 3, oddb 4) = (false, true, false)
  := idpath.

Lemma oddb_plus (a b : nat) : oddb (a + b) = xorb (oddb a) (oddb b).
Proof.
  induction a as [| a IH]; [reflexivity |].
  change (negb (oddb (a + b)) = xorb (negb (oddb a)) (oddb b)).
  rewrite IH. destruct (oddb a), (oddb b); reflexivity.
Qed.

Lemma oddb_bool_nat (b : Bool) : oddb (bool_nat b) = b.
Proof. destruct b; reflexivity. Qed.

(** * 2. Walks and their crossings *)

(** The last vertex of the walk from [u] through [l]. *)
Fixpoint walk_end {n : nat} (u : Fin n) (l : list (Fin n)) : Fin n
  := match l with nil => u | b :: l => walk_end b l end.

(** Each step of the walk is an edge of [G]. *)
Fixpoint IsWalk {n : nat} (G : SimpleGraph n) (u : Fin n) (l : list (Fin n))
  : Type
  := match l with nil => Unit | b :: l => (adj G u b = true) * IsWalk G b l end.

(** The number of steps of the walk between [i] and [j], in either
    direction. *)
Fixpoint crossings {n : nat} (u : Fin n) (l : list (Fin n)) (i j : Fin n)
  : nat
  := match l with
     | nil => 0
     | b :: l => bool_nat (is_pair u b i j) + crossings b l i j
     end.

Example iswalk_path3
  : IsWalk path3 fin_zero (fsucc fin_zero :: fin_last :: nil) := (idpath, (idpath, tt)).

Example crossings_path3
  : (walk_end (n := 3) fin_zero (fsucc fin_zero :: fin_zero :: fsucc fin_zero :: nil),
     crossings (n := 3) fin_zero (fsucc fin_zero :: fin_zero :: fsucc fin_zero :: nil)
       (fsucc fin_zero) fin_zero)
    = (fsucc fin_zero, 3)
  := idpath.

Lemma fin_eqb_refl {n : nat} (x : Fin n) : fin_eqb x x = true.
Proof.
  unfold fin_eqb. destruct (dec (x = x)) as [_ | ne]; [reflexivity |].
  elim (ne idpath).
Qed.

Lemma crossings_symm {n : nat} (u : Fin n) (l : list (Fin n)) (i j : Fin n)
  : crossings u l i j = crossings u l j i.
Proof.
  revert u; induction l as [| b l IH]; intro u; [reflexivity |].
  cbn. rewrite (is_pair_symm u b i j), IH. reflexivity.
Qed.

Lemma walk_end_app {n : nat} (u : Fin n) (l1 l2 : list (Fin n))
  : walk_end u (l1 ++ l2) = walk_end (walk_end u l1) l2.
Proof.
  revert u; induction l1 as [| b l1 IH]; intro u; [reflexivity |].
  exact (IH b).
Qed.

Lemma crossings_app {n : nat} (u : Fin n) (l1 l2 : list (Fin n)) (i j : Fin n)
  : crossings u (l1 ++ l2) i j
    = crossings u l1 i j + crossings (walk_end u l1) l2 i j.
Proof.
  revert u; induction l1 as [| b l1 IH]; intro u; [reflexivity |].
  cbn. rewrite IH. exact (nat_add_assoc _ _ _).
Qed.

(** * 3. The degree of a walk *)

(** The number of steps of the walk at [x], a step from [x] to [x]
    counting once. *)
Definition walk_degree {n : nat} (u : Fin n) (l : list (Fin n)) (x : Fin n)
  : nat
  := sum_fin n (fun j => crossings u l x j).

Example walk_degree_path3
  : walk_degree (n := 3) fin_zero (fsucc fin_zero :: fin_last :: nil) (fsucc fin_zero)
    = 2
  := idpath.

(** A step between distinct vertices has each of them as an end. *)
Lemma bool_nat_is_pair {n : nat} {a b : Fin n} (d : a <> b) (i j : Fin n)
  : bool_nat (is_pair a b i j)
    = bool_nat (andb (fin_eqb i a) (fin_eqb j b))
      + bool_nat (andb (fin_eqb i b) (fin_eqb j a)).
Proof.
  unfold is_pair, fin_eqb.
  destruct (dec (i = a)) as [p | p], (dec (j = b)) as [q | q],
    (dec (i = b)) as [p' | p'], (dec (j = a)) as [q' | q']; try reflexivity.
  elim (d (p^ @ p')).
Qed.

Lemma walk_degree_cons {n : nat} (u b : Fin n) (l : list (Fin n))
  (d : u <> b) (x : Fin n)
  : walk_degree u (b :: l) x
    = (bool_nat (fin_eqb x u) + bool_nat (fin_eqb x b)) + walk_degree b l x.
Proof.
  unfold walk_degree; cbn.
  refine (sum_fin_plus n _ _ @ _). apply (ap (fun m => m + _)).
  refine (sum_fin_ext n _ _ (bool_nat_is_pair d x) @ _).
  refine (sum_fin_plus n _ _ @ _).
  exact (ap011 nat_add (sum_fin_pair x u b) (sum_fin_pair x b u)).
Qed.

(** The degree at [x] of a walk from [u] to [v] is odd exactly when
    [x] is one of [u] and [v] and they differ. *)
Theorem oddb_walk_degree {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) (w : IsWalk G u l) (x : Fin n)
  : oddb (walk_degree u l x)
    = xorb (fin_eqb x u) (fin_eqb x (walk_end u l)).
Proof.
  revert u w; induction l as [| b l IH]; intros u w.
  - unfold walk_degree; cbn. rewrite (sum_fin_zero n).
    destruct (fin_eqb x u); reflexivity.
  - destruct w as [e w].
    rewrite (walk_degree_cons u b l (adj_neq G e) x), !oddb_plus, (IH b w).
    rewrite !oddb_bool_nat. cbn.
    destruct (fin_eqb x u), (fin_eqb x b), (fin_eqb x (walk_end b l));
      reflexivity.
Qed.
