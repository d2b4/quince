(** Reachability in a finite simple graph. [j] is reachable from [i]
    when there is merely a walk from [i] to [j] along the edges, a path
    of [GraphPaths] in the adjacency; reachability is an equivalence
    relation, and a subgraph reaches less. Deleting an edge [(a, b)]
    leaves the walks that avoid it, so [y] is reachable from [x] in [G]
    exactly when it is in the graph without the edge, or [x] reaches
    one end and the other end reaches [y]. With no edges a vertex
    reaches only itself; so by induction on the number of edges,
    reachability is decidable.

    Original; the statements follow Mathlib's
    [Combinatorics.SimpleGraph.Connectivity.Connected] ([Reachable],
    [reachable_deleteEdges_iff_exists_walk],
    [Reachable.reachable_deleteEdges_of_not_isBridge]), at the commit
    recorded in docs/sources/ledger/Mathlib.md. Mathlib's lemma for
    deleting an edge keeps the walks avoiding it; the split here through
    the ends of the edge, and decidability by induction on the edges,
    are original.

    Contents:
    1. Reachability
    2. Reachability after deleting an edge
    3. Reachability is decidable

    Layer: Combinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Combinatorics Require Import GraphPaths SimpleGraph GraphDelete.

(** * 1. Reachability *)

Definition GEdge {n : nat} (G : SimpleGraph n) (i j : Fin n) : Type
  := adj G i j = true.

Definition issymmetric_gedge {n : nat} (G : SimpleGraph n)
  : IsSymmetric (GEdge G)
  := fun u v => equiv_concat_l (adj_symm G v u) true.

Definition Reach {n : nat} (G : SimpleGraph n) (i j : Fin n) : Type
  := merely (gpaths (GEdge G) i j).

Definition reach_refl {n : nat} (G : SimpleGraph n) (i : Fin n) : Reach G i i
  := tr (gnil i).

Definition reach_edge {n : nat} {G : SimpleGraph n} {i j : Fin n}
  (e : adj G i j = true) : Reach G i j
  := tr (gcons e (gnil j)).

Definition reach_trans {n : nat} {G : SimpleGraph n} {i j k : Fin n}
  (r : Reach G i j) (s : Reach G j k) : Reach G i k.
Proof.
  strip_truncations. exact (tr (gconcat r s)).
Defined. (* data: a mere walk, built from the two *)

Definition reach_symm {n : nat} {G : SimpleGraph n} {i j : Fin n}
  (r : Reach G i j) : Reach G j i.
Proof.
  strip_truncations. exact (tr (greverse (issymmetric_gedge G) r)).
Defined. (* data: the reversed walk *)

(** A walk in a subgraph is a walk in the graph. *)
Definition reach_mono {n : nat} {H G : SimpleGraph n} (s : IsSubgraph H G)
  {i j : Fin n} (r : Reach H i j) : Reach G i j.
Proof.
  strip_truncations. apply tr.
  exact (gfoldr (B := fun u => gpaths (GEdge G) u j)
           (fun u v e acc => gcons (s u v e) acc) (gnil j) r).
Defined. (* data: the walk carried over *)

(** In the path [0 - 1 - 2], [2] is reachable from [0]. *)
Example reach_path3 : Reach path3 fin_zero fin_last
  := reach_trans (j := fsucc fin_zero)
       (reach_edge (idpath : adj path3 fin_zero (fsucc fin_zero) = true))
       (reach_edge (idpath : adj path3 (fsucc fin_zero) fin_last = true)).

(** * 2. Reachability after deleting an edge *)

(** A pair recognised by [is_pair] is one of the two orders. *)
Lemma is_pair_true {n : nat} (u v i j : Fin n) (h : is_pair u v i j = true)
  : ((i = u) * (j = v)) + ((i = v) * (j = u)).
Proof.
  unfold is_pair, fin_eqb in h.
  destruct (dec (i = u)) as [p | p], (dec (j = v)) as [q | q];
    [exact (inl (p, q)) | | |];
    destruct (dec (i = v)) as [p' | p'], (dec (j = u)) as [q' | q'];
    first [exact (inr (p', q')) | elim (false_ne_true h)].
Qed.

(** An edge of [G] missing from [G] with [(u, v)] deleted is [(u, v)]
    or [(v, u)]. *)
Lemma adj_delete_false {n : nat} (G : SimpleGraph n) (u v i j : Fin n)
  (e : adj G i j = true) (d : adj (delete_edge G u v) i j = false)
  : ((i = u) * (j = v)) + ((i = v) * (j = u)).
Proof.
  apply is_pair_true. cbn in d; unfold delete_adj in d. rewrite e in d.
  destruct (is_pair u v i j); [reflexivity | elim (false_ne_true d^)].
Qed.

(** Reaching [y] from [x] in [H], or in [H] with the edge [(a, b)]
    added, crossing it once. *)
Definition ReachVia {n : nat} (H : SimpleGraph n) (a b x y : Fin n) : Type
  := Reach H x y + (Reach H x a * Reach H b y) + (Reach H x b * Reach H a y).

(** The crossing may go either way. *)
Definition reachvia_swap {n : nat} {H : SimpleGraph n} {a b x y : Fin n}
  (r : ReachVia H a b x y) : ReachVia H b a x y
  := match r with
     | inl (inl r) => inl (inl r)
     | inl (inr r) => inr r
     | inr r => inl (inr r)
     end.

Section DeleteEdge.

Context {n : nat} (G : SimpleGraph n) (a b : Fin n).

Local Notation G' := (delete_edge G a b).

Lemma reachvia_refl (y : Fin n) : ReachVia G' a b y y.
Proof.
  exact (inl (inl (reach_refl _ y))).
Qed.

Lemma reachvia_cons {x x' y : Fin n} (e : adj G x x' = true)
  (r : ReachVia G' a b x' y) : ReachVia G' a b x y.
Proof.
  assert (dd : (adj G' x x' = true) + (adj G' x x' = false))
    by (destruct (adj G' x x'); [left | right]; reflexivity).
  destruct dd as [d | d].
  - pose proof (reach_edge d) as t.
    destruct r as [[r | [r1 r2]] | [r1 r2]].
    + exact (inl (inl (reach_trans t r))).
    + exact (inl (inr (reach_trans t r1, r2))).
    + exact (inr (reach_trans t r1, r2)).
  - destruct (adj_delete_false G a b x x' e d) as [[p q] | [p q]];
      rewrite p; rewrite q in r.
    + destruct r as [[r | [r1 r2]] | [r1 r2]].
      * exact (inl (inr (reach_refl _ a, r))).
      * exact (inl (inl (reach_trans (reach_symm r1) r2))).
      * exact (inl (inl r2)).
    + destruct r as [[r | [r1 r2]] | [r1 r2]].
      * exact (inr (reach_refl _ b, r)).
      * exact (inl (inl r2)).
      * exact (inl (inl (reach_trans (reach_symm r1) r2))).
Qed.

(** The walks of [G] that avoid [(a, b)] are the walks of [G'], and the
    walks that cross it once join a walk to one end with a walk from the
    other. *)
Theorem reach_delete_edge (e : adj G a b = true) (x y : Fin n)
  : Reach G x y <-> merely (ReachVia G' a b x y).
Proof.
  split.
  - intro r. strip_truncations. apply tr.
    revert x r. apply (gpaths_ind (fun u _ => ReachVia G' a b u y)).
    + apply reachvia_refl.
    + intros u v d _ r. exact (reachvia_cons d r).
  - intro r. strip_truncations.
    pose proof (issubgraph_delete_edge G a b) as s.
    destruct r as [[r | [r1 r2]] | [r1 r2]].
    + exact (reach_mono s r).
    + exact (reach_trans (reach_mono s r1)
               (reach_trans (reach_edge e) (reach_mono s r2))).
    + exact (reach_trans (reach_mono s r1)
               (reach_trans (reach_edge (adj_symm G b a @ e)) (reach_mono s r2))).
Qed.

(** When the ends of [(a, b)] are joined without it, deleting it changes
    no reachability. *)
Corollary reach_delete_edge_joined (e : adj G a b = true)
  (j : Reach G' a b) (x y : Fin n)
  : Reach G x y <-> Reach G' x y.
Proof.
  split.
  - intro r. refine (Trunc_rec _ (fst (reach_delete_edge e x y) r)).
    intro r'. destruct r' as [[r' | [r1 r2]] | [r1 r2]].
    + exact r'.
    + exact (reach_trans r1 (reach_trans j r2)).
    + exact (reach_trans r1 (reach_trans (reach_symm j) r2)).
  - exact (reach_mono (issubgraph_delete_edge G a b)).
Qed.

End DeleteEdge.

(** * 3. Reachability is decidable *)

(** Without edges, a vertex reaches only itself. *)
Lemma reach_edges_zero {n : nat} (G : SimpleGraph n) (h : edges G = 0%nat)
  (x y : Fin n) : Reach G x y -> x = y.
Proof.
  intro r. strip_truncations.
  revert x r. apply (gpaths_ind (fun u _ => u = y)).
  - reflexivity.
  - intros u v d. unfold GEdge in d. rewrite (adj_edges_zero G h u v) in d.
    elim (false_ne_true d).
Qed.

Lemma decidable_reach_edges (k : nat)
  : forall {n : nat} (G : SimpleGraph n), edges G = k ->
    forall x y, Decidable (Reach G x y).
Proof.
  induction k as [| k IH]; intros n G h x y.
  - refine (decidable_iff (A := x = y) _ _).
    split; [intros []; exact (reach_refl G x) | exact (reach_edges_zero G h x y)].
  - destruct (edge_of_edges_succ G h) as [a [b e]].
    pose proof (path_nat_succ _ _ ((edges_delete_edge G a b e)^ @ h)) as h'.
    pose proof (IH n _ h') as D.
    (* the decision for [ReachVia] is found from [D] by instance search *)
    exact (decidable_iff (iff_inverse (reach_delete_edge G a b e x y)) _).
Qed.

Instance decidable_reach {n : nat} (G : SimpleGraph n) (x y : Fin n)
  : Decidable (Reach G x y)
  := decidable_reach_edges (edges G) G idpath x y.
