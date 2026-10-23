(** Trails and Eulerian walks in a finite simple graph. A walk is a
    trail of [G] when it crosses each pair at most as often as [G] has
    an edge there, so at most once and only along edges; it is
    Eulerian when it crosses every edge of [G] exactly once and nothing
    else. The edges a trail leaves unused form a graph, its remainder;
    the degrees and darts of [G] are those of the remainder plus those
    of the trail. A closed trail of the remainder at a vertex where the
    trail passes can be spliced into the trail: the result is a trail
    of [G] with the same ends, whose remainder is the remainder of the
    remainder, with fewer darts.

    Original; the statements follow Mathlib's
    [Combinatorics.SimpleGraph.Trails] ([IsTrail], [IsEulerian]), at the
    commit recorded in docs/sources/ledger/Mathlib.md, and
    agda-unimath's [graph-theory.eulerian-circuits-undirected-graphs],
    at the commit recorded in docs/sources/ledger/agda-unimath.md,
    whose circuits cover every edge exactly once.

    Contents:
    1. Trails and Eulerian walks
    2. The remainder of a trail
    3. Splicing a closed trail into a trail

    Layer: Combinatorics.
    Dependencies: GraphWalks, GraphWalkSplice, SimpleGraph, GraphDelete,
    ListSum, FiniteSum, Hierarchy Operations, Notations, Monoid; HoTT
    Basics, Types, Spaces.Nat, Spaces.Finite, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin
  Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum FiniteSum SimpleGraph
  GraphDelete GraphWalks GraphWalkSplice.

(** The natural numbers as the carrier of the sums, as in
    [SimpleGraph]; Numbers/Nat registers them globally, one layer up. *)
#[local] Instance plus_nat_graph_trails : Plus nat := nat_add.
#[local] Instance zero_nat_graph_trails : Zero nat := O.
#[local] Instance iscommutativemonoid_nat_graph_trails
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

(** * 1. Trails and Eulerian walks *)

Definition IsTrail {n : nat} (G : SimpleGraph n) (u : Fin n) (l : list (Fin n))
  : Type
  := forall i j, crossings u l i j <= bool_nat (adj G i j).

Definition IsEulerian {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) : Type
  := forall i j, crossings u l i j = bool_nat (adj G i j).

Example iseulerian_path3
  : IsEulerian path3 fin_zero (fsucc fin_zero :: fin_last :: nil).
Proof. intros [[[[] | []] | []] | []] [[[[] | []] | []] | []]; reflexivity. Qed.

Example istrail_path3 : IsTrail path3 fin_zero (fsucc fin_zero :: nil).
Proof. intros [[[[] | []] | []] | []] [[[[] | []] | []] | []]; exact _. Qed.

Definition istrail_nil {n : nat} (G : SimpleGraph n) (u : Fin n)
  : IsTrail G u nil
  := fun i j => leq_zero_l _.

Definition istrail_eulerian {n : nat} {G : SimpleGraph n} {u : Fin n}
  {l : list (Fin n)} (e : IsEulerian G u l) : IsTrail G u l
  := fun i j => transport (fun m => crossings u l i j <= m) (e i j) (leq_refl _).

Lemma is_pair_self {n : nat} (u b : Fin n) : is_pair u b u b = true.
Proof. unfold is_pair. rewrite !fin_eqb_refl. reflexivity. Qed.

(** A trail is a walk. *)
Lemma iswalk_istrail {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) (t : IsTrail G u l) : IsWalk G u l.
Proof.
  revert u t; induction l as [| b l IH]; intros u t; [exact tt |].
  split.
  - pose proof (t u b) as h; cbn in h; rewrite is_pair_self in h.
    destruct (adj G u b); [reflexivity |].
    elim (not_lt_zero_r _ h).
  - apply IH. intros i j. exact (leq_trans (leq_add_l _ _) (t i j)).
Qed.

(** A trail of [G] with the edge [(u, w)] deleted, preceded by that
    edge, is a trail of [G]. *)
Lemma istrail_cons {n : nat} (G : SimpleGraph n) (u w : Fin n)
  (l : list (Fin n)) (e : adj G u w = true)
  (t : IsTrail (delete_edge G u w) w l) : IsTrail G u (w :: l).
Proof.
  intros i j. cbn.
  rewrite (bool_nat_adj_delete G u w e i j), (bool_nat_is_pair (adj_neq G e) i j).
  rewrite (nat_add_comm (bool_nat (adj (delete_edge G u w) i j))).
  exact (nat_add_l_monotone _ (t i j)).
Qed.

(** * 2. The remainder of a trail *)

Definition nat_zerob (m : nat) : Bool := match m with O => true | S _ => false end.

(** The edges of [G] the walk does not cross. *)
Definition trail_remainder {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) : SimpleGraph n.
Proof.
  snapply Build_SimpleGraph.
  - exact (fun i j => andb (adj G i j) (nat_zerob (crossings u l i j))).
  - intros i j. exact (ap011 andb (adj_symm G i j) (ap nat_zerob (crossings_symm u l i j))).
  - intro i. cbn. rewrite (adj_irrefl G i). reflexivity.
Defined. (* data: the graph *)

Example nat_zerob_values : (nat_zerob 0, nat_zerob 2) = (true, false) := idpath.

Example edges_remainder_path3
  : edges (trail_remainder path3 fin_zero (fsucc fin_zero :: nil)) = 1 := idpath.

Lemma bool_nat_adj_remainder {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) (t : IsTrail G u l) (i j : Fin n)
  : bool_nat (adj G i j)
    = bool_nat (adj (trail_remainder G u l) i j) + crossings u l i j.
Proof.
  pose proof (t i j) as h. cbn.
  destruct (crossings u l i j) as [| [| m]].
  - destruct (adj G i j); reflexivity.
  - destruct (adj G i j); [reflexivity | elim (not_lt_zero_r _ h)].
  - destruct (adj G i j); cbn in h.
    + elim (not_lt_zero_r _ (leq_pred' h)).
    + elim (not_lt_zero_r _ h).
Qed.

Lemma degree_remainder {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) (t : IsTrail G u l) (x : Fin n)
  : degree G x = degree (trail_remainder G u l) x + walk_degree u l x.
Proof.
  unfold degree, walk_degree.
  exact (sum_fin_ext n _ _ (bool_nat_adj_remainder G u l t x) @ sum_fin_plus n _ _).
Qed.

Lemma darts_remainder {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) (t : IsTrail G u l)
  : darts G = darts (trail_remainder G u l) + sum_fin n (walk_degree u l).
Proof.
  unfold darts.
  exact (sum_fin_ext n _ _ (degree_remainder G u l t) @ sum_fin_plus n _ _).
Qed.

(** The remainder of a trail from [u] to [v] has the parity of [G] at
    every vertex but [u] and [v] when they differ. *)
Lemma oddb_degree_remainder {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) (t : IsTrail G u l) (x : Fin n)
  : oddb (degree (trail_remainder G u l) x)
    = xorb (oddb (degree G x)) (xorb (fin_eqb x u) (fin_eqb x (walk_end u l))).
Proof.
  rewrite (degree_remainder G u l t x), oddb_plus.
  rewrite (oddb_walk_degree G u l (iswalk_istrail G u l t) x).
  destruct (oddb (degree (trail_remainder G u l) x)), (fin_eqb x u),
    (fin_eqb x (walk_end u l)); reflexivity.
Qed.

(** A trail leaving no darts is Eulerian. *)
Lemma iseulerian_darts_remainder {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) (t : IsTrail G u l) (h : darts (trail_remainder G u l) = 0)
  : IsEulerian G u l.
Proof.
  intros i j. rewrite (bool_nat_adj_remainder G u l t i j).
  rewrite (sum_fin_nat_zero _ (sum_fin_nat_zero _ h i) j). reflexivity.
Qed.

(** * 3. Splicing a closed trail into a trail *)

Lemma nat_zerob_plus (a b : nat)
  : nat_zerob (a + b) = andb (nat_zerob a) (nat_zerob b).
Proof. destruct a; reflexivity. Qed.

Section Splice.
  Context {n : nat} (G : SimpleGraph n) (u x : Fin n) (l1 l2 c : list (Fin n))
    (t : IsTrail G u (l1 ++ l2)) (p : walk_end u l1 = x)
    (tc : IsTrail (trail_remainder G u (l1 ++ l2)) x c) (q : walk_end x c = x).

  Lemma istrail_splice : IsTrail G u (l1 ++ (c ++ l2)).
  Proof.
    intros i j. rewrite (snd (splice_walk u x l1 l2 c p q) i j).
    rewrite (bool_nat_adj_remainder G u _ t i j), nat_add_comm.
    exact (nat_add_r_monotone _ (tc i j)).
  Qed.

  Lemma adj_remainder_splice (i j : Fin n)
    : adj (trail_remainder G u (l1 ++ (c ++ l2))) i j
      = adj (trail_remainder (trail_remainder G u (l1 ++ l2)) x c) i j.
  Proof.
    cbn. rewrite (snd (splice_walk u x l1 l2 c p q) i j), nat_zerob_plus.
    destruct (adj G i j), (nat_zerob (crossings u (l1 ++ l2) i j)); reflexivity.
  Qed.

  Lemma darts_remainder_splice
    : darts (trail_remainder G u (l1 ++ (c ++ l2)))
      = darts (trail_remainder (trail_remainder G u (l1 ++ l2)) x c).
  Proof.
    unfold darts, degree. apply sum_fin_ext; intro i. apply sum_fin_ext; intro j.
    exact (ap bool_nat (adj_remainder_splice i j)).
  Qed.
End Splice.

(** A closed trail that takes a step leaves fewer darts. *)
Lemma darts_remainder_lt {n : nat} (G : SimpleGraph n) (x w : Fin n)
  (c : list (Fin n)) (t : IsTrail G x (w :: c))
  : darts (trail_remainder G x (w :: c)) < darts G.
Proof.
  rewrite (darts_remainder G x _ t).
  assert (h : sum_fin n (walk_degree x (w :: c)) <> 0).
  { intro z. pose proof (sum_fin_nat_zero _ (sum_fin_nat_zero _ z x) w) as y.
    cbn in y. rewrite is_pair_self in y. exact (neq_nat_zero_succ _ y^). }
  revert h; generalize (sum_fin n (walk_degree x (w :: c))).
  intros [| s] h; [elim (h idpath) |].
  rewrite nat_add_succ_r. exact (leq_succ (leq_add_r _ _)).
Qed.
