(** Euler's theorem: a finite simple graph has an Eulerian walk from
    [u] to [v] exactly when its degrees are odd at [u] and [v], if they
    differ, and even elsewhere, and every vertex with a neighbour is
    reached from [u]. So it has an Eulerian circuit at [u] exactly when
    every degree is even and every vertex with a neighbour is reached.

    The proof is Hierholzer's. With those parities a trail from [u]
    that keeps taking unused edges can only stop at [v], so a trail
    from [u] to [v] exists, by induction on the edges; its remainder
    has even degrees. While the remainder has an edge, a walk from [u]
    to it leaves the trail at some vertex [x] along an unused edge, so
    the remainder has a closed trail at [x], which is spliced into the
    trail; the darts of the remainder fall each time.

    Original. Mathlib's [Combinatorics.SimpleGraph.Trails], at the
    commit recorded in docs/sources/ledger/Mathlib.md, proves the
    necessary conditions ([EulerParity] here) and leaves this converse
    as a TODO; the statements follow it.

    The trail from [u] to [v] and the closed trails are in [EulerTrail].

    Contents:
    1. Where the remainder meets the trail
    2. Euler's theorem
    3. An example: the bowtie

    Layer: Combinatorics.
    Dependencies: EulerTrail, EulerParity, GraphTrails, GraphWalkSplice, GraphWalks,
    GraphReach, GraphDelete, GraphPaths, SimpleGraph, FinSearch,
    ListSum, FiniteSum, Hierarchy Operations, Notations, Monoid; HoTT
    Basics, Types, Truncations, Spaces.Nat, Spaces.Finite, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Finite.Fin Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum FiniteSum FinSearch
  GraphPaths SimpleGraph GraphDelete GraphReach GraphWalks GraphWalkSplice
  GraphTrails EulerParity EulerTrail.

(** The natural numbers as the carrier of the sums, as in
    [SimpleGraph]; Numbers/Nat registers them globally, one layer up. *)
#[local] Instance plus_nat_eulerian : Plus nat := nat_add.
#[local] Instance zero_nat_eulerian : Zero nat := O.
#[local] Instance iscommutativemonoid_nat_eulerian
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

(** * 1. Where the remainder meets the trail *)

(** Every vertex with a neighbour is reached from [u]. *)
Definition EdgesReach {n : nat} (G : SimpleGraph n) (u : Fin n) : Type
  := forall x, degree G x <> 0 -> Reach G u x.

Example edgesreach_path3 : EdgesReach path3 fin_zero.
Proof.
  intros [[[[] | []] | []] | []] _.
  - exact (reach_refl _ _).
  - exact (reach_edge (G := path3) (i := fin_zero) (j := fsucc fin_zero) idpath).
  - exact reach_path3.
Qed.

(** A walk of [G] from a vertex on the trail to a vertex with an
    unused edge leaves the trail along an unused edge, so some vertex
    on the trail has an unused edge. *)
Definition meet_remainder {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) (a : Fin n) (d : degree (trail_remainder G u l) a <> 0)
  (r : Reach G u a)
  : {x : Fin n
      & ((on_walk u l x = true) * (degree (trail_remainder G u l) x <> 0))%type}.
Proof.
  destruct (search_fin (fun x => ((on_walk u l x = true)
                                  * (degree (trail_remainder G u l) x <> 0))%type)
              (fun x => _)) as [s | z]; [exact s | apply Empty_rec].
  strip_truncations.
  refine (gpaths_ind (fun y _ => on_walk u l y = true -> Empty) _ _ r
            (on_walk_start u l)).
  - intro h. exact (z a (h, d)).
  - intros y y' e p IHp h.
    pose proof (crossings_on_walk u l y y') as cw.
    destruct (on_walk u l y'); [exact (IHp idpath) |].
    assert (c0 : crossings u l y y' = 0).
    { destruct (crossings u l y y') as [| m]; [reflexivity |].
      elim (false_ne_true (cw (fun q => neq_nat_zero_succ _ q^))). }
    apply (z y). refine (h, degree_neq_zero _ (y := y') _).
    cbn. rewrite c0. exact (ap (fun b => andb b true) e).
Defined. (* data: the vertex found *)

(** * 2. Euler's theorem *)

(** A vertex of non-zero degree, found by search when there are
    darts. *)
Definition vertex_of_darts {n : nat} (G : SimpleGraph n) (h : darts G <> 0)
  : {a : Fin n & degree G a <> 0}.
Proof.
  destruct (search_fin (fun a => degree G a <> 0) (fun a => _)) as [s | z];
    [exact s |].
  elim h. refine (sum_fin_ext n _ _ _ @ sum_fin_zero n).
  intro a. destruct (dec (degree G a = 0)) as [p | p]; [exact p | elim (z a p)].
Defined. (* data: the vertex found *)

(** Splicing closed trails of the remainder into a trail with an even
    remainder until no dart is left. *)
Definition eulerian_of_trail {n : nat} (G : SimpleGraph n) (u : Fin n)
  (c : EdgesReach G u) (k : nat)
  : forall l, IsTrail G u l
    -> (forall x, oddb (degree (trail_remainder G u l) x) = false)
    -> darts (trail_remainder G u l) <= k
    -> {l' : list (Fin n) & (IsEulerian G u l' * (walk_end u l' = walk_end u l))%type}.
Proof.
  induction k as [| k IH]; intros l t ev h;
    (destruct (dec (darts (trail_remainder G u l) = 0)) as [z | nz];
     [exact (l; (iseulerian_darts_remainder G u l t z, idpath)) |]).
  - elim (nz (path_zero_leq_zero_r _ h)).
  - destruct (vertex_of_darts _ nz) as [a da].
    assert (dG : degree G a <> 0).
    { rewrite (degree_remainder G u l t a).
      destruct (degree (trail_remainder G u l) a) as [| m]; [elim (da idpath) |].
      exact (fun q => neq_nat_zero_succ _ q^). }
    destruct (meet_remainder G u l a da (c a dG)) as [x [hx dx]].
    destruct (closed_trail _ ev x dx) as [w [c' [tc qc]]].
    destruct (split_walk u l x hx) as [l1 [l2 [q p]]].
    destruct q^.
    pose proof (istrail_splice G u x l1 l2 (w :: c') t p tc qc) as t'.
    refine (let r := IH (l1 ++ ((w :: c') ++ l2)) t' _ _ in
            (r.1; (fst r.2, snd r.2 @ fst (splice_walk u x l1 l2 (w :: c') p qc)))).
    + intro y.
      refine (ap oddb (sum_fin_ext n _ _ (fun j => ap bool_nat
                 (adj_remainder_splice G u x l1 l2 (w :: c') p qc y j))) @ _).
      refine (oddb_degree_remainder _ x (w :: c') tc y @ _).
      change (walk_end x (w :: c')) with (walk_end w c'). rewrite qc, ev, xorb_self.
      reflexivity.
    + rewrite (darts_remainder_splice G u x l1 l2 (w :: c') p qc).
      exact (leq_pred' (leq_trans (darts_remainder_lt _ x w c' tc) h)).
Defined. (* data: the Eulerian walk *)

(** Euler's theorem: the parities and reachability give an Eulerian
    walk from [u] to [v]. *)
Definition eulerian_of_parity {n : nat} (G : SimpleGraph n) (u v : Fin n)
  (p : DegreeParity G u v) (c : EdgesReach G u)
  : {l : list (Fin n) & (IsEulerian G u l * (walk_end u l = v))%type}.
Proof.
  destruct (trail_of_parity _ G u v idpath p) as [l [t q]].
  refine (let r := eulerian_of_trail G u c _ l t _ (leq_refl _) in
          (r.1; (fst r.2, snd r.2 @ q))).
  intro x. rewrite (oddb_degree_remainder G u l t x), (p x), q.
  exact (xorb_self _).
Defined. (* data: the Eulerian walk *)

Theorem eulerian_iff {n : nat} (G : SimpleGraph n) (u v : Fin n)
  : {l : list (Fin n) & (IsEulerian G u l * (walk_end u l = v))%type}
    <-> DegreeParity G u v * EdgesReach G u.
Proof.
  split.
  - intros [l [e q]]. split.
    + intro x. rewrite (oddb_degree_eulerian G u l e x), q. reflexivity.
    + exact (reach_eulerian G u l e).
  - intros [p c]. exact (eulerian_of_parity G u v p c).
Defined. (* data: the Eulerian walk, as eulerian_of_parity *)

(** An Eulerian circuit at [u] exists exactly when every degree is even
    and every vertex with a neighbour is reached from [u]. *)
Corollary eulerian_circuit_iff {n : nat} (G : SimpleGraph n) (u : Fin n)
  : {l : list (Fin n) & (IsEulerian G u l * (walk_end u l = u))%type}
    <-> (forall x, oddb (degree G x) = false) * EdgesReach G u.
Proof.
  refine (iff_compose (eulerian_iff G u u) _). split.
  - intros [p c]. refine (fun x => p x @ xorb_self _, c).
  - intros [p c]. refine (fun x => p x @ (xorb_self _)^, c).
Defined. (* data: the Eulerian circuit, as eulerian_of_parity *)

(** * 3. An example: the bowtie *)

(** Two triangles [0 1 2] and [0 3 4] sharing the vertex [0]. *)
Definition bowtie_adj (i j : Fin 5) : Bool
  := match fin_to_nat i, fin_to_nat j with
     | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1
     | 0, 3 | 3, 0 | 0, 4 | 4, 0 | 3, 4 | 4, 3 => true
     | _, _ => false
     end.

Definition bowtie : SimpleGraph 5.
Proof.
  snapply Build_SimpleGraph.
  - exact bowtie_adj.
  - intros [[[[[[] | []] | []] | []] | []] | []]
      [[[[[[] | []] | []] | []] | []] | []]; reflexivity.
  - intros [[[[[[] | []] | []] | []] | []] | []]; reflexivity.
Defined. (* data: the graph *)

Lemma bowtie_even (x : Fin 5) : oddb (degree bowtie x) = false.
Proof. destruct x as [[[[[[] | []] | []] | []] | []] | []]; reflexivity. Qed.

Lemma bowtie_reach : EdgesReach bowtie fin_zero.
Proof.
  intros x _. destruct (dec (x = fin_zero)) as [p | ne].
  - destruct p^. exact (reach_refl _ _).
  - apply reach_edge. revert ne.
    destruct x as [[[[[[] | []] | []] | []] | []] | []]; intro ne;
      first [reflexivity | elim (ne idpath)].
Qed.

(** The circuit found: the closed trail [0 1 2 0] through the least
    neighbour, then the triangle [0 3 4 0] spliced in at the start,
    where the walk first passes [0]. *)
Example eulerian_bowtie
  : list_map fin_to_nat
      (snd (eulerian_circuit_iff bowtie fin_zero) (bowtie_even, bowtie_reach)).1
    = 3 :: 4 :: 0 :: 1 :: 2 :: 0 :: nil.
Proof. vm_compute. reflexivity. Qed.
