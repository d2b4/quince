(** Ramsey's theorem for pairs, finite form, with two colours. A
    subset [X] of the vertices of a simple graph is homogeneous of
    colour [true] when any two distinct members are adjacent (a
    clique), of colour [false] when no two are (an independent set).
    Erdős and Szekeres's bound: inside any subset [Y] of size at least
    [nat_choose (s + t) s] lies a clique of size [s + 1] or an
    independent set of size [t + 1]. The proof is by induction on [s]
    and [t]: a member [v] of [Y] splits the rest of [Y] into its
    neighbours and its non-neighbours, and Pascal's identity makes one
    of them large enough for the induction; [v] then extends what is
    found there. So every simple graph on [nat_choose (s + t) s]
    vertices has a clique of size [s + 1] or an independent set of
    size [t + 1], and [R(3, 3) <= 6]. That [6] is least is in
    [RamseyFive].

    Original. agda-unimath's [univalent-combinatorics.ramsey-theory]
    (at the commit recorded in docs/sources/ledger/agda-unimath.md)
    states Ramsey sets with its proofs commented out, and Mathlib (at
    the commit recorded in docs/sources/ledger/Mathlib.md) has no
    finite Ramsey theorem for graphs; the argument is Erdős and
    Szekeres's, as in the textbooks.

    Contents:
    1. Homogeneous subsets
    2. Splitting a subset, and extending a homogeneous subset
    3. Ramsey's theorem

    Layer: Combinatorics.
    Dependencies: BinomialCoefficient, ListSum, FiniteSum, FinSearch, SimpleGraph,
    GraphDelete, GraphWalks, EulerParity, FinSubsets, Hierarchy
    Operations, Notations, Monoid; HoTT Basics, Types, Spaces.Nat,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import BinomialCoefficient ListSum FiniteSum FinSearch
  SimpleGraph GraphDelete GraphWalks EulerParity FinSubsets.

(** The natural numbers as the carrier of the sums, as in
    [SimpleGraph]; Numbers/Nat registers them globally, one layer up. *)
#[local] Instance plus_nat_ramsey : Plus nat := nat_add.
#[local] Instance zero_nat_ramsey : Zero nat := O.
#[local] Instance iscommutativemonoid_nat_ramsey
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

(** * 1. Homogeneous subsets *)

(** Any two distinct members of [X] have adjacency [b]. *)
Definition IsHomogeneous {n : nat} (G : SimpleGraph n) (b : Bool)
  (X : Fin n -> Bool) : Type
  := forall i j, X i = true -> X j = true -> i <> j -> adj G i j = b.

(** A homogeneous subset of colour [b] and size [m] inside [Y]. *)
Definition HomogeneousIn {n : nat} (G : SimpleGraph n) (b : Bool)
  (Y : Fin n -> Bool) (m : nat) : Type
  := {X : Fin n -> Bool & ((forall i, X i = true -> Y i = true)
                           * (subset_size X = m) * IsHomogeneous G b X)%type}.

Lemma fin_eqb_path {n : nat} {i j : Fin n} (h : fin_eqb i j = true) : i = j.
Proof.
  unfold fin_eqb in h. destruct (dec (i = j)) as [p | _];
    [exact p | elim (false_ne_true h)].
Qed.

(** A single member is homogeneous of either colour. *)
Definition homogeneousin_single {n : nat} (G : SimpleGraph n) (b : Bool)
  (Y : Fin n -> Bool) (h : 1 <= subset_size Y) : HomogeneousIn G b Y 1.
Proof.
  destruct (member_of_size Y (fun z => not_lt_zero_r _ (transport _ z h)))
    as [v hv].
  refine ((fun i => fin_eqb i v); ((_, sum_fin_point v), _)).
  - intros i hi. exact (transport (fun x => Y x = true) (fin_eqb_path hi)^ hv).
  - intros i j hi hj d. elim (d (fin_eqb_path hi @ (fin_eqb_path hj)^)).
Defined. (* data: the subset *)

Definition homogeneousin_mono {n : nat} {G : SimpleGraph n} {b : Bool}
  {Y Z : Fin n -> Bool} (k : forall i, Y i = true -> Z i = true) {m : nat}
  (H : HomogeneousIn G b Y m) : HomogeneousIn G b Z m
  := (H.1; ((fun i hi => k i (fst (fst H.2) i hi), snd (fst H.2)), snd H.2)).

(** The path in [SimpleGraph]'s triangle example: a clique of two, an
    independent set of two. *)
Example homogeneous_path3
  : (IsHomogeneous path3 true (fun i => fin_eqb i fin_zero
                                       || fin_eqb i (fsucc fin_zero))%Bool
     * IsHomogeneous path3 false (fun i => fin_eqb i fin_zero
                                        || fin_eqb i fin_last)%Bool)%type.
Proof.
  split; intros [[[[] | []] | []] | []] [[[[] | []] | []] | []] hi hj d;
    try reflexivity; try elim (false_ne_true hi); try elim (false_ne_true hj);
    elim (d idpath).
Qed.

(** * 2. Splitting a subset, and extending a homogeneous subset *)

(** The members of [Y] other than [v] whose adjacency to [v] is [b]. *)
Definition colour_class {n : nat} (G : SimpleGraph n) (Y : Fin n -> Bool)
  (v : Fin n) (b : Bool) : Fin n -> Bool
  := fun i => andb (andb (Y i) (negb (fin_eqb i v)))
                   (if b then adj G v i else negb (adj G v i)).

(** The two colour classes and [v] make up [Y]. *)
Lemma subset_size_colour_classes {n : nat} (G : SimpleGraph n)
  (Y : Fin n -> Bool) (v : Fin n) (hv : Y v = true)
  : subset_size (colour_class G Y v true)
    + subset_size (colour_class G Y v false) + 1 = subset_size Y.
Proof.
  refine (ap (fun m => m + 1)
            (subset_size_split (fun i => andb (Y i) (negb (fin_eqb i v)))
                               (adj G v)) @ _).
  refine (_ @ subset_size_split Y (fun i => negb (fin_eqb i v))).
  apply ap. refine ((sum_fin_point v)^ @ _). apply sum_fin_ext. intro i.
  destruct (dec (i = v)) as [p | d].
  - destruct p^. rewrite fin_eqb_refl, hv. reflexivity.
  - rewrite (fin_eqb_false d). destruct (Y i); reflexivity.
Qed.

(** A homogeneous subset of colour [b] among the members of [Y] whose
    adjacency to [v] is [b], with [v] added. *)
Definition homogeneousin_extend {n : nat} (G : SimpleGraph n)
  (Y : Fin n -> Bool) (v : Fin n) (hv : Y v = true) (b : Bool) {m : nat}
  (H : HomogeneousIn G b (colour_class G Y v b) m)
  : HomogeneousIn G b Y m.+1.
Proof.
  destruct H as [X [[k hs] hh]].
  (* a member of [X] is in [Y], is not [v], and has adjacency [b] to [v] *)
  assert (kv : forall i, X i = true
                 -> ((Y i = true) * (i <> v) * (adj G v i = b))%type).
  { intros i hi. pose proof (k i hi) as c. unfold colour_class in c.
    destruct (Y i), (dec (i = v)) as [p | d]; cbn in c.
    - destruct p^. rewrite fin_eqb_refl in c. elim (false_ne_true c).
    - rewrite (fin_eqb_false d) in c. refine ((idpath, d), _).
      destruct b, (adj G v i); try reflexivity; elim (false_ne_true c).
    - elim (false_ne_true c).
    - elim (false_ne_true c). }
  refine ((fun i => orb (X i) (fin_eqb i v)); ((_, _), _)).
  - intros i hi. remember (X i) as x eqn:e; destruct x.
    + exact (fst (fst (kv i e))).
    + exact (transport (fun x => Y x = true) (fin_eqb_path hi)^ hv).
  - refine (_ @ subset_size_union_inter X (fun i => fin_eqb i v) @ _).
    + refine ((nat_add_zero_r _)^ @ ap (fun m => _ + m) _^).
      refine (subset_size_ext _ (fun _ => false) _ @ sum_fin_zero _).
      intro i. remember (X i) as x eqn:e; destruct x; [| reflexivity].
      exact (fin_eqb_false (snd (fst (kv i e)))).
    + exact (ap (fun m => m + _) hs @ ap (fun m => _ + m) (sum_fin_point v)
               @ nat_add_comm _ _).
  - intros i j hi hj d.
    remember (X i) as x eqn:ei; remember (X j) as y eqn:ej; destruct x, y.
    + exact (hh i j ei ej d).
    + destruct (fin_eqb_path hj)^. exact (adj_symm G _ _ @ snd (kv i ei)).
    + destruct (fin_eqb_path hi)^. exact (snd (kv j ej)).
    + elim (d (fin_eqb_path hi @ (fin_eqb_path hj)^)).
Defined. (* data: the subset *)

(** * 3. Ramsey's theorem *)

Lemma nat_choose_add_pos (s t : nat) : 0 < nat_choose (s + t) s.
Proof.
  revert t; induction s as [| s IH]; intro t; [exact _ |].
  exact (leq_trans (IH t) (leq_add_r _ _)).
Qed.

(** Erdős–Szekeres: a subset of size at least [nat_choose (s + t) s]
    holds a clique of size [s + 1] or an independent set of size
    [t + 1]. *)
Definition ramsey_in {n : nat} (G : SimpleGraph n) (s t : nat)
  (Y : Fin n -> Bool) (h : nat_choose (s + t) s <= subset_size Y)
  : HomogeneousIn G true Y s.+1 + HomogeneousIn G false Y t.+1.
Proof.
  revert t Y h; induction s as [| s IHs]; intro t.
  { intros Y h. exact (inl (homogeneousin_single G true Y h)). }
  induction t as [| t IHt]; intros Y h.
  { refine (inr (homogeneousin_single G false Y _)).
    refine (transport (fun m => m <= _) _ h).
    exact (ap (fun m => nat_choose m s.+1) (nat_add_zero_r _)
           @ nat_choose_diag _). }
  destruct (member_of_size Y
              (fun z => not_lt_zero_r _
                 (transport _ z (leq_trans (nat_choose_add_pos s.+1 t.+1) h))))
    as [v hv].
  pose proof (subset_size_colour_classes G Y v hv) as e.
  (* Pascal: [nat_choose (s.+1 + t.+1) s.+1 = A + B] *)
  assert (p : nat_choose (s.+1 + t.+1) s.+1
              = nat_choose (s + t.+1) s + nat_choose (s.+1 + t) s.+1).
  { exact (ap (fun m => _ + nat_choose m s.+1) (nat_add_succ_r s t)). }
  destruct (leq_dichotomy (nat_choose (s + t.+1) s)
              (subset_size (colour_class G Y v true))) as [l | g].
  - destruct (IHs t.+1 _ l) as [c | i].
    + exact (inl (homogeneousin_extend G Y v hv true c)).
    + refine (inr (homogeneousin_mono _ i)).
      intros j hj. unfold colour_class in hj.
      destruct (Y j); [reflexivity | exact hj].
  - destruct (leq_dichotomy (nat_choose (s.+1 + t) s.+1)
                (subset_size (colour_class G Y v false))) as [l | g'].
    + destruct (IHt _ l) as [c | i].
      * refine (inl (homogeneousin_mono _ c)).
        intros j hj. unfold colour_class in hj.
        destruct (Y j); [reflexivity | exact hj].
      * exact (inr (homogeneousin_extend G Y v hv false i)).
    + apply Empty_rec. refine (lt_irrefl (subset_size Y) _).
      refine (leq_trans _ (transport (fun m => m <= _) p h)).
      refine (transport (fun m => m <= _) _ (nat_add_monotone g g')).
      refine (nat_add_succ_l _ _ @ ap nat_succ (nat_add_succ_r _ _)
              @ ap nat_succ _ @ ap nat_succ e).
      exact (nat_add_comm 1 _).
Defined. (* data: the homogeneous subset *)

(** Every simple graph on at least [nat_choose (s + t) s] vertices has a
    clique of size [s + 1] or an independent set of size [t + 1]. *)
Definition ramsey {n : nat} (G : SimpleGraph n) (s t : nat)
  (h : nat_choose (s + t) s <= n)
  : HomogeneousIn G true (fun _ => true) s.+1
    + HomogeneousIn G false (fun _ => true) t.+1.
Proof.
  exact (ramsey_in G s t _ (transport (fun m => _ <= m) (subset_size_full n)^ h)).
Defined. (* data: the homogeneous subset *)

(** [R(3, 3) <= 6]: a graph on six vertices has a triangle or an
    independent set of three. *)
Definition ramsey_three_three (G : SimpleGraph 6)
  : HomogeneousIn G true (fun _ => true) 3
    + HomogeneousIn G false (fun _ => true) 3
  := ramsey G 2 2 (leq_refl _).
