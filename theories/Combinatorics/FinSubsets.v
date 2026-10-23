(** Subsets of [Fin k] as maps to [Bool]. The size of a subset counts
    its members; a subset inside another is no larger, two distinct
    members make the size at least two, and the sizes of a union and
    an intersection add up to the sizes of the two sets, as do those of
    the members passing a test and the members failing it; the whole of
    [Fin k] has size [k]. Search finds a
    member of a subset of non-zero size, and two distinct members of
    one of size at least two. Whether some
    index of [Fin m] satisfies a boolean test is a boolean, the decision
    of FinSearch's [search_fin], true exactly when a witness exists. A property of subsets of [Fin m]
    that respects pointwise equality is decided by trying all [2 ^ m]
    of them.

    Original; the statements follow Mathlib's [Data.Finset.Card]
    ([Finset.card_le_card], [Finset.card_union_add_card_inter],
    [Finset.one_lt_card]), at the commit recorded in
    docs/sources/ledger/Mathlib.md.

    Contents:
    1. Sizes of subsets
    2. Some index satisfies a test
    3. Searching all subsets

    Layer: Combinatorics.
    Dependencies: ListSum, FiniteSum, FinSearch, SimpleGraph,
    GraphDelete, GraphWalks,
    Hierarchy Operations, Notations, Monoid; HoTT Basics, Types,
    Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum FiniteSum FinSearch
  SimpleGraph GraphDelete GraphWalks.

(** The natural numbers as the carrier of the sums, as in
    [SimpleGraph]; Numbers/Nat registers them globally, one layer up. *)
#[local] Instance plus_nat_fin_subsets : Plus nat := nat_add.
#[local] Instance zero_nat_fin_subsets : Zero nat := O.
#[local] Instance iscommutativemonoid_nat_fin_subsets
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

(** * 1. Sizes of subsets *)

Definition subset_size {k : nat} (X : Fin k -> Bool) : nat
  := sum_fin k (fun y => bool_nat (X y)).

Example subset_size_values
  : (subset_size (k := 3) (fun y => fin_eqb y fin_zero),
     subset_size (k := 3) (fun _ => true)) = (1, 3)
  := idpath.

Lemma sum_fin_le_nat (n : nat) (f g : Fin n -> nat) (h : forall i, f i <= g i)
  : sum_fin n f <= sum_fin n g.
Proof.
  induction n as [| n IH]; [exact (leq_refl _) |].
  exact (leq_trans (nat_add_r_monotone _ (IH _ _ (fun i => h (inl i))))
                   (nat_add_l_monotone _ (h (inr tt)))).
Qed.

Lemma subset_size_le {k : nat} (X Y : Fin k -> Bool)
  (h : forall y, X y = true -> Y y = true) : subset_size X <= subset_size Y.
Proof.
  apply sum_fin_le_nat. intro y. pose proof (h y) as hy.
  destruct (X y); [rewrite (hy idpath) |]; exact _.
Qed.

Lemma subset_size_ext {k : nat} (X Y : Fin k -> Bool)
  (h : forall y, X y = Y y) : subset_size X = subset_size Y.
Proof. exact (sum_fin_ext k _ _ (fun y => ap bool_nat (h y))). Qed.

(** The sizes of a union and an intersection. *)
Lemma subset_size_union_inter {k : nat} (X Y : Fin k -> Bool)
  : subset_size (fun y => orb (X y) (Y y)) + subset_size (fun y => andb (X y) (Y y))
    = subset_size X + subset_size Y.
Proof.
  unfold subset_size. refine ((sum_fin_plus k _ _)^ @ _ @ sum_fin_plus k _ _).
  apply sum_fin_ext. intro y. destruct (X y), (Y y); reflexivity.
Qed.

(** A test splits a subset into the members passing it and the rest. *)
Lemma subset_size_split {k : nat} (X P : Fin k -> Bool)
  : subset_size (fun i => andb (X i) (P i))
    + subset_size (fun i => andb (X i) (negb (P i))) = subset_size X.
Proof.
  unfold subset_size. refine ((sum_fin_plus k _ _)^ @ _).
  apply sum_fin_ext. intro y. destruct (X y), (P y); reflexivity.
Qed.

Lemma subset_size_full (n : nat) : subset_size (fun _ : Fin n => true) = n.
Proof.
  induction n as [| n IH]; [reflexivity |].
  exact (ap (fun m => m + 1) IH @ nat_add_comm _ 1).
Qed.

(** Two distinct members make a subset of size at least two. *)
Lemma two_le_subset_size {k : nat} (X : Fin k -> Bool) {a b : Fin k}
  (ha : X a = true) (hb : X b = true) (d : a <> b) : 2 <= subset_size X.
Proof.
  refine (transport (fun m => m <= _)
            (ap011 nat_add (sum_fin_point a) (sum_fin_point b)) _).
  refine (transport (fun m => m <= _) (sum_fin_plus k _ _) _).
  apply sum_fin_le_nat. intro y. unfold fin_eqb.
  destruct (dec (y = a)) as [p | p], (dec (y = b)) as [q | q].
  - elim (d (p^ @ q)).
  - destruct p^. rewrite ha. exact _.
  - destruct q^. rewrite hb. exact _.
  - exact _.
Qed.

(** A subset of non-zero size has a member, found by search. *)
Definition member_of_size {k : nat} (X : Fin k -> Bool) (h : subset_size X <> 0)
  : {a : Fin k & X a = true}.
Proof.
  destruct (search_fin (fun a => X a = true) (fun a => _)) as [s | z]; [exact s |].
  elim h. refine (sum_fin_ext k _ _ _ @ sum_fin_zero k).
  intro a. pose proof (z a) as za. destruct (X a); [elim (za idpath) | reflexivity].
Defined. (* data: the member found *)

(** A subset of size at most one has at most one member. *)
Lemma subset_size_le_one {k : nat} (X : Fin k -> Bool) (h : subset_size X <= 1)
  {a b : Fin k} (ha : X a = true) (hb : X b = true) : a = b.
Proof.
  destruct (dec (a = b)) as [p | d]; [exact p |].
  elim (lt_irrefl _ (leq_trans (two_le_subset_size X ha hb d) h)).
Qed.

(** A subset of size at least two has two distinct members. *)
Definition two_members {k : nat} (X : Fin k -> Bool) (h : 2 <= subset_size X)
  : {a : Fin k & {b : Fin k & ((X a = true) * (X b = true) * (a <> b))%type}}.
Proof.
  destruct (member_of_size X (fun z => not_lt_zero_r _ (transport _ z h))) as [a ha].
  destruct (search_fin (fun b => ((X b = true) * (a <> b))%type) (fun b => _))
    as [[b [hb d]] | z]; [exact (a; b; (ha, hb, d)) |].
  apply Empty_rec. refine (lt_irrefl _ (leq_trans h _)).
  refine (transport (fun m => subset_size X <= m) (sum_fin_point a)
            (subset_size_le X (fun y => fin_eqb y a) _)).
  intros y hy. destruct (dec (a = y)) as [p | d].
  - destruct p. exact (fin_eqb_refl a).
  - elim (z y (hy, d)).
Defined. (* data: the two members *)

(** * 2. Some index satisfies a test *)

Definition fin_any (m : nat) (p : Fin m -> Bool) : Bool
  := if search_fin (fun i => p i = true) (fun i => _) then true else false.

Example fin_any_values
  : (fin_any 3 (fun i => fin_eqb i fin_last), fin_any 3 (fun _ => false))
    = (true, false)
  := idpath.

Definition fin_any_witness (m : nat) (p : Fin m -> Bool) (h : fin_any m p = true)
  : {i : Fin m & p i = true}.
Proof.
  unfold fin_any in h.
  destruct (search_fin _ _) as [s | z]; [exact s | elim (false_ne_true h)].
Defined. (* data: the witness *)

Lemma fin_any_intro (m : nat) (p : Fin m -> Bool) (i : Fin m) (h : p i = true)
  : fin_any m p = true.
Proof.
  unfold fin_any. destruct (search_fin _ _) as [s | z]; [reflexivity | elim (z i h)].
Qed.

Lemma fin_any_ext (m : nat) (p q : Fin m -> Bool) (h : forall i, p i = q i)
  : fin_any m p = fin_any m q.
Proof.
  unfold fin_any.
  destruct (search_fin (fun i => p i = true) _) as [[i s] | z],
    (search_fin (fun i => q i = true) _) as [[j t] | w]; try reflexivity.
  - elim (w i ((h i)^ @ s)).
  - elim (z j (h j @ t)).
Qed.

(** The test on [Fin (S m)] is the test on [Fin m] or on the last
    index. *)
Lemma fin_any_succ (m : nat) (p : Fin (S m) -> Bool)
  : fin_any (S m) p = orb (fin_any m (fun i => p (inl i))) (p (inr tt)).
Proof.
  remember (fin_any m (fun i => p (inl i))) as u eqn:t. destruct u.
  - exact (fin_any_intro _ p _ (fin_any_witness m _ t).2).
  - remember (p (inr tt)) as v eqn:e. destruct v.
    + exact (fin_any_intro _ p (inr tt) e).
    + remember (fin_any (S m) p) as w eqn:f. destruct w; [| reflexivity].
      destruct (fin_any_witness _ p f) as [[i | []] r].
      * rewrite (fin_any_intro m _ i r) in t. exact t.
      * elim (false_ne_true (e^ @ r)).
Qed.

(** * 3. Searching all subsets *)

(** A subset of [Fin (S m)] from one of [Fin m] and the last member. *)
Definition subset_extend {m : nat} (A : Fin m -> Bool) (b : Bool)
  : Fin (S m) -> Bool
  := fun x => match x with inl x => A x | inr _ => b end.

Lemma subset_extend_ext {m : nat} (A B : Fin m -> Bool) (b : Bool)
  (h : forall x, A x = B x) (x : Fin (S m))
  : subset_extend A b x = subset_extend B b x.
Proof. destruct x as [x | []]; [exact (h x) | reflexivity]. Qed.

Definition search_subsets (m : nat) (P : (Fin m -> Bool) -> Type)
  (d : forall A, Decidable (P A))
  (e : forall A B, (forall x, A x = B x) -> P A -> P B)
  : {A : Fin m -> Bool & P A} + (forall A, ~ P A).
Proof.
  induction m as [| m IH].
  - destruct (d (fun x => Empty_rec x)) as [y | n].
    + exact (inl (_; y)).
    + right. intros A y. exact (n (e A _ (fun x => Empty_rec x) y)).
  - pose (search b := IH (fun A => P (subset_extend A b)) (fun A => d _)
                         (fun A B h => e _ _ (subset_extend_ext A B b h))).
    destruct (search true) as [[A y] | n1]; [exact (inl (_; y)) |].
    destruct (search false) as [[A y] | n0]; [exact (inl (_; y)) |].
    right. intros A y.
    refine (_ (e A (subset_extend (fun x => A (inl x)) (A (inr tt))) _ y)).
    + destruct (A (inr tt)); [exact (n1 _) | exact (n0 _)].
    + intros [x | []]; reflexivity.
Defined. (* data: the subset found *)

Example search_subsets_two
  : match search_subsets 2 (fun A => subset_size A = 2) (fun _ => _)
            (fun A B h p => subset_size_ext B A (fun x => (h x)^) @ p) with
    | inl s => subset_size s.1 | inr _ => 0 end = 2
  := idpath.
