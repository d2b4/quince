(** The bound [R(3, 3) <= 6] of [Ramsey] is the least: the cycle on
    five vertices has no triangle and no independent set of three. A
    test on the subsets of [Fin m] is checked on all [2 ^ m] of them by
    a boolean that is true only when the test passes everywhere;
    homogeneity of a subset is tested by searching for two distinct
    members with the wrong adjacency. For the 5-cycle both tests come
    out by computation over the [32] subsets of [Fin 5].

    Original; the 5-cycle as the graph showing [R(3, 3) > 5] is the
    textbook example.

    Contents:
    1. Testing all subsets
    2. Testing homogeneity
    3. The 5-cycle

    Layer: Combinatorics.
    Dependencies: Ramsey, FinSubsets, SimpleGraph, GraphDelete,
    GraphWalks, EulerParity, ListSum, FiniteSum, FinSearch, Hierarchy
    Operations, Notations, Monoid; HoTT Basics, Types, Spaces.Nat,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum FiniteSum FinSearch
  SimpleGraph GraphDelete GraphWalks EulerParity FinSubsets Ramsey.

Local Open Scope nat_scope.

(** * 1. Testing all subsets *)

Fixpoint all_subsets (m : nat) : ((Fin m -> Bool) -> Bool) -> Bool
  := match m with
     | O => fun p => p (fun x => Empty_rec x)
     | S m => fun p => andb (all_subsets m (fun A => p (subset_extend A true)))
                            (all_subsets m (fun A => p (subset_extend A false)))
     end.

Example all_subsets_values
  : (all_subsets 3 (fun A => negb (A fin_zero && A fin_last)%Bool),
     all_subsets 3 (fun A => fin_any 3 A || negb (A fin_zero))%Bool)
    = (false, true)
  := idpath.

(** A test respecting pointwise equality and passing on all subsets
    passes on each. *)
Lemma all_subsets_spec (m : nat) (p : (Fin m -> Bool) -> Bool)
  (e : forall A B, (forall x, A x = B x) -> p A = p B)
  (h : all_subsets m p = true) (A : Fin m -> Bool) : p A = true.
Proof.
  induction m as [| m IH].
  - exact (e A _ (fun x => Empty_rec x) @ h).
  - cbn in h.
    refine ((e A (subset_extend (fun x => A (inl x)) (A (inr tt))) _)
            @ _); [intros [x | []]; reflexivity |].
    pose proof (fun b => IH (fun B => p (subset_extend B b))
                  (fun B C k => e _ _ (subset_extend_ext B C b k))) as IHb.
    remember (all_subsets m (fun B => p (subset_extend B true))) as u eqn:t.
    destruct u.
    + destruct (A (inr tt)); [exact (IHb true t _) | exact (IHb false h _)].
    + elim (false_ne_true h).
Qed.

(** * 2. Testing homogeneity *)

(** No two distinct members of [X] have adjacency other than [b]. *)
Definition homogeneous_test {n : nat} (G : SimpleGraph n) (b : Bool)
  (X : Fin n -> Bool) : Bool
  := negb (fin_any n (fun i => fin_any n (fun j =>
       (X i && X j && negb (fin_eqb i j)
        && (if b then negb (adj G i j) else adj G i j))%Bool))).

Example homogeneous_test_path3
  : (homogeneous_test path3 true (fun _ => true),
     homogeneous_test path3 false (fun i => negb (fin_eqb i (fsucc fin_zero))))
    = (false, true)
  := idpath.

Lemma homogeneous_test_true {n : nat} (G : SimpleGraph n) (b : Bool)
  (X : Fin n -> Bool) (H : IsHomogeneous G b X)
  : homogeneous_test G b X = true.
Proof.
  unfold homogeneous_test.
  match goal with |- negb (fin_any n ?q) = true =>
    remember (fin_any n q) as u eqn:t end.
  destruct u; [| reflexivity].
  destruct (fin_any_witness n _ t) as [i ti].
  destruct (fin_any_witness n _ ti) as [j tj].
  remember (X i) as x eqn:xi; remember (X j) as y eqn:xj.
  destruct x, y; try elim (false_ne_true tj).
  destruct (dec (i = j)) as [p | d].
  - destruct p. rewrite fin_eqb_refl in tj. elim (false_ne_true tj).
  - rewrite (fin_eqb_false d) in tj. pose proof (H i j xi xj d) as c.
    destruct b; rewrite c in tj; elim (false_ne_true tj).
Qed.

Lemma homogeneous_test_ext {n : nat} (G : SimpleGraph n) (b : Bool)
  (X Y : Fin n -> Bool) (h : forall x, X x = Y x)
  : homogeneous_test G b X = homogeneous_test G b Y.
Proof.
  unfold homogeneous_test. apply ap.
  apply fin_any_ext. intro i. apply fin_any_ext. intro j.
  rewrite (h i), (h j). reflexivity.
Qed.

(** No subset of size [m] is homogeneous of colour [b], when the test
    of all subsets says so. *)
Definition no_homogeneous_test {n : nat} (G : SimpleGraph n) (b : Bool)
  (m : nat) : Bool
  := all_subsets n (fun X => if dec (subset_size X = m)
                             then negb (homogeneous_test G b X) else true).

Lemma no_homogeneous {n : nat} (G : SimpleGraph n) (b : Bool) (m : nat)
  (h : no_homogeneous_test G b m = true) (X : Fin n -> Bool)
  (s : subset_size X = m) : ~ IsHomogeneous G b X.
Proof.
  intro H. refine (false_ne_true _). refine (_ @ all_subsets_spec n _ _ h X).
  - cbn beta. destruct (dec (subset_size X = m)) as [_ | ns]; [| elim (ns s)].
    exact (ap negb (homogeneous_test_true G b X H))^.
  - intros A B k. cbn beta. rewrite (subset_size_ext A B k).
    destruct (dec (subset_size B = m)); [| reflexivity].
    exact (ap negb (homogeneous_test_ext G b A B k)).
Qed.

(** * 3. The 5-cycle *)

Definition cycle5_next (a : nat) : nat
  := match a with 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | _ => 0 end.

Definition nat_eqb (a b : nat) : Bool := if dec (a = b) then true else false.

Definition cycle5_adj (i j : Fin 5) : Bool
  := (nat_eqb (cycle5_next (fin_to_nat i)) (fin_to_nat j)
      || nat_eqb (cycle5_next (fin_to_nat j)) (fin_to_nat i))%Bool.

Definition cycle5 : SimpleGraph 5.
Proof.
  refine (Build_SimpleGraph 5 cycle5_adj _ _).
  - intros i j. unfold cycle5_adj.
    destruct (nat_eqb _ (fin_to_nat j)), (nat_eqb _ (fin_to_nat i)); reflexivity.
  - intros [[[[[[] | []] | []] | []] | []] | []]; reflexivity.
Defined. (* computes: the adjacency the tests decide *)

Example cycle5_degrees
  : (degree cycle5 fin_zero, edges cycle5) = (2, 5)
  := idpath.

(** The 5-cycle has no triangle and no independent set of three. *)
Theorem cycle5_no_triangle (X : Fin 5 -> Bool) (s : subset_size X = 3)
  : ~ IsHomogeneous cycle5 true X.
Proof. exact (no_homogeneous cycle5 true 3 idpath X s). Qed.

Theorem cycle5_no_independent_three (X : Fin 5 -> Bool)
  (s : subset_size X = 3) : ~ IsHomogeneous cycle5 false X.
Proof. exact (no_homogeneous cycle5 false 3 idpath X s). Qed.

(** So the six of [ramsey_three_three] cannot be lowered to five. *)
Theorem ramsey_three_three_sharp
  : ~ (HomogeneousIn cycle5 true (fun _ => true) 3
       + HomogeneousIn cycle5 false (fun _ => true) 3).
Proof.
  intros [[X [[_ s] H]] | [X [[_ s] H]]].
  - exact (cycle5_no_triangle X s H).
  - exact (cycle5_no_independent_three X s H).
Qed.
