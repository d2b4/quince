(** Enumerating pairs of naturals by diagonals, and summing over them.
    [diag_pair] lists [nat * nat] diagonal by diagonal: the pairs with
    [i + j = d] come in the order [(0, d), (1, d - 1), ..., (d, 0)],
    starting at position [tri d], the number of pairs on the earlier
    diagonals. So [diag_pair] is surjective, and injective, since
    Cantor's pairing [diag_index] undoes it; over a commutative
    monoid the first [tri D] values of [f] along it sum to the sum of
    the rows [f k 0, ..., f k (D - k - 1)] for [k < D]. A range sum
    splits into two blocks at any point.

    Original. The enumeration is the inverse of Cantor's pairing
    function; the block split is the range form of Mathlib's
    [Finset.sum_range_add].

    Contents:
    1. The diagonal enumeration
    2. Splitting a range into blocks
    3. Sums along the enumeration

    Layer: Hierarchy.
    Dependencies: Operations, Notations, Monoid, RangeSum; HoTT Basics,
    Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid RangeSum.

Local Open Scope hierarchy_scope.

(** * 1. The diagonal enumeration *)

(** The pair after [(k, j)]: down the diagonal, or to the top of the
    next one. *)
Definition diag_step (p : nat * nat) : nat * nat
  := match p with (k, O) => (O, S k) | (k, S j) => (S k, j) end.

Fixpoint diag_pair (m : nat) : nat * nat
  := match m with O => (O, O) | S m => diag_step (diag_pair m) end.

(** The number of pairs with [i + j < d]. *)
Fixpoint tri (d : nat) : nat := match d with O => O | S d => S d + tri d end.

Example diag_pair_five : diag_pair 5 = (2, 0)%nat := idpath.

Example tri_three : tri 3 = 6%nat := idpath.

Lemma diag_pair_tri_plus (d : nat) : forall i j, (i + j)%nat = d -> diag_pair (i + tri d) = (i, j).
Proof.
  induction d as [| d IHd]; intro i; induction i as [| i IH]; intros j e; cbn in e.
  - destruct e^. reflexivity.
  - destruct (neq_nat_zero_succ _ e^).
  - rewrite e. cbn. exact (ap diag_step (IHd d 0%nat (nat_add_zero_r d))).
  - cbn. exact (ap diag_step (IH (S j) (nat_add_succ_r i j @ e))).
Qed.

Theorem diag_pair_surjective (k j : nat) : diag_pair (k + tri (k + j)) = (k, j).
Proof. exact (diag_pair_tri_plus (k + j) k j idpath). Qed.

Lemma diag_pair_diagonal (d i : nat) (p : (i <= d)%nat)
  : diag_pair (i + tri d) = (i, (d - i)%nat).
Proof. exact (diag_pair_tri_plus d i (d - i) (nat_add_sub_r_cancel p)). Qed.

(** The position of a pair, Cantor's pairing function; it undoes
    [diag_pair], so [diag_pair] is injective. *)
Definition diag_index (p : nat * nat) : nat := (fst p + tri (fst p + snd p))%nat.

Example diag_index_two_zero : diag_index (2, 0)%nat = 5%nat := idpath.

Lemma diag_index_pair (m : nat) : diag_index (diag_pair m) = m.
Proof.
  induction m as [| m IH]; [reflexivity |]. cbn [diag_pair].
  destruct (diag_pair m) as [k [| j]]; unfold diag_index in *; cbn in *.
  - exact (ap S (ap (fun d => (k + tri d)%nat) (nat_add_zero_r k)^ @ IH)).
  - exact (ap S (ap (fun d => (k + tri d)%nat) (nat_add_succ_r k j)^ @ IH)).
Qed.

Theorem diag_pair_injective (m n : nat) (e : diag_pair m = diag_pair n) : m = n.
Proof. exact ((diag_index_pair m)^ @ ap diag_index e @ diag_index_pair n). Qed.

Section Sums.

  Context {A : Type} {op : A -> A -> A} {unit : A} `{!IsCommutativeMonoid op unit}.

  (** * 2. Splitting a range into blocks *)

  Lemma fold_range_block (g : nat -> A) (a b : nat)
    : fold_range op unit g (b + a) = op (fold_range op unit g a)
                                         (fold_range op unit (fun i => g (i + a)%nat) b).
  Proof.
    induction b as [| b IH].
    - exact (monoid_unit_r _)^.
    - exact (ap (fun w => op w (g (b + a)%nat)) IH @ (sg_assoc _ _ _)^).
  Qed.

  (** * 3. Sums along the enumeration *)

  Theorem fold_range_diag (f : nat -> nat -> A) (D : nat)
    : fold_range op unit (fun m => f (fst (diag_pair m)) (snd (diag_pair m))) (tri D)
      = fold_range op unit (fun k => fold_range op unit (f k) (D - k)) D.
  Proof.
    induction D as [| D IH]; [reflexivity |].
    change (tri (S D)) with (S D + tri D)%nat.
    refine (fold_range_block _ (tri D) (S D) @ _).
    refine (ap011 op IH (fold_range_ext op unit _ (fun i => f i (D - i)%nat) (S D) _) @ _).
    { intros i p. rewrite (diag_pair_diagonal D i (leq_pred' p)). reflexivity. }
    refine (_ @ fold_range_ext op unit (fun k => op (fold_range op unit (f k) (D - k))
                                                    (f k (D - k)%nat)) _ (S D)
                  (fun k p => (ap (fold_range op unit (f k)) (nat_sub_succ_l D k (leq_pred' p)))^)).
    refine (_ @ (fold_range_op _ _ (S D))^). refine (ap (fun w => op w _) _).
    change (fold_range op unit (fun k => fold_range op unit (f k) (D - k)) D
            = op (fold_range op unit (fun k => fold_range op unit (f k) (D - k)) D)
                 (fold_range op unit (f D) (D - D))).
    rewrite nat_sub_cancel. exact (monoid_unit_r _)^.
  Qed.

End Sums.
