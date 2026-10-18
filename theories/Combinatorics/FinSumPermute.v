(** Sums over [Fin n] in a commutative monoid are invariant under
    reindexing by an equivalence. Swapping the last two places swaps
    the last two terms. The kernel's [fin_transpose_last_with n k],
    swapping the last place with [k], is built from such swaps and a
    transposition one place shorter, so by induction it leaves the sum
    unchanged. Every equivalence [Fin (S n) ≃ Fin (S n)] is, pointwise,
    such a transposition after an equivalence fixing the last place
    ([fin_equiv_hfiber]), which by induction leaves the sum of the
    first [n] terms unchanged. An equivalence [Fin n ≃ Fin m] forces
    [n = m].

    Original; the decomposition of an equivalence of finite types is the
    kernel's (Spaces.Finite.Fin), imported, not re-proved.

    Contents:
    1. Swapping the last two places
    2. Transpositions with the last place
    3. Every equivalence

    Layer: Combinatorics.
    Dependencies: ListSum (sum_fin); Hierarchy Operations, Notations,
    Monoid, RangeSum; HoTT Basics, Types, Spaces.Nat, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid RangeSum.
From Quince.Combinatorics Require Import ListSum.
Local Open Scope hierarchy_scope.

Section Permute.

  Context {A : Type} `{Plus A, Zero A} `{!IsCommutativeMonoid (A := A) plus zero}.

  (** * 1. Swapping the last two places *)

  Lemma sum_fin_transpose_last_two (n : nat) (f : Fin (S (S n)) -> A)
    : sum_fin (S (S n)) (fun x => f (fin_transpose_last_two n x)) = sum_fin (S (S n)) f.
  Proof.
    change (sum_fin n (fun k => f (inl (inl k))) + f (inr tt) + f (inl (inr tt))
            = sum_fin n (fun k => f (inl (inl k))) + f (inl (inr tt)) + f (inr tt)).
    exact ((sg_assoc _ _ _)^ @ ap (plus _) (commonoid_comm _ _) @ sg_assoc _ _ _).
  Qed.

  Lemma sum_fin_plus_1 (n : nat) (e : Fin n -> Fin n) (f : Fin (S n) -> A)
    (he : forall g : Fin n -> A, sum_fin n (fun x => g (e x)) = sum_fin n g)
    : sum_fin (S n) (fun x => f (functor_sum e idmap x)) = sum_fin (S n) f.
  Proof. exact (ap (fun w => w + f (inr tt)) (he (fun k => f (inl k)))). Qed.

  (** * 2. Transpositions with the last place *)

  Lemma sum_fin_transpose_last_with (n : nat) (k : Fin (S n)) (f : Fin (S n) -> A)
    : sum_fin (S n) (fun x => f (fin_transpose_last_with n k x)) = sum_fin (S n) f.
  Proof.
    revert k f. induction n as [| n IH]; intros [k | []] f.
    - destruct k.
    - reflexivity.
    - destruct k as [k | []].
      + refine (_ @ sum_fin_transpose_last_two n f).
        change (sum_fin (S (S n)) (fun x => f (fin_transpose_last_two n
                  (functor_sum (fin_transpose_last_with n (inl k)) idmap
                     (fin_transpose_last_two n x))))
                = sum_fin (S (S n)) (fun x => f (fin_transpose_last_two n x))).
        refine (sum_fin_transpose_last_two n
                  (fun y => f (fin_transpose_last_two n
                                 (functor_sum (fin_transpose_last_with n (inl k)) idmap y))) @ _).
        exact (sum_fin_plus_1 (S n) _ (fun y => f (fin_transpose_last_two n y))
                 (fun g => IH (inl k) g)).
      + exact (sum_fin_transpose_last_two n f).
    - reflexivity.
  Qed.

  (** * 3. Every equivalence *)

  Theorem sum_fin_equiv (n : nat) (e : Fin n <~> Fin n) (f : Fin n -> A)
    : sum_fin n (fun x => f (e x)) = sum_fin n f.
  Proof.
    revert e f. induction n as [| n IH]; intros e f.
    - reflexivity.
    - destruct (fin_equiv_hfiber n n e) as [[k e'] h].
      refine ((sum_fin_ext _ _ _ (fun x => ap f (h x)))^ @ _).
      refine (sum_fin_plus_1 n e' (fun y => f (fin_transpose_last_with n k y)) (IH e') @ _).
      exact (sum_fin_transpose_last_with n k f).
  Qed.

  Corollary sum_fin_equiv' (n m : nat) (e : Fin n <~> Fin m) (f : Fin m -> A)
    : sum_fin n (fun x => f (e x)) = sum_fin m f.
  Proof. destruct (nat_eq_fin_equiv n m e). exact (sum_fin_equiv n e f). Qed.

End Permute.

Example sum_fin_transpose_example
  : @sum_fin nat nat_add O 3 (fun x => fin_to_nat (fin_transpose_last_two 1 x))
    = @sum_fin nat nat_add O 3 fin_to_nat := idpath.
