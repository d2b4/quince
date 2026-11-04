(** The partial converse of Cochran's theorem: if [A₁, …, A_k] are
    [n × n] matrices with [Σᵢ Aᵢ = I] and [Σᵢ rank Aᵢ = n], every [Aᵢ] is
    idempotent ([cochran_rank_idempotent]), and if they are symmetric,
    [Aᵢ Aⱼ = 0] for [i ≠ j] ([cochran_rank]).

    For one [j], put [C = I - Aⱼ]. It is the sum of the [Aᵢ] with [Aⱼ]
    replaced by [0], so RankSum's [rank_sum_le] gives
    [rank C ≤ Σ_{i ≠ j} rank Aᵢ = n - rank Aⱼ], and RankSum's
    [idempotent_of_rank] makes [Aⱼ] idempotent. Cochran's Theorem I
    ([Cochran.cochran_one]) then gives [Aᵢ Aⱼ = 0].

    Original; following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), the remark after Theorem 5.12, p. 432: "properties (a)
    and (d) imply the other properties", here with [A = I]. Gentle gives
    no proof; the route is this file's and RankSum's.

    Contents:
    1. Sums of naturals
    2. The partial converse

    Layer: Statistics.
    Dependencies: Statistics Cochran; LinearAlgebra RankSum, RankNullity,
    SymmetricIdempotent, Symmetric; Algebra Matrix, MatrixRing,
    FreeModule, Module; Combinatorics ListSum, FiniteSum, FiniteSumRing, FinSubsets;
    Reals Axioms, Derived, Ring, Order; Hierarchy FinSets, Operations,
    Notations, Monoid, Group, Ring, Field, DecField; HoTT Basics, Types,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Group Ring Field DecField.
From Quince.Reals Require Import Axioms Derived Ring Order.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing FinSubsets.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import Symmetric SymmetricIdempotent RankNullity RankSum.
From Quince.Statistics Require Import Cochran.

Local Open Scope hierarchy_scope.

#[local] Instance plus_nat_cochran_rank : Plus nat := nat_add.
#[local] Instance zero_nat_cochran_rank : Zero nat := O.

(** * 1. Sums of naturals *)

(** Dropping the [j]-th term: [Σ g + f j ≤ Σ f] when [g j = 0] and
    [g ≤ f] elsewhere. *)
Lemma sum_fin_drop_nat {k : nat} (g f : Fin k -> nat) (j : Fin k) (hj : g j = 0%nat)
  (h : forall i, i <> j -> (g i <= f i)%nat)
  : (sum_fin k g + f j <= sum_fin k f)%nat.
Proof.
  induction k as [| k IH]; [destruct j |].
  destruct j as [j | []].
  - change ((sum_fin k (fun i => g (inl i)) + g (inr tt)) + f (inl j)
            <= sum_fin k (fun i => f (inl i)) + f (inr tt))%nat.
    rewrite <- nat_add_assoc, (nat_add_comm (g (inr tt))), nat_add_assoc.
    exact (nat_add_monotone (IH _ _ j hj (fun i ne => h (inl i) (fun e => ne (path_sum_inl _ e))))
             (h (inr tt) (fun e => inr_ne_inl _ _ e))).
  - change ((sum_fin k (fun i => g (inl i)) + g (inr tt)) + f (inr tt)
            <= sum_fin k (fun i => f (inl i)) + f (inr tt))%nat.
    rewrite hj, nat_add_zero_r.
    exact (nat_add_monotone (sum_fin_le_nat _ _ _ (fun i => h (inl i) (fun e => inl_ne_inr _ _ e)))
             (leq_refl _)).
Qed.

(** * 2. The partial converse *)

Section CochranRank.

  Context `{Funext}.

  #[local] Existing Instance R_decpaths.

  Theorem cochran_rank_idempotent {k n : nat} (A : Fin k -> matrix (R := R) n n)
    (hsum : forall u v, sum_fin k (fun i => A i u v) = identity_matrix n u v)
    (hr : sum_fin k (fun i => matrix_rank (A i)) = n) (j : Fin k)
    : idempotent (A j).
  Proof.
    pose (C := fun u v => identity_matrix n u v - A j u v).
    pose (M := fun i => match dec (i = j) with inl _ => (fun _ _ => 0) | inr _ => A i end
                         : matrix (R := R) n n).
    assert (hM : forall u v, sum_fin k (fun i => M i u v) = C u v).
    { intros u v. unfold C. rewrite <- hsum.
      refine (sum_fin_ext k _ (fun i => A i u v - A j u v * kronecker k j i) _ @ _).
      - intro i. unfold M. destruct (dec (i = j)) as [e | ne].
        + destruct e. rewrite kronecker_refl. ring_paths.
        + rewrite (kronecker_neq k j i (fun e => ne e^)). ring_paths.
      - refine ((sum_fin_minus k _ _)^ @ _).
        exact (ap (fun t => _ - t) (sum_kronecker k (fun _ => A j u v) j)). }
    assert (h0 : matrix_rank (M j) = 0%nat).
    { apply leq_antisym; [| exact (leq_zero_l _)].
      refine (rank_sum_le (k := 0) (M j) (fun e => Empty_rec e) _).
      intros u v. unfold M.
      destruct (dec (j = j)) as [_ | ne]; [reflexivity | destruct (ne idpath)]. }
    assert (hle : forall i, i <> j -> (matrix_rank (M i) <= matrix_rank (A i))%nat).
    { intros i ne. unfold M.
      destruct (dec (i = j)) as [e | _]; [destruct (ne e) | exact (leq_refl _)]. }
    apply (idempotent_of_rank (A j) C).
    - intros u v. unfold C. ring_paths.
    - refine (leq_trans (nat_add_r_monotone _ (rank_sum_le C M hM)) _).
      rewrite <- hr. exact (sum_fin_drop_nat _ _ j h0 hle).
  Qed.

  (** Gentle's remark after Theorem 5.12, with [A = I]. *)
  Theorem cochran_rank {k n : nat} (A : Fin k -> matrix (R := R) n n)
    (hs : forall i, matrix_symmetric (A i))
    (hsum : forall u v, sum_fin k (fun i => A i u v) = identity_matrix n u v)
    (hr : sum_fin k (fun i => matrix_rank (A i)) = n)
    : (forall i, idempotent (A i))
      * (forall i j, i <> j -> forall u v, matrix_mult (A i) (A j) u v = 0).
  Proof.
    pose proof (cochran_rank_idempotent A hsum hr) as hi.
    exact (hi, cochran_one A hs hi hsum).
  Qed.

End CochranRank.
