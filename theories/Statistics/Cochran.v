(** Cochran's theorems I and II for real symmetric matrices. Let
    [A₁, …, A_k] be symmetric [n × n] matrices with sum [M]
    ([hsum], entrywise). Then any two of
    (a) [M] is idempotent,
    (b) every [Aᵢ] is idempotent,
    (c) [Aᵢ Aⱼ = 0] for [i ≠ j]
    imply the third: (a), (b) give (c) for symmetric [M]
    ([cochran_orthogonal]); (b), (c) give (a) ([cochran_idempotent_sum]);
    (a), (c) give (b) ([cochran_idempotent_terms]). With [M = I], (c)
    is Theorem I ([cochran_one]).

    (a), (b) ⇒ (c) without diagonalising: for [z = Aⱼ x], the
    quadratic form of [M] at [z] is [Σᵢ |Aᵢ z|²], at most [|z|²]
    (SymmetricIdempotent), while [|Aⱼ z|² = |z|²]; so the other terms
    vanish and [Aᵢ Aⱼ x = 0]. (b), (c) ⇒ (a) expands [M M]. (a), (c) ⇒
    (b): [Aᵢ M = Aᵢ²], so [Aᵢ³ = Aᵢ²], and a symmetric matrix with that
    property is idempotent ([idempotent_of_cube]).

    Original; following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), Theorems 5.10 and 5.11, pp. 430–432, read on the
    rendered pages. Gentle proves Theorem 5.10 by diagonalising [Aⱼ];
    the quadratic-form argument here needs no spectral theorem.

    Contents:
    1. Sums of matrices
    2. (a) and (b) give (c); Theorem I
    3. (b) and (c) give (a)
    4. (a) and (c) give (b)

    Layer: Statistics.
    Dependencies: LinearAlgebra SymmetricIdempotent, EuclideanNorm,
    DotProduct, Symmetric; Algebra MatrixTranspose, MatrixRing, Matrix,
    FreeModule, Module; Combinatorics FiniteSumRing, FiniteSum, ListSum;
    Numbers Linarith; Reals Axioms, Derived, Ring, Order; Hierarchy
    FinSets, Operations, Notations, Monoid, Group, Ring, OrderedRing;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Group Ring OrderedRing.
From Quince.Reals Require Import Axioms Derived Ring Order.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.LinearAlgebra Require Import Symmetric DotProduct EuclideanNorm SymmetricIdempotent.

Local Open Scope hierarchy_scope.

Section Cochran.

  Context `{Funext}.

  (** * 1. Sums of matrices *)

  (** Non-negative terms whose sum is at most the [j]-th vanish off [j]. *)
  Lemma sum_fin_others_zero {k : nat} (f : Fin k -> R) (hf : forall l, 0 ≤ f l) (j : Fin k)
    (h : sum_fin k f ≤ f j) (i : Fin k) (hij : i <> j)
    : f i = 0.
  Proof.
    pose (g := fun l => f l - f j * kronecker k j l).
    assert (hg : forall l, 0 ≤ g l).
    { intros l. unfold g. destruct (dec (l = j)) as [e | ne].
      - destruct e. rewrite kronecker_refl. assert (e : f l - f l * 1 = 0) by ring_paths.
        rewrite e. exact (Rle_refl 0).
      - rewrite (kronecker_neq k j l (fun e => ne e^)).
        assert (e : f l - f j * 0 = f l) by ring_paths. rewrite e. exact (hf l). }
    assert (s : sum_fin k g = sum_fin k f - f j).
    { unfold g. rewrite <- sum_fin_minus. apply ap.
      exact (ap neg (sum_kronecker k (fun _ => f j) j)). }
    pose proof (sum_fin_nonneg k g hg) as s0.
    assert (z : sum_fin k g = 0) by (rewrite s in s0 |- *; linarith).
    pose proof (sum_fin_nonneg_zero k g hg z i) as gi. unfold g in gi.
    rewrite (kronecker_neq k j i (fun e => hij e^)) in gi.
    assert (e : f i - f j * 0 = f i) by ring_paths. rewrite e in gi. exact gi.
  Qed.

  Context {k n : nat} (A : Fin k -> matrix (R := R) n n) (M : matrix (R := R) n n)
    (hsum : forall u v, sum_fin k (fun i => A i u v) = M u v)
    (hs : forall i, matrix_symmetric (A i)).

  Lemma mult_sum_l (B : matrix (R := R) n n) (u v : Fin n)
    : matrix_mult M B u v = sum_fin k (fun i => matrix_mult (A i) B u v).
  Proof.
    unfold matrix_mult.
    rewrite (sum_fin_ext n _ (fun l => sum_fin k (fun i => A i u l * B l v))
               (fun l => ap (fun m => m * B l v) (hsum u l)^ @ sum_fin_mult_r _ _ _)).
    exact (sum_fin_swap n k _).
  Qed.

  Lemma mult_sum_r (B : matrix (R := R) n n) (u v : Fin n)
    : matrix_mult B M u v = sum_fin k (fun i => matrix_mult B (A i) u v).
  Proof.
    unfold matrix_mult.
    rewrite (sum_fin_ext n _ (fun l => sum_fin k (fun i => B u l * A i l v))
               (fun l => ap (fun m => B u l * m) (hsum l v)^ @ sum_fin_mult_l _ _ _)).
    exact (sum_fin_swap n k _).
  Qed.

  (** [xᵀ M x = Σᵢ xᵀ Aᵢ x]. *)
  Lemma quad_sum (x : fvec (R := R) n)
    : dot x (matrix_apply M x) = sum_fin k (fun i => dot x (matrix_apply (A i) x)).
  Proof.
    unfold dot, matrix_apply.
    rewrite (sum_fin_ext n _
               (fun u => sum_fin k (fun i => x u * sum_fin n (fun l => A i u l * x l)))).
    - exact (sum_fin_swap n k _).
    - intros u. rewrite <- sum_fin_mult_l. apply ap.
      rewrite (sum_fin_ext n _ (fun l => sum_fin k (fun i => A i u l * x l))
                 (fun l => ap (fun m => m * x l) (hsum u l)^ @ sum_fin_mult_r _ _ _)).
      exact (sum_fin_swap n k _).
  Qed.

  (** * 2. (a) and (b) give (c); Theorem I *)

  Theorem cochran_orthogonal (hi : forall i, idempotent (A i)) (hM : matrix_symmetric M)
    (hMi : idempotent M) (i j : Fin k) (hij : i <> j) (u v : Fin n)
    : matrix_mult (A i) (A j) u v = 0.
  Proof.
    rewrite <- matrix_apply_fbasis_at, matrix_apply_mult.
    pose (z := matrix_apply (A j) (fbasis n v)). change (matrix_apply (A i) z u = 0).
    pose (f := fun l => dot (matrix_apply (A l) z) (matrix_apply (A l) z)).
    assert (hz : matrix_apply (A j) z = z) by exact (apply_idempotent (A j) (hi j) _).
    assert (h : sum_fin k f ≤ f j).
    { unfold f. rewrite hz.
      rewrite <- (sum_fin_ext k _ _ (fun l => quad_form_idempotent (A l) (hs l) (hi l) z)),
        <- quad_sum, (quad_form_idempotent M hM hMi z).
      exact (idempotent_contract M hM hMi z). }
    pose proof (sum_fin_others_zero f (fun l => dot_self_nonneg _) j h i hij) as fi.
    exact (ap10 (dot_self_zero _ fi) u).
  Qed.

  (** * 3. (b) and (c) give (a) *)

  Theorem cochran_idempotent_sum (hi : forall i, idempotent (A i))
    (hc : forall i j, i <> j -> forall u v, matrix_mult (A i) (A j) u v = 0)
    : idempotent M.
  Proof.
    apply path_forall; intro u. apply path_forall; intro v.
    rewrite mult_sum_r, <- hsum. apply sum_fin_ext. intros i.
    rewrite mult_sum_l. rewrite (sum_fin_single _ _ i (fun j ne => hc j i ne u v)).
    exact (ap10 (ap10 (hi i) u) v).
  Qed.

  (** * 4. (a) and (c) give (b) *)

  Theorem cochran_idempotent_terms (hMi : idempotent M)
    (hc : forall i j, i <> j -> forall u v, matrix_mult (A i) (A j) u v = 0) (i : Fin k)
    : idempotent (A i).
  Proof.
    pose (P := A i).
    assert (hPM : matrix_mult P M = matrix_mult P P).
    { apply path_forall; intro u. apply path_forall; intro v.
      rewrite mult_sum_r.
      exact (sum_fin_single _ _ i (fun j ne => hc i j (fun e => ne e^) u v)). }
    apply (idempotent_of_cube P (hs i)).
    refine (ap (matrix_mult P) hPM^ @ matrix_mult_assoc _ _ _ @ ap (fun B => matrix_mult B M) hPM^
            @ (matrix_mult_assoc _ _ _)^ @ ap (matrix_mult P) hMi @ hPM).
  Qed.

End Cochran.

Section CochranOne.

  Context `{Funext}.

  (** Theorem I: symmetric idempotent [A₁, …, A_k] summing to [I] have
      [Aᵢ Aⱼ = 0] for [i ≠ j]. *)
  Theorem cochran_one {k n : nat} (A : Fin k -> matrix (R := R) n n)
    (hs : forall i, matrix_symmetric (A i)) (hi : forall i, idempotent (A i))
    (hsum : forall u v, sum_fin k (fun i => A i u v) = identity_matrix n u v)
    (i j : Fin k) (hij : i <> j) (u v : Fin n)
    : matrix_mult (A i) (A j) u v = 0.
  Proof.
    exact (cochran_orthogonal A _ hsum hs hi (symmetric_identity n) (idempotent_identity n)
             i j hij u v).
  Qed.

End CochranOne.
