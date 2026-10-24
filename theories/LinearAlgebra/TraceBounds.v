(** Bounds on a matrix's action over an ordered field, by its trace
    norm [tr(Cᵀ C)], the sum of the squares of its entries. Row by row,
    Cauchy–Schwarz gives [|C w|² ≤ tr(Cᵀ C) |w|²]; so an invertible [B]
    with inverse [C] has [|v|² ≤ tr(Cᵀ C) |B v|²], and
    [vᵀ A v ≤ (1 + tr(Aᵀ A)) |v|²], from [0 ≤ |v - A v|²]. A positive
    semidefinite [B] has [|B v|² ≤ (1 + tr(Bᵀ B)) vᵀ B v], from
    [0 ≤ q_B(c v - B v)] with [c = 1 + tr(Bᵀ B)]; no Cauchy–Schwarz for
    the semidefinite form is needed. Rayleigh uses these to find the
    largest eigenvalue of a real symmetric matrix.

    Original; the approximate-kernel bound is the argument of
    docs/hints/11-linear-algebra.md, not from a text.

    Contents:
    1. Bounds over an ordered field

    Layer: LinearAlgebra.
    Dependencies: Semidefinite, Symmetric, DotProduct, EuclideanNorm,
    LinearMap; Algebra Module, ModuleHom, FreeModule, Matrix, MatrixRing,
    MatrixTranspose, CRingTactic; Combinatorics ListSum, FiniteSum,
    FiniteSumRing; Hierarchy FinSets, Operations, Notations, Orders,
    Monoid, Ring, Field, OrderedRing, OrderedField, OrderedSquares; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders
  Monoid Ring Field OrderedRing OrderedField OrderedSquares.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing MatrixTranspose
  CRingTactic.
From Quince.LinearAlgebra Require Import LinearMap Symmetric DotProduct EuclideanNorm
  Semidefinite.

Local Open Scope hierarchy_scope.

(** * 1. Bounds over an ordered field *)

Section Bounds.

  Context `{Funext} {F : Type} `{IsOrderedField F}.

  Theorem dot_apply_le_trace {m n : nat} (C : matrix (R := F) m n) (w : fvec n)
    : dot (matrix_apply C w) (matrix_apply C w) ≤ matrix_trace (gram C) * dot w w.
  Proof.
    unfold matrix_trace, gram, matrix_mult, matrix_transpose.
    rewrite (sum_fin_swap n m (fun j i => C i j * C i j)), sum_fin_mult_r.
    apply sum_fin_le; intro i. exact (cauchy_schwarz (C i) w).
  Qed.

  Lemma dot_self_pos {n : nat} (v : fvec (R := F) n) (hv : v <> 0) : 0 < dot v v.
  Proof.
    destruct (ordered_field_trichotomy 0 (dot v v)) as [[l | e] | l].
    - exact l.
    - elim (hv (dot_self_zero v e^)).
    - elim (strict_ordered_ring_lt_not_le _ _ l (dot_self_nonneg v)).
  Qed.

  Lemma div_le_of_le_mult (q c s : F) (hs : 0 < s) (h : q ≤ c * s) : q / s ≤ c.
  Proof.
    pose proof (mult_le_r (/ s) _ _ (strict_ordered_ring_lt_le _ _ (inv_pos s hs)) h) as h1.
    assert (e : c * s * / s = c * (s / s)) by cring_paths.
    rewrite e, (decfield_mult_inv s (fun z => ne_of_lt _ _ hs z^)),
      (monoid_unit_r (op := mult) c) in h1.
    exact h1.
  Qed.

  Lemma le_mult_of_div_le (q c s : F) (hs : 0 < s) (h : q / s ≤ c) : q ≤ c * s.
  Proof.
    pose proof (mult_le_r s _ _ (strict_ordered_ring_lt_le _ _ hs) h) as h1.
    assert (e : q / s * s = q * (s / s)) by cring_paths.
    rewrite e, (decfield_mult_inv s (fun z => ne_of_lt _ _ hs z^)),
      (monoid_unit_r (op := mult) q) in h1.
    exact h1.
  Qed.

  Lemma trace_gram_nonneg {m n : nat} (C : matrix (R := F) m n) : 0 ≤ matrix_trace (gram C).
  Proof.
    unfold matrix_trace, gram, matrix_mult, matrix_transpose.
    apply sum_fin_nonneg; intro j. apply sum_fin_nonneg; intro i. exact (square_nonneg _).
  Qed.

  Corollary inverse_bounded_below {n : nat} (B C : matrix (R := F) n n) (e : matrix_inverse B C)
    (v : fvec n) : dot v v ≤ matrix_trace (gram C) * dot (matrix_apply B v) (matrix_apply B v).
  Proof.
    refine (transport (fun x => dot x x ≤ _) _ (dot_apply_le_trace C (matrix_apply B v))).
    exact ((matrix_apply_mult C B v)^ @ ap (fun X => matrix_apply X v) (snd e)
           @ matrix_apply_identity v).
  Qed.

  Lemma quad_form_le_trace {n : nat} (A : matrix (R := F) n n) (v : fvec n)
    : quad_form A v ≤ (1 + matrix_trace (gram A)) * dot v v.
  Proof.
    pose proof (dot_apply_le_trace A v) as h1.
    pose proof (dot_self_nonneg (v - matrix_apply A v)) as h2.
    rewrite dot_plus_l, !dot_plus_r, !dot_neg_l, !dot_neg_r, (dot_comm (matrix_apply A v) v)
      in h2.
    pose proof (trace_gram_nonneg A) as ht. pose proof (dot_self_nonneg v) as hs.
    unfold quad_form.
    set (s := dot v v) in *. set (q := dot v (matrix_apply A v)) in *.
    set (p := dot (matrix_apply A v) (matrix_apply A v)) in *.
    set (t := matrix_trace (gram A)) in *.
    (* [2 ((1 + t) s - q) = |v - A v|² + (t s - |A v|²) + (1 + t) s]. *)
    apply le_of_sub_nonneg, (nonneg_of_mult_pos_l (1 + 1)).
    { exact (plus_pos_nonneg _ _ strict_ordered_ring_zero_lt_one
               (strict_ordered_ring_lt_le _ _ strict_ordered_ring_zero_lt_one)). }
    assert (eq : (1 + 1) * ((1 + t) * s - q)
                 = (s + - q + (- q + - - p)) + (t * s - p) + (s + t * s)) by cring_paths.
    rewrite eq.
    exact (ordered_ring_plus_nonneg _ _ (ordered_ring_plus_nonneg _ _ h2 (sub_nonneg_of_le _ _ h1))
             (ordered_ring_plus_nonneg _ _ hs (ordered_ring_mult_nonneg _ _ ht hs))).
  Qed.

  Theorem psd_apply_le_quad {n : nat} (B : matrix (R := F) n n) (hB : matrix_psd B)
    (v : fvec n)
    : dot (matrix_apply B v) (matrix_apply B v) ≤ (1 + matrix_trace (gram B)) * quad_form B v.
  Proof.
    set (c := 1 + matrix_trace (gram B)).
    (* [0 ≤ q_B(c v - B v) = c² q_B(v) - 2 c |B v|² + q_B(B v)], as [B] is symmetric. *)
    pose proof (snd hB (scalar c v - matrix_apply B v)) as h0. unfold quad_form in h0.
    rewrite (modulehom_minus (matrix_apply B)), (modulehom_scalar (matrix_apply B)) in h0.
    rewrite dot_plus_l, !dot_plus_r, !dot_neg_l, !dot_neg_r, !dot_scalar_l, !dot_scalar_r in h0.
    pose proof (dot_matrix_apply B v (matrix_apply B v)) as hsym. rewrite (fst hB) in hsym.
    rewrite <- hsym in h0.
    pose proof (quad_form_le_trace B (matrix_apply B v)) as hr. unfold quad_form in hr |- *.
    fold c in hr. pose proof (trace_gram_nonneg B) as ht.
    set (q := dot v (matrix_apply B v)) in *.
    set (p := dot (matrix_apply B v) (matrix_apply B v)) in *.
    set (r := dot (matrix_apply B v) (matrix_apply B (matrix_apply B v))) in *.
    apply le_of_sub_nonneg, (nonneg_of_mult_pos_l c).
    { exact (plus_pos_nonneg _ _ strict_ordered_ring_zero_lt_one ht). }
    assert (eq : c * (c * q - p) = (c * (c * q) - c * p + (- (c * p) - - r)) + (c * p - r))
      by cring_paths.
    rewrite eq. exact (ordered_ring_plus_nonneg _ _ h0 (sub_nonneg_of_le _ _ hr)).
  Qed.

End Bounds.
