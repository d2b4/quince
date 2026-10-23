(** Non-zero kernel vectors. A pivoted matrix [U] with fewer pivots
    than columns sends some non-zero vector to zero. Peel the last
    column, as LinearSystem's [pivoted_solvable] does. If no row leads
    there, the column is free: give its unknown the value [1] and solve
    the first columns against the column negated, which vanishes from
    row [p] on. If row [r] leads there, the first columns have [r]
    pivots, fewer than their number, and a kernel vector of theirs
    extended by [0] is one of [U]. Elimination then splits every
    square matrix over a decidable field with decidable paths: it is
    invertible, or it has a non-zero kernel vector, and so its
    determinant is zero exactly when such a vector exists. The vector
    is computed.
    Original over section 11's Echelon, Elimination, Invertible,
    LinearSystem and DetInvertible; the statements are the textbook
    ones (a homogeneous system with more unknowns than pivots has a
    non-zero solution; Mathlib [Matrix.exists_mulVec_eq_zero_iff], commit
    56a005855ea17e0b0958f73ec801ae140b0a1679, for the shape of the
    determinant's case).
    Contents:
    1. Pivoted matrices
    2. Square matrices
    3. The determinant
    4. Over the two-element field
    Layer: LinearAlgebra.
    Dependencies: LinearMap, Echelon, ClearColumn, Elimination, BackSubstitution,
    Invertible, LinearSystem, Determinant, DetInvertible; Combinatorics
    FinSearch; Algebra Module, ModuleHom, FreeModule, Matrix, MatrixRing;
    Hierarchy Operations, Notations, Monoid, Group, Ring, Field,
    DecField; HoTT Basics, Types, Spaces.Nat, Spaces.Finite.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin Spaces.Finite.FinNat.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Field DecField.
From Quince.Combinatorics Require Import FinSearch.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import LinearMap Echelon ClearColumn Elimination
  BackSubstitution Invertible LinearSystem Determinant DetInvertible.

Local Open Scope hierarchy_scope.

Section KernelNonzero.

  Context `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}.

  (** A non-zero vector of the kernel of [A]. *)
  Definition kernel_nonzero {m n : nat} (A : matrix (R := F) m n) : Type
    := {v : fvec n & ((matrix_apply A v = 0) * (v <> 0))%type}.

  (** * 1. Pivoted matrices *)

  Definition pivoted_kernel_nonzero {m n : nat} (U : matrix (R := F) m n) (p : nat)
    `{!IsPivoted U p} (h : (p < n)%nat) : kernel_nonzero U.
  Proof.
    revert U p IsPivoted0 h. induction n as [| n IH]; intros U p hp h.
    - elim (not_lt_zero_r _ h).
    - destruct (search_fin _ (leading_last_dec U)) as [[r lr] | nl].
      + pose proof (lt_lt_leq_trans (pivoted_lead_lt U p r _ lr) (leq_pred' h)) as hr.
        destruct (IH (matrix_init U) (fin_to_nat r) (pivoted_init_last U p r lr) hr)
          as [v [e nv]].
        exists (fun j => match j with inl j => v j | inr _ => 0 end). split.
        * apply path_forall; intro i.
          change (matrix_apply (matrix_init U) v i + U i (inr tt) * 0 = 0).
          rewrite (ap10 e i), ring_mult_0_r. exact (monoid_unit_r (op := plus) _).
        * intro z. apply nv. apply path_forall; intro j. exact (ap10 z (inl j)).
      + pose proof (pivoted_init_nolast U p nl).
        destruct (pivoted_solvable (matrix_init U) p (fun i => - U i (inr tt))
                    (fun i q => ap neg (pivoted_zero (A := U) i q (inr tt))
                                  @ group_inv_unit (op := plus)))
          as [w e].
        exists (fun j => match j with inl j => w j | inr _ => 1 end). split.
        * apply path_forall; intro i.
          change (matrix_apply (matrix_init U) w i + U i (inr tt) * 1 = 0).
          rewrite (ap10 e i), (monoid_unit_r (op := mult)). exact (group_inv_l (op := plus) _).
        * intro z. exact (decfield_nontrivial (ap10 z (inr tt))).
  Defined. (* data: its value is computed with *)

  (** * 2. Square matrices *)

  Definition square_invertible_or_kernel {n : nat} (A : matrix (R := F) n n)
    : {B : matrix n n & matrix_inverse A B} + kernel_nonzero A.
  Proof.
    destruct (elimination_pivoted A) as [E [[E' e] [p hp]]].
    destruct (leq_dichotomy n p) as [h | h].
    - left. refine (matrix_mult (matrix_of_hom (back_sub (matrix_mult E A))) E; _).
      destruct (pivoted_full_upper (matrix_mult E A) p h) as [u d].
      refine (transport (fun X => matrix_inverse X _) _
                (matrix_inverse_mult _ _ E' E (upper_triangular_inverse _ u d) (snd e, fst e))).
      exact (matrix_mult_assoc _ _ _ @ ap (fun X => matrix_mult X A) (snd e)
               @ matrix_mult_identity_l A).
    - right. destruct (pivoted_kernel_nonzero (matrix_mult E A) p h) as [v [z nv]].
      refine (v; (_, nv)).
      refine ((matrix_apply_identity _)^ @ ap (fun X => matrix_apply X _) (snd e)^ @ _).
      refine (matrix_apply_mult _ _ _ @ ap (matrix_apply E') ((matrix_apply_mult _ _ _)^ @ z) @ _).
      exact (modulehom_zero (matrix_apply E')).
  Defined. (* data: its value is computed with *)

  (** An invertible matrix has no non-zero kernel vector. *)
  Lemma invertible_kernel_zero {n : nat} (A B : matrix (R := F) n n) (b : matrix_inverse A B)
    (v : fvec n) (z : matrix_apply A v = 0) : v = 0.
  Proof.
    refine ((matrix_apply_identity v)^ @ ap (fun X => matrix_apply X v) (snd b)^ @ _).
    exact (matrix_apply_mult _ _ _ @ ap (matrix_apply B) z @ modulehom_zero (matrix_apply B)).
  Qed.

  (** * 3. The determinant *)

  Theorem kernel_det_zero {n : nat} (A : matrix (R := F) n n) (k : kernel_nonzero A) : det A = 0.
  Proof.
    destruct (dec_paths (det A) 0) as [d | d]; [exact d |].
    destruct ((snd (invertible_iff_det_nonzero A)) d) as [B b].
    elim (snd k.2 (invertible_kernel_zero A B b k.1 (fst k.2))).
  Qed.

  Definition det_zero_kernel {n : nat} (A : matrix (R := F) n n) (d : det A = 0)
    : kernel_nonzero A.
  Proof.
    destruct (square_invertible_or_kernel A) as [[B b] | k]; [| exact k].
    elim (det_right_inverse_nonzero A B (fst b) d).
  Defined. (* data: its value is computed with *)

  Theorem det_zero_iff_kernel {n : nat} (A : matrix (R := F) n n)
    : det A = 0 <-> kernel_nonzero A.
  Proof. exact (det_zero_kernel A, kernel_det_zero A). Qed.

End KernelNonzero.

(** * 4. Over the two-element field

    The matrix of ones has the kernel vector [(1, 1)]: the second
    column is free and the first unknown solves [x + 1 = 0]. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool inv_bool
    isdecfield_bool.

  Example square_kernel_bool_ones `{Funext}
    : match square_invertible_or_kernel (F := Bool) (fun (_ _ : Fin 2) => true) with
      | inl _ => (false, false) | inr k => (k.1 (inl (inr tt)), k.1 (inr tt)) end = (true, true)
    := idpath.

  Example square_kernel_bool_identity `{Funext}
    : match square_invertible_or_kernel (F := Bool) (identity_matrix 2) with
      | inl _ => true | inr _ => false end = true
    := idpath.

End Bool.
