(** Rank–nullity. Eliminate [A]: [E A] is pivoted, PivotedBases gives
    bases of its kernel and its image whose lengths add to the number
    of columns, and [E] changes neither the kernel nor, up to [E⁻¹],
    the image. So every matrix over a decidable field with decidable
    paths has computed bases of its kernel and its image, the rank is
    the length of the second, and by Dimension's [has_dim_unique] any
    dimensions of the kernel and the image add to [n]: the fundamental
    theorem of linear maps on [Fⁿ]. Left multiplication by an
    invertible matrix keeps the rank.
    Original over section 11's Elimination, Dimension and PivotedBases;
    the statements are Axler, Linear Algebra Done Right, 4th ed. (2024),
    3.21 (p. 62), and Treil, Linear Algebra Done Wrong (version of
    2017-09-04), chapter 2, Theorem 7.2 (p. 64), whose proofs are not
    followed.
    Contents:
    1. Kernels and images under an invertible matrix
    2. Bases of any matrix
    3. Rank–nullity
    4. Over the two-element field
    Layer: LinearAlgebra.
    Dependencies: VectorSpace, LinearMap, Echelon, Elimination,
    Dimension, PivotedBases; Algebra KernelImage, Module, ModuleHom,
    FreeModule, Matrix, MatrixRing; Hierarchy Operations, Notations,
    Monoid, Group, Ring, Field, DecField, FinSets; HoTT Basics, Types,
    Truncations, Spaces.Nat.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations
  Monoid Group Ring Field DecField.
From Quince.Algebra Require Import KernelImage Module ModuleHom FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import VectorSpace LinearMap Echelon Elimination Dimension
  PivotedBases.

Local Open Scope hierarchy_scope.

Section RankNullity.

  Context `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}.

  (** * 1. Kernels and images under an invertible matrix *)

  Section Invertible.

    Context {m n : nat} (E E' : matrix (R := F) m m) (e : matrix_inverse E E')
      (A : matrix (R := F) m n).

    Lemma kernel_mult_iff (v : fvec n)
      : kernel (eB := 0) (matrix_apply A) v <-> kernel (eB := 0) (matrix_apply (matrix_mult E A)) v.
    Proof.
      unfold kernel; split; intro k.
      - exact (matrix_apply_mult _ _ _ @ ap (matrix_apply E) k @ modulehom_zero (matrix_apply E)).
      - refine ((matrix_inverse_apply E E' e _)^ @ _).
        exact (ap (matrix_apply E') ((matrix_apply_mult _ _ _)^ @ k)
                 @ modulehom_zero (matrix_apply E')).
    Qed.

    Lemma image_mult_iff (w : fvec m)
      : image (matrix_apply A) (matrix_apply E' w) <-> image (matrix_apply (matrix_mult E A)) w.
    Proof.
      split; intro s; strip_truncations; destruct s as [v s]; refine (tr (v; _)).
      - exact (matrix_apply_mult _ _ _ @ ap (matrix_apply E) s
                 @ matrix_inverse_apply E' E (snd e, fst e) w).
      - exact ((matrix_inverse_apply E E' e _)^ @ ap (matrix_apply E')
                 ((matrix_apply_mult _ _ _)^ @ s)).
    Qed.

  End Invertible.

  (** * 2. Bases of any matrix *)

  Definition bases {m n : nat} (A : matrix (R := F) m n) : matrix_bases A.
  Proof.
    destruct (elimination_pivoted A) as [E [[E' e] [p hp]]].
    destruct (pivoted_bases (matrix_mult E A) p) as [d r s us bu xs bx].
    refine (Build_matrix_bases _ _ A d r s us _ (fun j => matrix_apply E' (xs j)) _).
    - exact (is_basis_iff _ _ (fun v => iff_inverse (kernel_mult_iff E E' e A v)) us bu).
    - refine (is_basis_iff _ _ _ _ (is_basis_invertible E' E (snd e, fst e) _ xs bx)).
      intro w. refine (iff_compose (iff_inverse (image_mult_iff E E' e A _)) _).
      exact (transport (fun y => image (matrix_apply A) y <-> _)
               (matrix_inverse_apply E E' e w)^ (idmap, idmap)).
  Defined. (* data: the bases and their counts are computed *)

  Definition matrix_rank {m n : nat} (A : matrix (R := F) m n) : nat := mb_rank _ (bases A).

  Definition matrix_nullity {m n : nat} (A : matrix (R := F) m n) : nat
    := mb_nullity _ (bases A).

  Lemma has_dim_image {m n : nat} (A : matrix (R := F) m n)
    : has_dim (image (matrix_apply A)) (matrix_rank A).
  Proof. exact (tr (_; mb_image_basis _ (bases A))). Qed.

  Lemma has_dim_kernel {m n : nat} (A : matrix (R := F) m n)
    : has_dim (kernel (eB := 0) (matrix_apply A)) (matrix_nullity A).
  Proof. exact (tr (_; mb_kernel_basis _ (bases A))). Qed.

  (** * 3. Rank–nullity *)

  Theorem nullity_plus_rank {m n : nat} (A : matrix (R := F) m n)
    : (matrix_nullity A + matrix_rank A = n)%nat.
  Proof. exact (mb_sum _ (bases A)). Qed.

  Theorem rank_nullity {m n : nat} (A : matrix (R := F) m n) (dk dr : nat)
    (hk : has_dim (kernel (eB := 0) (matrix_apply A)) dk) (hr : has_dim (image (matrix_apply A)) dr)
    : (dk + dr = n)%nat.
  Proof.
    refine (ap011 nat_add (has_dim_unique _ _ _ hk (has_dim_kernel A))
              (has_dim_unique _ _ _ hr (has_dim_image A)) @ nullity_plus_rank A).
  Qed.

  Lemma rank_le_cols {m n : nat} (A : matrix (R := F) m n) : (matrix_rank A <= n)%nat.
  Proof. rewrite <- (nullity_plus_rank A). exact (leq_add_l _ _). Qed.

  Theorem rank_mult_invertible {m n : nat} (E E' : matrix (R := F) m m) (e : matrix_inverse E E')
    (A : matrix m n) : matrix_rank (matrix_mult E A) = matrix_rank A.
  Proof.
    refine (has_dim_unique _ _ _ (has_dim_image _) _).
    refine (Trunc_functor (-1) (fun b => (_; is_basis_iff _ _ _ _ b.2))
              (has_dim_invertible E E' e _ _ (has_dim_image A))).
    exact (image_mult_iff E E' e A).
  Qed.

End RankNullity.

(** * 4. Over the two-element field

    The matrix of ones has rank [1] and nullity [1]; the identity has
    rank [2]. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool inv_bool
    isdecfield_bool.

  Example rank_bool_ones `{Funext}
    : (matrix_rank (F := Bool) (fun (_ _ : Fin 2) => true),
       matrix_nullity (F := Bool) (fun (_ _ : Fin 2) => true)) = (1, 1)%nat
    := idpath.

  Example rank_bool_identity `{Funext} : matrix_rank (F := Bool) (identity_matrix 2) = 2%nat
    := idpath.

End Bool.
