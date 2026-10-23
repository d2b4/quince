(** The top coefficients of the characteristic polynomial. In the
    Leibniz sum of [x I − A] the term of a permutation [σ] is a product
    whose factor at a fixed point of [σ] is a linear factor and whose
    factor elsewhere is a constant, so the term has degree at most the
    number of fixed points. A permutation other than the identity moves
    some [i], and then moves [σ i] too, so it has at most [n − 2] fixed
    points. Hence for [n = d + 1] the coefficients of [charpoly A] from
    [d] on are those of the identity's term, the product
    [Π (x − Aᵢᵢ)] of section 11's LinearFactors: [charpoly A] is monic
    of degree [n], and its coefficient at [n − 1] is [− trace A].

    Original over section 11's Determinant and CharPoly; the statement
    shapes are Mathlib's [Matrix.charpoly_sub_diagonal_degree_lt],
    [Matrix.charpoly_monic], [Matrix.charpoly_natDegree_eq_dim] and
    [Matrix.trace_eq_neg_charpoly_coeff] (Mathlib, commit
    56a005855ea17e0b0958f73ec801ae140b0a1679,
    [LinearAlgebra.Matrix.Charpoly.Coeff]), whose proof also counts
    the fixed points.

    Contents:
    1. Fixed points
    2. The degree of a Leibniz term
    3. The top coefficients

    Layer: LinearAlgebra.
    Dependencies: PermSum, Determinant, CharPoly, LinearFactors;
    Algebra SymmetricGroup, Sign, Matrix, MatrixTranspose, Polynomial,
    PolyRing, PolyDegree, PolyRoots, CRingTactic; Combinatorics ListSum,
    FiniteSum, FinInjective, SimpleGraph, FinSubsets; Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Spaces.Nat,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum FinInjective SimpleGraph FinSubsets.
From Quince.Algebra Require Import SymmetricGroup Sign Matrix MatrixTranspose Polynomial PolyRing
  PolyDegree PolyRoots CRingTactic.
From Quince.LinearAlgebra Require Import PermSum Determinant CharPoly LinearFactors.

Local Open Scope hierarchy_scope.

(** * 1. Fixed points *)

Definition fixed_points {n : nat} (s : perm (Fin n)) : Fin n -> Bool
  := fun k => if dec_paths (s k) k then true else false.

(** The transposition of the two places of [Fin 3] fixes the third. *)
Example fixed_points_swap `{Funext}
  : subset_size (fixed_points (swap (fin_zero : Fin 3) (fsucc fin_zero))) = 1
  := idpath.

Lemma fixed_points_le `{Funext} {n : nat} (s : perm (Fin n)) (ne : s <> perm_id)
  : (subset_size (fixed_points s) + 2 <= n)%nat.
Proof.
  destruct (fin_forall_dec (fun i => s i = i) (fun i => dec_paths _ _)) as [a | [i q]].
  - elim (ne (path_perm (g := perm_id) a)).
  - pose (moved := fun k => negb (fixed_points s k)).
    assert (hm : forall k, s k <> k -> moved k = true).
    { intros k qk. unfold moved, fixed_points. destruct (dec_paths (s k) k) as [e | _].
      - elim (qk e).
      - reflexivity. }
    pose proof (two_le_subset_size moved (hm i q) (hm (s i) (fun e => q (equiv_inj s e)))
                  (fun e => q e^)) as two.
    refine (transport (fun m => (_ <= m)%nat)
              (subset_size_split (fun _ => true) (fixed_points s) @ subset_size_full n) _).
    exact (nat_add_l_monotone _ two).
Qed.

(** * 2. The degree of a Leibniz term *)

Section Degree.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Local Notation P := (poly (R := R)).

  Lemma deg_lt_charmatrix_entry {n : nat} (A : matrix (R := R) n n) (s : perm (Fin n)) (k : Fin n)
    : deg_lt (charmatrix A k (s k)) (S (bool_nat (fixed_points s k))).
  Proof.
    unfold fixed_points. destruct (dec_paths (s k) k) as [e | q].
    - refine (transport (fun j => deg_lt (charmatrix A k j) 2) e^ _).
      rewrite charmatrix_diag. exact (snd (ismonicdeg_linear_factor _)).
    - rewrite (charmatrix_off A k (s k) (fun e => q e^)). exact (deg_lt_neg _ _ (deg_lt_const _)).
  Qed.

  Lemma deg_lt_leibniz_term {n : nat} (A : matrix (R := R) n n) (s : perm (Fin n))
    : deg_lt (leibniz_term (charmatrix A) s) (S (subset_size (fixed_points s))).
  Proof.
    pose proof (deg_lt_prod_fin n _ _ (deg_lt_charmatrix_entry A s)) as h.
    unfold leibniz_term, sign_ring. destruct (sign s).
    - rewrite ring_neg_mult_l, monoid_unit_l. exact (deg_lt_neg _ _ h).
    - rewrite monoid_unit_l. exact h.
  Qed.

  (** * 3. The top coefficients *)

  #[local] Instance iscommutativemonoid_plus_charpoly_R : IsCommutativeMonoid (A := R) plus zero
    := iscommutativemonoid_isabgroup.

  #[local] Instance iscommutativemonoid_plus_charpoly_P : IsCommutativeMonoid (A := P) plus zero
    := iscommutativemonoid_isabgroup.

  Theorem charpoly_coeff_high {d : nat} (A : matrix (R := R) (S d) (S d)) (m : nat)
    (le : (d <= m)%nat)
    : pcoeff (charpoly A) m = pcoeff (prod_fin (S d) (fun i => linear_factor (A i i))) m.
  Proof.
    unfold charpoly, det.
    refine (fsum_hom (fun F => pcoeff F m) idpath (fun F G => pcoeff_plus F G m) _ @ _).
    refine (fsum_single _ perm_id _ @ _).
    - intros s ne. refine (deg_lt_pcoeff _ _ m (deg_lt_leibniz_term A s) _).
      pose proof (fixed_points_le s ne) as h. rewrite nat_add_comm in h.
      exact (leq_trans (leq_pred' h) le).
    - unfold leibniz_term, sign_ring. rewrite sign_id.
      exact (ap (fun F => pcoeff F m) (monoid_unit_l _ @ prod_fin_ext _ _ _ (charmatrix_diag A))).
  Qed.

  Theorem charpoly_monic {n : nat} (A : matrix (R := R) n n) : IsMonicDeg (charpoly A) n.
  Proof.
    destruct n as [| d].
    - refine (transport (fun F => IsMonicDeg F 0) _ ismonicdeg_one).
      refine ((det_identity 0)^ @ _). unfold charpoly. apply ap.
      funext i. destruct i.
    - destruct (ismonicdeg_prod_linear_factor (S d) (fun i => A i i)) as [top bound]. split.
      + exact (charpoly_coeff_high A (S d) (leq_succ_r (leq_refl d)) @ top).
      + intro k. exact (charpoly_coeff_high A _ _ @ bound k).
  Qed.

  Theorem charpoly_coeff_trace {d : nat} (A : matrix (R := R) (S d) (S d))
    : pcoeff (charpoly A) d = - matrix_trace A.
  Proof.
    exact (charpoly_coeff_high A d (leq_refl d) @ pcoeff_prod_linear_factor_next d _).
  Qed.

End Degree.
