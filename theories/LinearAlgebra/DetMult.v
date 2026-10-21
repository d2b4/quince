(** The determinant is multiplicative. Permuting the rows of [A] by
    [t] multiplies its determinant by the sign of [t]: reindex the
    Leibniz sum along [s ↦ s ∘ t]. For a product, each entry of
    [A B] is a sum, so each Leibniz product is a product of sums;
    expanding it over the maps [f : Fin n -> Fin n] and exchanging the
    two sums gives [det (A B) = Σ_f (Π_i A_{i, f i}) · det B_f], where
    [B_f] has rows [B_{f i}]. A map [f] that is not injective repeats a
    row of [B_f], so its term vanishes; the injective ones are the
    permutations [t], with [det B_t = sign t · det B], and the sum
    becomes [det A · det B]. This holds over any commutative ring.

    Original over section 11's Determinant and FunSum; the statement
    shapes are Mathlib's [Matrix.det_permute] and [Matrix.det_mul].

    Contents:
    1. Permuting rows
    2. The determinant of a product
    3. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: PermSum, Determinant, FunSum; Algebra SymmetricGroup,
    Matrix, CRingTactic; Combinatorics ListSum, FiniteSum,
    FiniteSumTypes, FiniteSumRing, FinInjective; Hierarchy Operations, Notations, Monoid, Ring; HoTT
    Basics, Types, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumTypes FiniteSumRing FinInjective.
From Quince.Algebra Require Import SymmetricGroup Matrix CRingTactic.
From Quince.LinearAlgebra Require Import PermSum Determinant FunSum.

Local Open Scope hierarchy_scope.

Section DetMult.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  #[local] Instance iscommutativemonoid_plus_detmult : IsCommutativeMonoid (A := R) plus zero
    := iscommutativemonoid_isabgroup.

  (** * 1. Permuting rows *)

  Definition equiv_perm_mult_r {n : nat} (t : perm (Fin n)) : perm (Fin n) <~> perm (Fin n).
  Proof.
    snapply equiv_adjointify.
    - exact (fun s => perm_op s t).
    - exact (fun s => perm_op s (perm_inv t)).
    - intro s. apply path_perm. intro x. exact (ap s (eissect t x)).
    - intro s. apply path_perm. intro x. exact (ap s (eisretr t x)).
  Defined. (* data: its value is computed with *)

  Example equiv_perm_mult_r_apply {n : nat} (t s : perm (Fin n)) (x : Fin n)
    : equiv_perm_mult_r t s x = s (t x) := idpath.

  Theorem det_permute_rows {n : nat} (A : matrix (R := R) n n) (t : perm (Fin n))
    : det (fun i => A (t i)) = sign_ring t * det A.
  Proof.
    unfold det. refine (_ @ (fsum_mult_l _ _)^).
    refine ((fsum_equiv (equiv_perm_mult_r t) _)^ @ _).
    apply fsum_ext. intro s. unfold leibniz_term.
    change (sign_ring (perm_op s t) * prod_fin n (fun i => A (t i) (s (t i)))
            = sign_ring t * (sign_ring s * prod_fin n (fun i => A i (s i)))).
    rewrite sign_ring_compose, (prod_fin_equiv n t (fun i => A i (s i))).
    cring_paths.
  Qed.

  (** * 2. The determinant of a product *)

  Lemma prod_fin_mult (n : nat) (f g : Fin n -> R)
    : prod_fin n (fun i => f i * g i) = prod_fin n f * prod_fin n g.
  Proof.
    exact (@FiniteSum.sum_fin_plus R mult one iscommutativemonoid_mult_iscommutativering n f g).
  Qed.

  Theorem det_mult {n : nat} (A B : matrix (R := R) n n)
    : det (matrix_mult A B) = det A * det B.
  Proof.
    transitivity (fsum (fun s : Fin n <~> Fin n => fsum (fun f : Fin n -> Fin n =>
        prod_fin n (fun i => A i (f i)) * (sign_ring s * prod_fin n (fun i => B (f i) (s i)))))).
    { apply fsum_ext. intro s. unfold leibniz_term.
      unfold matrix_mult.
      rewrite (prod_fin_ext n _ (fun i => fsum (fun l => A i l * B l (s i)))
                 (fun i => (fsum_fin n (fun l => A i l * B l (s i)))^)).
      rewrite prod_fsum.
      refine (fsum_mult_l _ _ @ fsum_ext _ _ _). intro f.
      rewrite prod_fin_mult. cring_paths. }
    rewrite fsum_swap.
    transitivity (fsum (fun f : Fin n -> Fin n =>
                          prod_fin n (fun i => A i (f i)) * det (fun i => B (f i)))).
    { apply fsum_ext. intro f. exact (fsum_mult_l _ _)^. }
    rewrite fsum_injective.
    - refine (fsum_ext _ (fun t => (sign_ring t * prod_fin n (fun i => A i (t i))) * det B) _
                @ (fsum_mult_r _ _)^).
      intro t. rewrite (det_permute_rows B t). cring_paths.
    - intros f ni. destruct (fin_injective_dec f) as [inj | [x [y [p q]]]]; [elim (ni inj) |].
      rewrite (det_repeated_row x y q (fun i => B (f i)) (fun j => ap (fun k => B k j) p)).
      exact (ring_mult_0_r _).
  Qed.

End DetMult.

(** * 3. Over the two-element field

    [[1, 1], [0, 1]] squared is the identity, and both sides of
    [det (A A) = det A * det A] compute to [1]. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool
    iscommutativering_bool.

  Definition unipotent_bool' : matrix (R := Bool) 2 2
    := fun i j => match i, j with inr _, inl _ => false | _, _ => true end.

  Example det_mult_bool `{Funext}
    : det (matrix_mult unipotent_bool' unipotent_bool') = true
    := idpath.

End Bool.
