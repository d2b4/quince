(** Back substitution. A square matrix is upper triangular when every
    entry below the diagonal is zero. Over a decidable field, an upper
    triangular [U] with non-zero diagonal has, for every [b], exactly
    one [x] with [U x = b]: its last coordinate is [b / U_nn], and the
    others solve the top left block against [b] less the last column
    times it. So [U] is invertible, its inverse is the matrix of the
    solution map, and both compute.

    The statements are those of
    UniMath.Algebra.GaussianElimination.Corollaries (Daniel Skantz,
    2022; [back_sub], [back_sub_inv0],
    [upper_triangular_right_inverse_construction]). The recursion on
    the size, peeling the last row and column, and the uniqueness are
    original; the inverse is two-sided at once through section 11's
    [matrix_inverse_of_equiv], where upstream builds a right inverse
    and argues for the left one separately.

    Contents:
    1. Upper triangular matrices
    2. Back substitution
    3. The inverse

    Layer: LinearAlgebra.
    Dependencies: LinearMap; Algebra FreeModule, Matrix, MatrixRing,
    CRingTactic; Hierarchy Operations, Notations, Monoid, Ring, Field;
    HoTT Basics, Types, Spaces.Nat, Spaces.Finite.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin Spaces.Finite.FinNat.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing CRingTactic.
From Quince.LinearAlgebra Require Import LinearMap.

Local Open Scope hierarchy_scope.

Section BackSubstitution.

  Context {F : Type} `{IsDecField F}.

  (** * 1. Upper triangular matrices *)

  Definition is_upper_triangular {n : nat} (U : matrix (R := F) n n) : Type
    := forall i j : Fin n, (fin_to_nat j < fin_to_nat i)%nat -> U i j = 0.

  Definition diagonal_nonzero {n : nat} (U : matrix (R := F) n n) : Type
    := forall i : Fin n, U i i <> 0.

  Example is_upper_triangular_zero (n : nat) : is_upper_triangular (fun (_ _ : Fin n) => 0)
    := fun _ _ _ => idpath.

  Definition matrix_top {n : nat} (U : matrix (R := F) (S n) (S n)) : matrix (R := F) n n
    := fun i j => U (inl i) (inl j).

  Example matrix_top_at {n : nat} (U : matrix (R := F) (S n) (S n)) (i j : Fin n)
    : matrix_top U i j = U (inl i) (inl j) := idpath.

  Lemma is_upper_triangular_top {n : nat} (U : matrix (R := F) (S n) (S n))
    (u : is_upper_triangular U) : is_upper_triangular (matrix_top U).
  Proof. intros i j q. exact (u (inl i) (inl j) q). Qed.

  Lemma diagonal_nonzero_top {n : nat} (U : matrix (R := F) (S n) (S n))
    (d : diagonal_nonzero U) : diagonal_nonzero (matrix_top U).
  Proof. intro i. exact (d (inl i)). Qed.

  (** The last row of an upper triangular matrix vanishes off the diagonal. *)
  Lemma upper_triangular_last {n : nat} (U : matrix (R := F) (S n) (S n))
    (u : is_upper_triangular U) (v : Fin (S n) -> F)
    : matrix_apply U v (inr tt) = U (inr tt) (inr tt) * v (inr tt).
  Proof.
    refine (ap (fun w => w + _) _ @ monoid_unit_l (op := plus) _).
    apply sum_fin_vanish. intro l.
    exact (ap (fun w => w * _) (u (inr tt) (inl l) (is_bounded_fin_to_nat l)) @ ring_mult_0_l _).
  Qed.

  (** * 2. Back substitution *)

  Fixpoint back_sub {n : nat} : matrix (R := F) n n -> (Fin n -> F) -> Fin n -> F
    := match n with
       | O => fun _ b => b
       | S n => fun U b =>
           let x := b (inr tt) / U (inr tt) (inr tt) in
           fun i => match i with
                    | inl i => back_sub (matrix_top U) (fun k => b (inl k) - U (inl k) (inr tt) * x) i
                    | inr _ => x
                    end
       end.

  Example back_sub_last {n : nat} (U : matrix (R := F) (S n) (S n)) (b : Fin (S n) -> F)
    : back_sub U b (inr tt) = b (inr tt) / U (inr tt) (inr tt) := idpath.

  Lemma field_div_cancel (u b : F) (h : u <> 0) : u * (b / u) = b.
  Proof.
    refine (_ @ ap (mult b) (decfield_mult_inv u h) @ monoid_unit_r (op := mult) b).
    cring_paths.
  Qed.

  Lemma field_div_unique (u b x : F) (h : u <> 0) (e : u * x = b) : x = b / u.
  Proof.
    refine ((monoid_unit_r (op := mult) x)^ @ ap (mult x) (decfield_mult_inv u h)^ @ _).
    refine (_ @ ap (fun w => w / u) e). cring_paths.
  Qed.

  Context `{Funext}.

  Theorem back_sub_spec {n : nat} (U : matrix (R := F) n n) (u : is_upper_triangular U)
    (d : diagonal_nonzero U) (b : Fin n -> F) : matrix_apply U (back_sub U b) = b.
  Proof.
    induction n as [| n IH].
    - apply path_forall. intros [].
    - pose (x := b (inr tt) / U (inr tt) (inr tt)).
      pose (b' := fun k => b (inl k) - U (inl k) (inr tt) * x).
      pose proof (IH (matrix_top U) (is_upper_triangular_top U u) (diagonal_nonzero_top U d) b')
        as IHb.
      apply path_forall. intros [i | []].
      + change (matrix_apply (matrix_top U) (back_sub (matrix_top U) b') i
                + U (inl i) (inr tt) * x = b (inl i)).
        refine (ap (fun w => w + _) (ap10 IHb i) @ _). clearbody x.
        change ((b (inl i) - U (inl i) (inr tt) * x) + U (inl i) (inr tt) * x = b (inl i)).
        cring_paths.
      + exact (upper_triangular_last U u _ @ field_div_cancel _ _ (d (inr tt))).
  Qed.

  Theorem back_sub_unique {n : nat} (U : matrix (R := F) n n) (u : is_upper_triangular U)
    (d : diagonal_nonzero U) (x b : Fin n -> F) (e : matrix_apply U x = b) : x = back_sub U b.
  Proof.
    revert x b e; induction n as [| n IH]; intros x b e.
    - apply path_forall. intros [].
    - assert (el : x (inr tt) = b (inr tt) / U (inr tt) (inr tt)).
      { apply field_div_unique; [exact (d (inr tt)) |].
        exact ((upper_triangular_last U u x)^ @ ap10 e (inr tt)). }
      apply path_forall. intros [i | []]; [| exact el].
      refine (ap10 (IH (matrix_top U) (is_upper_triangular_top U u) (diagonal_nonzero_top U d)
                     (fun k => x (inl k)) _ _) i).
      apply path_forall. intro k. rewrite <- el, <- (ap10 e (inl k)).
      change (matrix_apply (matrix_top U) (fun k => x (inl k)) k
              = (matrix_apply (matrix_top U) (fun k => x (inl k)) k + U (inl k) (inr tt) * x (inr tt))
                - U (inl k) (inr tt) * x (inr tt)).
      cring_paths.
  Qed.

  (** * 3. The inverse *)

  Definition isequiv_upper_triangular {n : nat} (U : matrix (R := F) n n)
    (u : is_upper_triangular U) (d : diagonal_nonzero U) : IsEquiv (matrix_apply U).
  Proof.
    snapply isequiv_adjointify.
    - exact (back_sub U).
    - exact (back_sub_spec U u d).
    - intro x. exact (back_sub_unique U u d x _ idpath)^.
  Defined.

  Theorem upper_triangular_inverse {n : nat} (U : matrix (R := F) n n)
    (u : is_upper_triangular U) (d : diagonal_nonzero U)
    : matrix_inverse U (matrix_of_hom (back_sub U)).
  Proof. exact (matrix_inverse_of_equiv U (IsEquiv0 := isequiv_upper_triangular U u d)). Qed.

End BackSubstitution.
