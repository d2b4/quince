(** The determinant by the Leibniz formula,
    [det A = Σ_σ sign σ · Π_i A_{i, σ i}], a sum over the permutations
    of [Fin n], which the kernel's [finite_aut] makes a finite type. The
    identity has determinant [1], and transposing keeps the
    determinant: reindex each product by [σ⁻¹] and the sum by
    inversion. The determinant is linear in each row, since each term
    is the row's entry times a product over the other rows. A zero row
    gives zero. Exchanging two rows changes the sign, by reindexing
    along [σ ↦ σ ∘ τ] for the transposition [τ]; with the two rows
    equal, the same reindexing pairs each even permutation's term with
    an odd one's, its negative, so a repeated row gives zero over any
    commutative ring.

    Original; the statement shapes are Mathlib's [Matrix.det_apply],
    [Matrix.det_one], [Matrix.det_transpose], [Matrix.det_updateRow_add],
    [Matrix.det_updateRow_smul], [Matrix.det_zero_of_row_eq] and
    [Matrix.det_permute].

    Contents:
    1. The Leibniz formula
    2. The identity
    3. The transpose
    4. Linearity in a row
    5. Exchanging and repeating rows
    6. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: PermSum; Algebra SymmetricGroup, Sign, FreeModule,
    Matrix, CRingTactic; Combinatorics ListSum, FiniteSum; Hierarchy
    Operations, Notations, Monoid, Ring; HoTT Basics, Types,
    Truncations, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import SymmetricGroup Sign FreeModule Matrix CRingTactic.
From Quince.LinearAlgebra Require Import PermSum.

Local Open Scope hierarchy_scope.

Section Determinant.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  #[local] Instance iscommutativemonoid_plus_det : IsCommutativeMonoid (A := R) plus zero
    := iscommutativemonoid_isabgroup.

  (** * 1. The Leibniz formula *)

  Definition leibniz_term {n : nat} (A : matrix (R := R) n n) (s : perm (Fin n)) : R
    := sign_ring s * prod_fin n (fun i => A i (s i)).

  Definition det {n : nat} (A : matrix (R := R) n n) : R
    := fsum (fun s : Fin n <~> Fin n => leibniz_term A s).

  Lemma fsum_scale {X : Type} `{Finite X} (c : R) (f : X -> R)
    : fsum (fun x => c * f x) = c * fsum f.
  Proof.
    pose proof (merely_equiv_fin X) as en. strip_truncations.
    exact (fsum_enum _ en _ @ (sum_fin_mult_l c _ _)^ @ ap (mult c) (fsum_enum _ en f)^).
  Qed.

  (** Right multiplication by a permutation [t] with [t ∘ t = 1] is an involution. *)
  Definition equiv_perm_op_r {n : nat} (t : perm (Fin n)) (h : forall x, t (t x) = x)
    : perm (Fin n) <~> perm (Fin n).
  Proof.
    refine (equiv_involution (fun s => perm_op s t) _).
    intro s. apply path_perm. intro x. exact (ap s (h x)).
  Defined.

  (** * 2. The identity *)

  Theorem det_identity (n : nat) : det (identity_matrix (R := R) n) = 1.
  Proof.
    unfold det. refine (fsum_single perm_id _ _ @ _).
    - intros s ne. unfold leibniz_term.
      destruct (fin_forall_dec (fun i => s i = i) (fun i => dec_paths _ _)) as [a | [i q]].
      + elim (ne (path_perm (g := perm_id) a)).
      + refine (ap (mult _) (prod_fin_zero n _ i _) @ ring_mult_0_r _).
        apply kronecker_neq. exact (fun e => q e^).
    - unfold leibniz_term, sign_ring. rewrite sign_id.
      refine (monoid_unit_l (op := mult) _ @ _).
      refine (prod_fin_ext n _ (fun _ => one) (fun i => kronecker_refl n i) @ _).
      exact (@sum_fin_zero R mult one iscommutativemonoid_mult_iscommutativering n).
  Qed.

  (** * 3. The transpose *)

  Theorem det_transpose {n : nat} (A : matrix (R := R) n n) : det (fun i j => A j i) = det A.
  Proof.
    unfold det.
    refine (_ @ fsum_equiv (equiv_involution (perm_inv (X := Fin n))
                             (fun s => path_perm (f := perm_inv (perm_inv s)) (g := s)
                                         (fun _ => idpath))) _).
    apply fsum_ext. intro s. unfold leibniz_term.
    refine (_ @ ap (fun w => w * _) (sign_ring_inv s)^).
    apply ap. refine ((prod_fin_equiv n (perm_inv s) _)^ @ _).
    apply prod_fin_ext. intro j. exact (ap (fun k => A k _) (eisretr s j)).
  Qed.

  (** * 4. Linearity in a row *)

  Lemma leibniz_term_pick {n : nat} (A : matrix (R := R) n n) (r : Fin n) (s : perm (Fin n))
    : leibniz_term A s = A r (s r) * (sign_ring s * prod_fin_rest n (fun i => A i (s i)) r).
  Proof.
    unfold leibniz_term. rewrite (prod_fin_pick n _ r). cring_paths.
  Qed.

  Theorem det_zero_row {n : nat} (A : matrix (R := R) n n) (r : Fin n) (z : forall j, A r j = 0)
    : det A = 0.
  Proof.
    refine (fsum_ext _ (fun _ => 0) _ @ fsum_zero). intro s.
    rewrite (leibniz_term_pick A r s), (z (s r)). exact (ring_mult_0_l _).
  Qed.

  Theorem det_row_plus {n : nat} (A B C : matrix (R := R) n n) (r : Fin n)
    (hr : forall j, A r j = B r j + C r j)
    (hB : forall i, i <> r -> A i = B i) (hC : forall i, i <> r -> A i = C i)
    : det A = det B + det C.
  Proof.
    refine (_ @ fsum_plus _ _). apply fsum_ext. intro s.
    rewrite (leibniz_term_pick A r s), (leibniz_term_pick B r s), (leibniz_term_pick C r s).
    rewrite (prod_fin_rest_ext n (fun i => B i (s i)) (fun i => A i (s i)) r
               (fun i q => ap10 (hB i q)^ _)).
    rewrite (prod_fin_rest_ext n (fun i => C i (s i)) (fun i => A i (s i)) r
               (fun i q => ap10 (hC i q)^ _)).
    rewrite (hr (s r)). exact (ring_distr_r _ _ _).
  Qed.

  Theorem det_row_scale {n : nat} (A B : matrix (R := R) n n) (r : Fin n) (c : R)
    (hr : forall j, A r j = c * B r j) (hB : forall i, i <> r -> A i = B i)
    : det A = c * det B.
  Proof.
    refine (_ @ fsum_scale c _). apply fsum_ext. intro s.
    rewrite (leibniz_term_pick A r s), (leibniz_term_pick B r s).
    rewrite (prod_fin_rest_ext n (fun i => B i (s i)) (fun i => A i (s i)) r
               (fun i q => ap10 (hB i q)^ _)).
    rewrite (hr (s r)). exact (sg_assoc (op := mult) _ _ _)^.
  Qed.

  (** * 5. Exchanging and repeating rows *)

  Section Exchange.

    Context {n : nat} (a b : Fin n) (q : a <> b).

    Local Notation t := (swap a b).

    Lemma sign_ring_swap_r (s : perm (Fin n)) : sign_ring (perm_op s t) = - sign_ring s.
    Proof.
      rewrite sign_ring_compose, (sign_ring_swap a b q). cring_paths.
    Qed.

    Lemma sign_swap_r (s : perm (Fin n)) : sign (perm_op s t) = negb (sign s).
    Proof. rewrite sign_compose, (sign_swap a b q). destruct (sign s); reflexivity. Qed.

    Theorem det_swap_rows (A : matrix (R := R) n n) : det (fun i => A (t i)) = - det A.
    Proof.
      unfold det. refine (_ @ ap neg (fsum_equiv (equiv_perm_op_r t (swap_invol a b)) _)).
      refine (_ @ fsum_neg _). apply fsum_ext. intro s. unfold leibniz_term.
      change (sign_ring s * prod_fin n (fun i => A (t i) (s i))
              = - (sign_ring (perm_op s t) * prod_fin n (fun i => A i (s (t i))))).
      rewrite sign_ring_swap_r.
      rewrite <- (prod_fin_equiv n t (fun i => A (t i) (s i))).
      rewrite (prod_fin_ext n (fun i => A (t (t i)) (s (t i))) (fun i => A i (s (t i)))
                 (fun i => ap (fun k => A k _) (swap_invol a b i))).
      cring_paths.
    Qed.

    Context (A : matrix (R := R) n n) (e : forall j, A a j = A b j).

    Lemma repeated_row (i j : Fin n) : A (t i) j = A i j.
    Proof.
      destruct (dec_paths i a) as [p | p].
      - destruct p. rewrite swap_l. exact (e j)^.
      - destruct (dec_paths i b) as [p' | p'].
        + destruct p'. rewrite swap_r. exact (e j).
        + rewrite (swap_other a b i p p'). reflexivity.
    Qed.

    Lemma leibniz_term_swap_r (s : perm (Fin n))
      : leibniz_term A (perm_op s t) = - leibniz_term A s.
    Proof.
      unfold leibniz_term. rewrite sign_ring_swap_r.
      change (- sign_ring s * prod_fin n (fun i => A i (s (t i))) = - (sign_ring s * prod_fin n (fun i => A i (s i)))).
      rewrite (prod_fin_ext n (fun i => A i (s (t i))) (fun i => A (t i) (s (t i)))
                 (fun i => (repeated_row i _)^)).
      rewrite (prod_fin_equiv n t (fun i => A i (s i))). cring_paths.
    Qed.

    Theorem det_repeated_row : det A = 0.
    Proof.
      unfold det.
      pose (odd := fun s : perm (Fin n) => if sign s then leibniz_term A s else 0).
      pose (even := fun s : perm (Fin n) => if sign s then 0 else leibniz_term A s).
      refine (fsum_ext _ (fun s => odd s + even s) _ @ fsum_plus _ _ @ _).
      { intro s. unfold odd, even. destruct (sign s); cring_paths. }
      rewrite <- (fsum_equiv (equiv_perm_op_r t (swap_invol a b)) odd).
      refine ((fsum_plus _ _)^ @ fsum_ext _ (fun _ => 0) _ @ fsum_zero). intro s.
      change (odd (perm_op s t) + even s = 0). unfold odd, even.
      rewrite sign_swap_r, leibniz_term_swap_r.
      destruct (sign s); cbn; cring_paths.
    Qed.

  End Exchange.

End Determinant.

(** * 6. Over the two-element field

    The Leibniz sum computes: [[1, 1], [1, 0]] has determinant [1] and
    the matrix of ones has determinant [0]. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool
    iscommutativering_bool.

  Example det_bool_invertible `{Funext}
    : det (R := Bool) (n := 2) (fun i j => match i, j with inr _, inr _ => false | _, _ => true end)
      = true
    := idpath.

  Example det_bool_ones `{Funext} : det (R := Bool) (fun (_ _ : Fin 2) => true) = false
    := idpath.

End Bool.
