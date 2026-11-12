(** Invertibility of square matrices over a decidable field with
    decidable paths. Eliminate [A] to [E A], pivoted with [p] pivots. If
    every row has a pivot, the pivots move at least one column right
    per row, so each sits on the diagonal: [E A] is upper triangular
    with non-zero diagonal, invertible by back substitution, and so is
    [A]. Otherwise row [p] of [E A] is zero, and a matrix with a zero
    row has no right inverse, since that row of the product is zero
    where the identity has a one. So every square matrix either has an
    inverse or has no right inverse, decided by computation. A right
    inverse is then an inverse, and so is a left inverse.

    The statements are those of
    UniMath.Algebra.GaussianElimination.Corollaries (Daniel Skantz,
    2022; [matrix_inverse_or_non_invertible],
    [matrix_left_inverse_implies_right],
    [matrix_right_inverse_implies_left]), with the given one-sided
    inverse as the inverse and the second case strengthened to no right
    inverse. [pivoted_full_upper] is the case of upstream's
    [row_echelon_to_upper_triangular] for a square pivoted matrix with
    all its pivots, with the non-zero diagonal added; that every
    matrix in row echelon form is upper triangular is not proved here.
    The proofs are original: the
    pivot columns are compared with the row indices from both ends, and
    non-invertibility comes from a zero row rather than a zero on the
    diagonal.

    Contents:
    1. Square matrices with all their pivots
    2. A zero row
    3. Deciding invertibility
    4. One-sided inverses
    5. Over the two-element field

    Layer: LinearAlgebra.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat Notations Ring Field.
From Quince.Algebra Require Import PairSums FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import LinearMap Echelon ClearColumn Elimination
  BackSubstitution.

Local Open Scope hierarchy_scope.

Definition fin_of_nat {n : nat} (k : nat) (h : (k < n)%nat) : Fin n := finnat_to_fin (k; h).

Lemma fin_of_nat_to_nat {n : nat} (k : nat) (h : (k < n)%nat) : fin_to_nat (fin_of_nat k h) = k.
Proof. exact (ap pr1 (path_finnat_to_fin_to_finnat _)). Qed.

Example fin_of_nat_two : fin_to_nat (fin_of_nat (n := 4) 2 _) = 2%nat := idpath.

Section Invertible.

  Context {F : Type} `{IsDecField F}.

  (** * 1. Square matrices with all their pivots *)

  Section Full.

    Context {n : nat} (U : matrix (R := F) n n) (p : nat) `{!IsPivoted U p} (h : (n <= p)%nat).

    Definition lead (i : Fin n) : Fin n
      := (pivoted_lead i (lt_lt_leq_trans (is_bounded_fin_to_nat i) h)).1.

    Lemma lead_leading (i : Fin n) : is_leading (U i) (lead i).
    Proof. exact (pivoted_lead i _).2. Qed.

    Lemma lead_incr (i1 i2 : Fin n) (q : (fin_to_nat i1 < fin_to_nat i2)%nat)
      : (fin_to_nat (lead i1) < fin_to_nat (lead i2))%nat.
    Proof. exact (pivoted_incr i1 i2 _ _ q (lead_leading i1) (lead_leading i2)). Qed.

    Lemma lead_ge (i : Fin n) : (fin_to_nat i <= fin_to_nat (lead i))%nat.
    Proof.
      enough (g : forall k (i : Fin n), fin_to_nat i = k -> (k <= fin_to_nat (lead i))%nat)
        by exact (g _ i idpath).
      clear i. intro k; induction k as [| k IH]; intros i e; [exact _ |].
      assert (q : (k < n)%nat).
      { exact (lt_trans (transport (fun t => (k < t)%nat) e^ (leq_refl _))
                 (is_bounded_fin_to_nat i)). }
      pose (i' := fin_of_nat k q).
      refine (lt_leq_lt_trans (IH i' (fin_of_nat_to_nat k q)) (lead_incr i' i _)).
      exact (transport (fun t => (t < fin_to_nat i)%nat) (fin_of_nat_to_nat k q)^
               (transport (fun t => (k < t)%nat) e^ (leq_refl _))).
    Qed.

    (** Counting from the bottom: a row [d] above the last keeps its pivot
        [d] columns before the end. *)
    Lemma lead_bottom (d : nat) (i : Fin n) (q : (fin_to_nat i + d < n)%nat)
      : (fin_to_nat (lead i) + d < n)%nat.
    Proof.
      revert i q; induction d as [| d IH]; intros i q.
      - rewrite nat_add_zero_r. exact (is_bounded_fin_to_nat _).
      - rewrite nat_add_succ_r in q |- *.
        assert (q1 : ((fin_to_nat i).+1 < n)%nat).
        { exact (lt_leq_lt_trans _ q). }
        pose (i2 := fin_of_nat _ q1).
        refine (lt_leq_lt_trans _ (IH i2 _)).
        + exact (nat_add_r_monotone d (lead_incr i i2
                   (transport (fun t => (fin_to_nat i < t)%nat) (fin_of_nat_to_nat _ q1)^
                      (leq_refl _)))).
        + exact (transport (fun t => (t + d < n)%nat) (fin_of_nat_to_nat _ q1)^ q).
    Qed.

    Lemma lead_le (i : Fin n) : (fin_to_nat (lead i) <= fin_to_nat i)%nat.
    Proof.
      destruct (leq_dichotomy (fin_to_nat (lead i)) (fin_to_nat i)) as [r | r]; [exact r |].
      destruct (equiv_leq_add _ _ (is_bounded_fin_to_nat i)) as [k e].
      assert (s : (fin_to_nat i + k < n)%nat).
      { refine (transport (fun t => (_ < t)%nat) e _).
        rewrite nat_add_comm, nat_add_succ_r. exact (leq_refl _). }
      pose proof (lead_bottom k i s) as t.
      refine (Empty_rec (lt_irrefl n (lt_leq_lt_trans _ t))).
      refine (transport (fun t => (t <= _)%nat) e _).
      rewrite nat_add_comm. exact (nat_add_r_monotone k r).
    Qed.

    Lemma lead_diag (i : Fin n) : lead i = i.
    Proof. exact (fin_to_nat_inj _ _ (leq_antisym (lead_le i) (lead_ge i))). Qed.

    Theorem pivoted_full_upper : is_upper_triangular U * diagonal_nonzero U.
    Proof.
      split.
      - intros i j q. apply (snd (lead_leading i)).
        exact (transport (fun t => (fin_to_nat j < fin_to_nat t)%nat) (lead_diag i)^ q).
      - intro i. exact (transport (fun t => U i t <> 0) (lead_diag i) (fst (lead_leading i))).
    Qed.

  End Full.

  (** * 2. A zero row *)

  Lemma zero_row_no_right_inverse {n : nat} (U B : matrix (R := F) n n) (i : Fin n)
    (z : row_zero (U i)) (e : matrix_mult U B = identity_matrix n) : Empty.
  Proof.
    apply decfield_nontrivial.
    refine ((kronecker_refl n i)^ @ (ap (fun X => X i i) e)^ @ _).
    exact (sum_fin_vanish n _ (fun l => ap (fun w => w * _) (z l) @ ring_mult_0_l _)).
  Qed.

  (** * 3. Deciding invertibility *)

  Context `{Funext} `{!DecidablePaths F}.

  (** Eliminate [A]. With [n] pivots, back substitution inverts [E A],
      and so [A]; otherwise the elimination has fewer than [n] pivots. *)
  Definition square_elimination {n : nat} (A : matrix (R := F) n n)
    : {B : matrix n n & matrix_inverse A B}
      + {E : matrix (R := F) n n & ({E' : matrix n n & matrix_inverse E E'}
                                   * {p : nat & IsPivoted (matrix_mult E A) p * (p < n)%nat})%type}.
  Proof.
    destruct (elimination_pivoted A) as [E [[E' e] [p hp]]].
    destruct (leq_dichotomy n p) as [h | h].
    - left. refine (matrix_mult (matrix_of_hom (back_sub (matrix_mult E A))) E; _).
      destruct (pivoted_full_upper (matrix_mult E A) p h) as [u d].
      refine (transport (fun X => matrix_inverse X _) _
                (matrix_inverse_mult _ _ E' E (upper_triangular_inverse _ u d) (snd e, fst e))).
      exact (matrix_mult_assoc _ _ _ @ ap (fun X => matrix_mult X A) (snd e)
               @ matrix_mult_identity_l A).
    - right. exact (E; ((E'; e), (p; (hp, h)))).
  Defined. (* data: its value is computed with *)

  Definition matrix_invertible_dec {n : nat} (A : matrix (R := F) n n)
    : {B : matrix n n & matrix_inverse A B}
      + (forall B : matrix (R := F) n n, matrix_mult A B = identity_matrix n -> Empty).
  Proof.
    destruct (square_elimination A) as [i | [E [[E' e] [p [hp h]]]]]; [left; exact i |].
    right. intros B b.
    refine (zero_row_no_right_inverse (matrix_mult E A) (matrix_mult B E') (fin_of_nat p h)
              (pivoted_zero _ (transport (fun t => (p <= t)%nat) (fin_of_nat_to_nat p h)^
                                 (leq_refl p))) _).
    refine ((matrix_mult_assoc _ _ _)^ @ _ @ fst e). apply ap.
    refine (matrix_mult_assoc _ _ _ @ _ @ matrix_mult_identity_l E').
    exact (ap (fun X => matrix_mult X E') b).
  Defined. (* data: its value is computed with *)

  (** * 4. One-sided inverses *)

  Theorem right_inverse_invertible {n : nat} (A B : matrix (R := F) n n)
    (b : matrix_mult A B = identity_matrix n) : matrix_inverse A B.
  Proof.
    destruct (matrix_invertible_dec A) as [[C c] | no]; [| elim (no B b)].
    refine (b, _).
    assert (e : B = C).
    { refine ((matrix_mult_identity_l B)^ @ ap (fun X => matrix_mult X B) (snd c)^ @ _).
      exact ((matrix_mult_assoc _ _ _)^ @ ap (matrix_mult C) b @ matrix_mult_identity_r C). }
    exact (ap (fun X => matrix_mult X A) e @ snd c).
  Qed.

  Theorem left_inverse_invertible {n : nat} (A B : matrix (R := F) n n)
    (b : matrix_mult B A = identity_matrix n) : matrix_inverse A B.
  Proof. destruct (right_inverse_invertible B A b) as [p q]. exact (q, p). Qed.

End Invertible.

(** * 5. Over the two-element field

    The decision computes: the identity and [[1, 1], [0, 1]] are
    invertible, the latter its own inverse, and the matrix of ones is
    not: its elimination has one pivot. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool inv_bool
    isdecfield_bool.

  Definition invertible_bool `{Funext} {n : nat} (A : matrix (R := Bool) n n) : Bool
    := match matrix_invertible_dec A with inl _ => true | inr _ => false end.

  Definition unipotent_bool : matrix (R := Bool) 2 2
    := fun i j => match i, j with inr _, inl _ => false | _, _ => true end.

  Example invertible_bool_identity `{Funext} : invertible_bool (identity_matrix 2) = true
    := idpath.

  Example invertible_bool_ones `{Funext} : invertible_bool (fun (_ _ : Fin 2) => true) = false
    := idpath.

  Example square_elimination_ones `{Funext}
    : match square_elimination (F := Bool) (fun (_ _ : Fin 2) => true) with
      | inl _ => 0%nat | inr d => (snd d.2).1 end = 1%nat
    := idpath.

  Example invertible_bool_unipotent `{Funext}
    : match matrix_invertible_dec unipotent_bool with
      | inl s => s.1 (inl (inr tt)) (inr tt) | inr _ => false end = true
    := idpath.

End Bool.
