(** Gaussian elimination: over a decidable field with decidable paths,
    every matrix [A] has an invertible [E] with [E A] in row echelon
    form. The proof is by induction on the number of columns. If
    [E A'] is pivoted with [p] pivots, where [A'] drops the last column
    of [A], look in the last column of [E A] for a non-zero entry at or
    below row [p]. If there is none, [E A] is already pivoted with [p]
    pivots. If there is one, interchange its row with row [p] and clear
    the entries below it; rows above [p] are untouched, row [p] gets its
    leading entry in the last column, and [p + 1] pivots result. The
    multiplier [E] is built by decidable search, so it is computed.

    Translated from UniMath.Algebra.GaussianElimination.Elimination
    (Daniel Skantz, 2022; [gaussian_elimination] and the search for a
    pivot, [select_pivot_row_coprod]) into the Coq-HoTT foundation. The
    induction on columns, peeling the last one, and the invariant
    [IsPivoted] are original; upstream clears column by column with
    partial echelon predicates.

    Contents:
    1. Searching for a non-zero entry
    2. One column with a pivot
    3. Elimination

    Layer: LinearAlgebra.
    Dependencies: VectorSpace, LinearMap, RowSwitch, Echelon,
    ClearColumn; Combinatorics FinSearch; Algebra PairSums, Module,
    FreeModule, Matrix, MatrixRing, CRingTactic; Hierarchy Operations,
    Notations, Monoid, Ring, Field, DecField; HoTT Basics, Types,
    Spaces.Nat, Spaces.Finite.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin Spaces.Finite.FinNat.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field DecField.
From Quince.Combinatorics Require Import FinSearch.
From Quince.Algebra Require Import PairSums Module FreeModule Matrix MatrixRing CRingTactic.
From Quince.LinearAlgebra Require Import VectorSpace LinearMap RowSwitch Echelon ClearColumn.

Local Open Scope hierarchy_scope.

(** * 1. Searching for a non-zero entry *)

(** The first index from [p] on where [v] is non-zero, or none. *)
Definition search_nonzero {R : Type} `{Zero R} `{DecidablePaths R} {m : nat}
  (v : Fin m -> R) (p : nat)
  : {i : Fin m & ((p <= fin_to_nat i)%nat * (v i <> 0))%type}
    + (forall i : Fin m, (p <= fin_to_nat i)%nat -> v i = 0).
Proof.
  destruct (search_fin (fun i => ((p <= fin_to_nat i)%nat * (v i <> 0))%type) (fun _ => _))
    as [s | z].
  - left. exact s.
  - right. intros i q. destruct (dec_paths (v i) 0) as [r | r]; [exact r | elim (z i (q, r))].
Defined. (* data: its value is computed with *)

Example search_nonzero_nat
  : match @search_nonzero nat O _ 3%nat (fun i => fin_to_nat i) 0%nat with
    | inl s => fin_to_nat s.1 | inr _ => 3%nat end = 1%nat
  := idpath.

Section Elimination.

  Context `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}.

  (** * 2. One column with a pivot *)

  Section Step.

    Context {m n : nat} (C : matrix (R := F) m (S n)) (p : nat)
      `{!IsPivoted (matrix_init C) p} (i0 : Fin m) (q0 : (p <= fin_to_nat i0)%nat)
      (r0 : C i0 (inr tt) <> 0).

    Definition pivot_row : Fin m
      := finnat_to_fin (p; lt_leq_lt_trans q0 (is_bounded_fin_to_nat i0)).

    Lemma pivot_row_nat : fin_to_nat pivot_row = p.
    Proof. exact (ap pr1 (path_finnat_to_fin_to_finnat _)). Qed.

    Local Notation k := pivot_row.
    Local Notation D := (switch_row pivot_row i0 C).

    Definition pivot_coef (i : Fin m) : F
      := match dec (p < fin_to_nat i)%nat with
         | inl _ => D i (inr tt) / D k (inr tt)
         | inr _ => 0
         end.

    Example pivot_coef_def (i : Fin m) : pivot_coef i
      = match dec (p < fin_to_nat i)%nat with inl _ => D i (inr tt) / D k (inr tt) | inr _ => 0 end
      := idpath.

    Local Notation C2 := (matrix_mult (clear_matrix pivot_coef pivot_row) D).

    Lemma pivot_coef_low (i : Fin m) (q : (fin_to_nat i <= p)%nat) : pivot_coef i = 0.
    Proof.
      unfold pivot_coef. destruct (dec (p < fin_to_nat i)%nat) as [s | _]; [| reflexivity].
      elim (lt_irrefl _ (lt_lt_leq_trans s q)).
    Qed.

    Lemma pivot_row_ne (i : Fin m) (q : fin_to_nat i <> p) : i <> k.
    Proof. intro e. exact (q (ap fin_to_nat e @ pivot_row_nat)). Qed.

    Lemma D_pivot (j : Fin (S n)) : D k j = C i0 j.
    Proof. exact (switch_row_former k i0 C k idpath j). Qed.

    Lemma D_above (i : Fin m) (q : (fin_to_nat i < p)%nat) (j : Fin (S n)) : D i j = C i j.
    Proof.
      apply switch_row_other.
      - apply pivot_row_ne. intro e. exact (lt_irrefl _ (transport (fun t => (t < p)%nat) e q)).
      - intro e. exact (lt_irrefl _ (lt_lt_leq_trans q (transport (fun t => (p <= fin_to_nat t)%nat)
                                                            e^ q0))).
    Qed.

    Lemma D_below_init (i : Fin m) (q : (p <= fin_to_nat i)%nat) (j : Fin n) : D i (inl j) = 0.
    Proof.
      destruct (dec_paths i k) as [e | e].
      - rewrite (switch_row_former k i0 C i e). exact (pivoted_zero (A := matrix_init C) i0 q0 j).
      - destruct (dec_paths i i0) as [e' | e'].
        + rewrite (switch_row_latter k i0 C i e').
          exact (pivoted_zero (A := matrix_init C) k
                   (transport (fun t => (p <= t)%nat) pivot_row_nat^ (leq_refl p)) j).
        + rewrite (switch_row_other k i0 C i e e'). exact (pivoted_zero (A := matrix_init C) i q j).
    Qed.

    Lemma C2_at (i : Fin m) (j : Fin (S n)) : C2 i j = D i j - pivot_coef i * D k j.
    Proof. exact (clear_matrix_mult pivot_coef k D i j). Qed.

    Lemma C2_above (i : Fin m) (q : (fin_to_nat i < p)%nat) (j : Fin (S n)) : C2 i j = C i j.
    Proof.
      rewrite C2_at, (pivot_coef_low i (leq_lt q)), (D_above i q j). cring_paths.
    Qed.

    Lemma C2_pivot (j : Fin (S n)) : C2 k j = C i0 j.
    Proof.
      rewrite C2_at, (pivot_coef_low k (transport (fun t => (t <= p)%nat) pivot_row_nat^
                                          (leq_refl p))), D_pivot.
      cring_paths.
    Qed.

    Lemma C2_below (i : Fin m) (q : (p < fin_to_nat i)%nat) : row_zero (C2 i).
    Proof.
      intros [j | []]; rewrite C2_at.
      - rewrite (D_below_init i (leq_lt q) j),
          (D_below_init k (transport (fun t => (p <= t)%nat) pivot_row_nat^ (leq_refl p)) j).
        cring_paths.
      - unfold pivot_coef. destruct (dec (p < fin_to_nat i)%nat) as [_ | s]; [| elim (s q)].
        assert (r : D k (inr tt) <> 0) by exact (fun e => r0 ((D_pivot _)^ @ e)).
        refine (_ @ group_inv_r (op := plus) (D i (inr tt))). apply ap, ap.
        refine ((sg_assoc (op := mult) _ _ _)^ @ _).
        refine (ap (mult (D i (inr tt))) (decfield_inv_l _ r) @ _).
        exact (monoid_unit_r (op := mult) _).
    Qed.

    Lemma C2_pivot_leading : is_leading (C2 k) (inr tt).
    Proof.
      split.
      - intro e. exact (r0 ((C2_pivot _)^ @ e)).
      - intros [j | []] q.
        + exact (C2_pivot _ @ pivoted_zero (A := matrix_init C) i0 q0 j).
        + elim (lt_irrefl _ q).
    Qed.

    Global Instance ispivoted_step : IsPivoted C2 (S p).
    Proof.
      assert (above : forall i J, is_leading (C2 i) J -> (fin_to_nat i <= p)%nat).
      { intros i J l. destruct (leq_dichotomy (fin_to_nat i) p) as [q | q]; [exact q |].
        elim (is_leading_row_zero _ _ l (C2_below i q)). }
      assert (low : forall i J, (fin_to_nat i < p)%nat -> is_leading (C2 i) J ->
                    {j : Fin n & ((J = inl j) * is_leading (matrix_init C i) j)%type}).
      { intros i J q l. apply (is_leading_above C p i q J).
        exact (is_leading_ext _ _ (C2_above i q) J l). }
      constructor.
      - intros i q. destruct (equiv_leq_lt_or_eq (leq_pred' q)) as [s | s].
        + destruct (pivoted_lead (A := matrix_init C) i s) as [j l].
          refine (inl j; is_leading_ext _ _ (fun j' => (C2_above i s j')^) _ _).
          exact (is_leading_init C i j l).
        + refine (inr tt; transport (fun t => is_leading (C2 t) (inr tt)) _ C2_pivot_leading).
          exact (fin_to_nat_inj _ _ (pivot_row_nat @ s^)).
      - intros i q. exact (C2_below i q).
      - intros i1 i2 J1 J2 q l1 l2.
        destruct (equiv_leq_lt_or_eq (above i2 J2 l2)) as [s | s].
        + destruct (low i1 J1 (lt_trans q s) l1) as [j1 [e1 l1']].
          destruct (low i2 J2 s l2) as [j2 [e2 l2']].
          rewrite e1, e2. exact (pivoted_incr (A := matrix_init C) i1 i2 j1 j2 q l1' l2').
        + assert (e : i2 = k) by exact (fin_to_nat_inj _ _ (s @ pivot_row_nat^)).
          destruct (low i1 J1 (transport (fun t => (fin_to_nat i1 < t)%nat) s q) l1)
            as [j1 [e1 _]].
          assert (e2 : J2 = inr tt).
          { refine (is_leading_unique _ _ _ l2 _).
            exact (transport (fun t => is_leading (C2 t) (inr tt)) e^ C2_pivot_leading). }
          rewrite e1, e2. exact (is_bounded_fin_to_nat j1).
    Qed.

    (** The interchange and the clearing together. *)
    Definition elimination_found
      : {E : matrix (R := F) m m & ({E' : matrix m m & matrix_inverse E E'}
                                   * IsPivoted (matrix_mult E C) (S p))%type}.
    Proof.
      refine (matrix_mult (clear_matrix pivot_coef k) (switch_row_matrix k i0);
              ((_; matrix_inverse_mult _ _ _ _ (switch_row_matrix_inverse k i0)
                     (clear_matrix_inverse pivot_coef k (pivot_coef_low k
                        (transport (fun t => (t <= p)%nat) pivot_row_nat^ (leq_refl p))))), _)).
      2: refine (transport (fun X => IsPivoted X (S p)) _ ispivoted_step).
      all: try exact _.
      exact (ap (matrix_mult _) (switch_row_as_matrix k i0 C)^ @ matrix_mult_assoc _ _ _).
    Defined. (* data: its value is computed with *)

    Example elimination_found_def
      : (elimination_found).1
        = matrix_mult (clear_matrix pivot_coef k) (switch_row_matrix k i0)
      := idpath.

  End Step.

  (** * 3. Elimination *)

  Definition elimination_pivoted {m n : nat} (A : matrix (R := F) m n)
    : {E : matrix (R := F) m m & ({E' : matrix m m & matrix_inverse E E'}
                                 * {p : nat & IsPivoted (matrix_mult E A) p})%type}.
  Proof.
    revert A; induction n as [| n IH]; intro A.
    - exact (identity_matrix m; ((identity_matrix m; matrix_inverse_identity m),
                                 (0%nat; ispivoted_width_zero _))).
    - destruct (IH (matrix_init A)) as [E [[E' e] [p hp]]].
      destruct (search_nonzero (fun i => matrix_mult E A i (inr tt)) p) as [[i0 [q0 r0]] | z].
      + destruct (elimination_found (matrix_mult E A) p (IsPivoted0 := hp) i0 q0 r0)
          as [G [[G' g] hG]].
        refine (matrix_mult G E; ((matrix_mult E' G'; matrix_inverse_mult _ _ _ _ e g), (S p; _))).
        exact (transport (fun X => IsPivoted X (S p)) (matrix_mult_assoc G E A) hG).
      + exact (E; ((E'; e), (p; pivoted_extend (matrix_mult E A) p (IsPivoted0 := hp) z))).
  Defined. (* data: its value is computed with *)

  Theorem gaussian_elimination {m n : nat} (A : matrix (R := F) m n)
    : {E : matrix (R := F) m m & ({E' : matrix m m & matrix_inverse E E'}
                                 * is_row_echelon (matrix_mult E A))%type}.
  Proof.
    destruct (elimination_pivoted A) as [E [e [p hp]]].
    exact (E; (e, pivoted_echelon _ p)).
  Defined. (* data: the elimination's matrices, which gaussian_elimination_width_zero reduces *)

  (** With no columns, nothing is done. *)
  Example gaussian_elimination_width_zero {m : nat} (A : matrix (R := F) m 0)
    : (gaussian_elimination A).1 = identity_matrix m := idpath.

End Elimination.
