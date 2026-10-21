(** Row echelon form. The leading entry of a row is its first non-zero
    entry, and a row has at most one. A matrix is in row echelon form
    when everything weakly left of and strictly below a leading entry
    is zero, and every row below a zero row is zero. Elimination keeps
    a stronger invariant, [IsPivoted A p]: the first [p] rows have
    leading entries, further down they move strictly right, and every
    row from the [p]-th on is zero. A pivoted matrix is in row echelon
    form, and a matrix with no columns is pivoted with [p = 0]. If the
    first columns are pivoted and the last one vanishes from row [p] on,
    the whole matrix is pivoted.

    Translated from UniMath.Algebra.GaussianElimination.Elimination
    (Daniel Skantz, 2022; section Echelon_Form, [is_leading_entry] and
    [is_row_echelon]) into the Coq-HoTT foundation, with the order on
    rows and columns through the kernel's [fin_to_nat]. The invariant
    [IsPivoted] is original; upstream carries partial echelon
    predicates through its loop instead.

    Contents:
    1. Leading entries
    2. Row echelon form
    3. Pivoted matrices
    4. Adding a column

    Layer: LinearAlgebra.
    Dependencies: Algebra PairSums, Matrix; Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Spaces.Nat,
    Spaces.Finite.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin Spaces.Finite.FinNat.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import PairSums Matrix.

Local Open Scope hierarchy_scope.

Section Echelon.

  Context {R : Type} `{IsRing R}.

  (** * 1. Leading entries *)

  Definition is_leading {n : nat} (v : Fin n -> R) (j : Fin n) : Type
    := ((v j <> 0) * (forall j' : Fin n, (fin_to_nat j' < fin_to_nat j)%nat -> v j' = 0))%type.

  Definition row_zero {n : nat} (v : Fin n -> R) : Type := forall j, v j = 0.

  Example row_zero_zero (n : nat) : row_zero (fun _ : Fin n => 0) := fun _ => idpath.

  Lemma is_leading_unique {n : nat} (v : Fin n -> R) (j j' : Fin n)
    (l : is_leading v j) (l' : is_leading v j') : j = j'.
  Proof.
    destruct (nat_trichotomy (fin_to_nat j) (fin_to_nat j')) as [[q | q] | q].
    - elim (fst l (snd l' j q)).
    - exact (fin_to_nat_inj j j' q).
    - elim (fst l' (snd l j' q)).
  Qed.

  Lemma is_leading_row_zero {n : nat} (v : Fin n -> R) (j : Fin n) (l : is_leading v j)
    : ~ row_zero v.
  Proof. intro z. exact (fst l (z j)). Qed.

  (** * 2. Row echelon form *)

  Definition is_row_echelon {m n : nat} (A : matrix (R := R) m n) : Type
    := forall i1 i2 : Fin m, (fin_to_nat i1 < fin_to_nat i2)%nat ->
       (forall j1 j2 : Fin n, is_leading (A i1) j1 -> (fin_to_nat j2 <= fin_to_nat j1)%nat ->
          A i2 j2 = 0)
       * (row_zero (A i1) -> row_zero (A i2)).

  Example is_row_echelon_zero (m n : nat) : is_row_echelon (fun (_ : Fin m) (_ : Fin n) => 0)
    := fun _ _ _ => (fun _ _ _ _ => idpath, fun _ _ => idpath).

  (** * 3. Pivoted matrices *)

  Class IsPivoted {m n : nat} (A : matrix (R := R) m n) (p : nat) := {
    pivoted_lead : forall i : Fin m, (fin_to_nat i < p)%nat -> {j : Fin n & is_leading (A i) j} ;
    pivoted_zero : forall i : Fin m, (p <= fin_to_nat i)%nat -> row_zero (A i) ;
    pivoted_incr : forall (i1 i2 : Fin m) (j1 j2 : Fin n),
      (fin_to_nat i1 < fin_to_nat i2)%nat -> is_leading (A i1) j1 -> is_leading (A i2) j2 ->
      (fin_to_nat j1 < fin_to_nat j2)%nat }.

  (** A row with a leading entry is above the [p]-th. *)
  Lemma pivoted_lead_lt {m n : nat} (A : matrix (R := R) m n) (p : nat) `{!IsPivoted A p}
    (i : Fin m) (j : Fin n) (l : is_leading (A i) j) : (fin_to_nat i < p)%nat.
  Proof.
    destruct (leq_dichotomy p (fin_to_nat i)) as [q | q]; [| exact q].
    elim (is_leading_row_zero _ _ l (pivoted_zero i q)).
  Qed.

  Theorem pivoted_echelon {m n : nat} (A : matrix (R := R) m n) (p : nat) `{!IsPivoted A p}
    : is_row_echelon A.
  Proof.
    intros i1 i2 q. split.
    - intros j1 j2 l1 r.
      destruct (leq_dichotomy p (fin_to_nat i2)) as [s | s].
      + exact (pivoted_zero i2 s j2).
      + destruct (pivoted_lead i2 s) as [k l2].
        apply (snd l2). exact (lt_leq_lt_trans r (pivoted_incr i1 i2 j1 k q l1 l2)).
    - intro z. apply pivoted_zero.
      destruct (leq_dichotomy p (fin_to_nat i1)) as [s | s].
      + exact (leq_trans s (leq_lt q)).
      + elim (is_leading_row_zero _ _ (pivoted_lead i1 s).2 z).
  Qed.

  Global Instance ispivoted_width_zero {m : nat} (A : matrix (R := R) m 0) : IsPivoted A 0.
  Proof.
    constructor.
    - intros i q. elim (not_lt_zero_r _ q).
    - intros i _ j. elim j.
    - intros i1 i2 j1. elim j1.
  Defined. (* data: an instance whose fields are computed with *)

  (** * 4. Adding a column *)

  Definition matrix_init {m n : nat} (A : matrix (R := R) m (S n)) : matrix (R := R) m n
    := fun i j => A i (inl j).

  Example matrix_init_mult {m n : nat} (E : matrix (R := R) m m) (A : matrix m (S n))
    : matrix_init (matrix_mult E A) = matrix_mult E (matrix_init A) := idpath.

  Lemma is_leading_init {m n : nat} (A : matrix (R := R) m (S n)) (i : Fin m) (j : Fin n)
    (l : is_leading (matrix_init A i) j) : is_leading (A i) (inl j).
  Proof.
    refine (fst l, _). intros [j' | []] q.
    - exact (snd l j' q).
    - elim (lt_irrefl _ (lt_trans q (is_bounded_fin_to_nat j))).
  Qed.

  Lemma is_leading_ext {n : nat} (v w : Fin n -> R) (h : forall j, v j = w j) (j : Fin n)
    (l : is_leading v j) : is_leading w j.
  Proof. exact (fun p => fst l (h j @ p), fun j' q => (h j')^ @ snd l j' q). Qed.

  (** A leading entry of a row above [p] lies in the first columns. *)
  Lemma is_leading_above {m n : nat} (C : matrix (R := R) m (S n)) (p : nat)
    `{!IsPivoted (matrix_init C) p} (i : Fin m) (q : (fin_to_nat i < p)%nat) (J : Fin (S n))
    (l : is_leading (C i) J) : {j : Fin n & ((J = inl j) * is_leading (matrix_init C i) j)%type}.
  Proof.
    destruct (pivoted_lead (A := matrix_init C) i q) as [j l'].
    exact (j; (is_leading_unique _ _ _ l (is_leading_init C i j l'), l')).
  Qed.

  (** A last column that vanishes from row [p] on keeps the matrix pivoted. *)
  Lemma pivoted_extend {m n : nat} (C : matrix (R := R) m (S n)) (p : nat)
    `{!IsPivoted (matrix_init C) p} (z : forall i, (p <= fin_to_nat i)%nat -> C i (inr tt) = 0)
    : IsPivoted C p.
  Proof.
    assert (zero : forall i, (p <= fin_to_nat i)%nat -> row_zero (C i)).
    { intros i q [j | []]; [exact (pivoted_zero (A := matrix_init C) i q j) | exact (z i q)]. }
    assert (above : forall i J, is_leading (C i) J -> (fin_to_nat i < p)%nat).
    { intros i J l. destruct (leq_dichotomy p (fin_to_nat i)) as [q | q]; [| exact q].
      elim (is_leading_row_zero _ _ l (zero i q)). }
    constructor.
    - intros i q. destruct (pivoted_lead (A := matrix_init C) i q) as [j l].
      exact (inl j; is_leading_init C i j l).
    - exact zero.
    - intros i1 i2 J1 J2 q l1 l2.
      destruct (is_leading_above C p i1 (above _ _ l1) J1 l1) as [j1 [e1 l1']].
      destruct (is_leading_above C p i2 (above _ _ l2) J2 l2) as [j2 [e2 l2']].
      rewrite e1, e2. exact (pivoted_incr (A := matrix_init C) i1 i2 j1 j2 q l1' l2').
  Qed.

End Echelon.
