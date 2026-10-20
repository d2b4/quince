(** Deciding a linear system by elimination. A pivoted system [U v = c]
    with [p] pivots has a solution exactly when [c] vanishes from row
    [p] on, where the rows of [U] are zero. The solution is built by
    induction on the number of columns, peeling the last one. If some
    row [r] has its leading entry in the last column, the first columns
    are pivoted with [r] pivots, the last unknown is [c_r] over that
    entry, and the rest solve the first columns against [c] less the
    last column times it. Otherwise the first columns are pivoted with
    [p] pivots and the last unknown is zero. Over a decidable field
    with decidable paths, eliminating [A] to [E A] and solving
    [E A v = E b] decides [A v = b], and a solution is computed.

    Original over section 11's Echelon, Elimination and Solutions; the
    statement is the textbook one (a system is consistent exactly when
    elimination leaves no row [0 = c] with [c] non-zero).

    Contents:
    1. Searching a finite type
    2. The last column of a pivoted matrix
    3. Pivoted systems
    4. Deciding a linear system
    5. Over the two-element field

    Layer: LinearAlgebra.
    Dependencies: Echelon, Elimination, BackSubstitution, Solutions;
    Algebra PairSums, FreeModule, Matrix, MatrixRing, CRingTactic;
    Hierarchy Operations, Notations, Monoid, Ring, Field, DecField; HoTT Basics,
    Types, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin Spaces.Finite.FinNat.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field DecField.
From Quince.Algebra Require Import PairSums FreeModule Matrix MatrixRing CRingTactic.
From Quince.LinearAlgebra Require Import Echelon Elimination BackSubstitution Solutions.

Local Open Scope hierarchy_scope.

(** * 1. Searching a finite type *)

Definition search_fin {m : nat} (P : Fin m -> Type) (d : forall i, Decidable (P i))
  : {i : Fin m & P i} + (forall i, ~ P i).
Proof.
  induction m as [| m IH].
  - right. intros [].
  - destruct (IH (fun i => P (inl i)) (fun i => d (inl i))) as [[i r] | z].
    + left. exact (inl i; r).
    + destruct (d (inr tt)) as [r | r].
      * left. exact (inr tt; r).
      * right. intros [i | []]; [exact (z i) | exact r].
Defined.

Example search_fin_two
  : match search_fin (m := 3) (fun i => fin_to_nat i = 2%nat) (fun _ => _) with
    | inl s => fin_to_nat s.1 | inr _ => 0%nat end = 2%nat
  := idpath.

Section LinearSystem.

  Context `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}.

  (** * 2. The last column of a pivoted matrix *)

  Lemma is_leading_init_inv {m n : nat} (U : matrix (R := F) m (S n)) (i : Fin m) (j : Fin n)
    (l : is_leading (U i) (inl j)) : is_leading (matrix_init U i) j.
  Proof. exact (fst l, fun j' q => snd l (inl j') q). Qed.

  Definition leading_last_dec {m n : nat} (U : matrix (R := F) m (S n)) (i : Fin m)
    : Decidable (is_leading (U i) (inr tt)).
  Proof.
    destruct (dec_paths (U i (inr tt)) 0) as [e | ne].
    - right. intro l. exact (fst l e).
    - destruct (search_nonzero (fun j => U i (inl j)) 0) as [[j [_ r]] | z].
      + right. intro l. exact (r (snd l (inl j) (is_bounded_fin_to_nat j))).
      + left. refine (ne, _). intros [j | []] q.
        * exact (z j (leq_zero_l _)).
        * elim (lt_irrefl _ q).
  Defined.

  Section LastColumn.

    Context {m n : nat} (U : matrix (R := F) m (S n)) (p : nat) `{!IsPivoted U p}.

    (** With no leading entry in the last column, the first columns keep [p] pivots. *)
    Lemma pivoted_init_nolast (nl : forall i, ~ is_leading (U i) (inr tt))
      : IsPivoted (matrix_init U) p.
    Proof.
      constructor.
      - intros i q. destruct (pivoted_lead (A := U) i q) as [[j | []] l]; [| elim (nl i l)].
        exact (j; is_leading_init_inv U i j l).
      - intros i q j. exact (pivoted_zero (A := U) i q (inl j)).
      - intros i1 i2 j1 j2 q l1 l2.
        exact (pivoted_incr (A := U) i1 i2 (inl j1) (inl j2) q
                 (is_leading_init U i1 j1 l1) (is_leading_init U i2 j2 l2)).
    Qed.

    Context (r : Fin m) (lr : is_leading (U r) (inr tt)).

    Lemma below_last_zero (i : Fin m) (q : (fin_to_nat r < fin_to_nat i)%nat) : row_zero (U i).
    Proof.
      destruct (leq_dichotomy p (fin_to_nat i)) as [s | s].
      - exact (pivoted_zero (A := U) i s).
      - destruct (pivoted_lead (A := U) i s) as [J l].
        pose proof (pivoted_incr (A := U) r i _ _ q lr l) as t.
        elim (lt_irrefl _ (lt_lt_leq_trans t (leq_pred' (is_bounded_fin_to_nat J)))).
    Qed.

    Lemma below_last_rhs (c : Fin m -> F) (z : forall i, (p <= fin_to_nat i)%nat -> c i = 0)
      (i : Fin m) (q : (fin_to_nat r < fin_to_nat i)%nat) : c i = 0.
    Proof.
      destruct (leq_dichotomy p (fin_to_nat i)) as [s | s]; [exact (z i s) |].
      elim (is_leading_row_zero _ _ (pivoted_lead (A := U) i s).2 (below_last_zero i q)).
    Qed.

    (** With row [r] leading in the last column, the first columns have [r] pivots. *)
    Lemma pivoted_init_last : IsPivoted (matrix_init U) (fin_to_nat r).
    Proof.
      constructor.
      - intros i q.
        destruct (pivoted_lead (A := U) i (lt_trans q (pivoted_lead_lt U p r _ lr))) as [[j | []] l].
        + exact (j; is_leading_init_inv U i j l).
        + elim (lt_irrefl _ (pivoted_incr (A := U) i r _ _ q l lr)).
      - intros i q j. destruct (equiv_leq_lt_or_eq q) as [s | s].
        + exact (below_last_zero i s (inl j)).
        + destruct (fin_to_nat_inj r i s). exact (snd lr (inl j) (is_bounded_fin_to_nat j)).
      - intros i1 i2 j1 j2 q l1 l2.
        exact (pivoted_incr (A := U) i1 i2 (inl j1) (inl j2) q
                 (is_leading_init U i1 j1 l1) (is_leading_init U i2 j2 l2)).
    Qed.

  End LastColumn.

  (** * 3. Pivoted systems *)

  Definition pivoted_solvable {m n : nat} (U : matrix (R := F) m n) (p : nat)
    `{!IsPivoted U p} (c : fvec (R := F) m) (z : forall i, (p <= fin_to_nat i)%nat -> c i = 0)
    : solutions U c.
  Proof.
    revert U p IsPivoted0 c z. induction n as [| n IH]; intros U p hp c z.
    - refine (fun x : Empty => match x with end; _). apply path_forall; intro i.
      destruct (leq_dichotomy p (fin_to_nat i)) as [s | s].
      + exact (z i s)^.
      + destruct (pivoted_lead (A := U) i s) as [[] _].
    - destruct (search_fin _ (leading_last_dec U)) as [[r lr] | nl].
      + pose (x := c r / U r (inr tt)).
        pose (c' := fun i => c i - U i (inr tt) * x).
        assert (z' : forall i, (fin_to_nat r <= fin_to_nat i)%nat -> c' i = 0).
        { intros i q. destruct (equiv_leq_lt_or_eq q) as [s | s].
          - change (c i - U i (inr tt) * x = 0).
            rewrite (below_last_zero U p r lr i s (inr tt)), (below_last_rhs U p r lr c z i s).
            cring_paths.
          - destruct (fin_to_nat_inj r i s). change (c r - U r (inr tt) * (c r / U r (inr tt)) = 0).
            rewrite (decfield_div_cancel _ _ (fst lr)). exact (group_inv_r (op := plus) _). }
        destruct (IH (matrix_init U) (fin_to_nat r) (pivoted_init_last U p r lr) c' z') as [v e].
        exists (fun j => match j with inl j => v j | inr _ => x end).
        apply path_forall; intro i.
        change (matrix_apply (matrix_init U) v i + U i (inr tt) * x = c i).
        refine (ap (fun w => w + _) (ap10 e i) @ _). clearbody x.
        change ((c i - U i (inr tt) * x) + U i (inr tt) * x = c i). cring_paths.
      + destruct (IH (matrix_init U) p (pivoted_init_nolast U p nl) c z) as [v e].
        exists (fun j => match j with inl j => v j | inr _ => 0 end).
        apply path_forall; intro i.
        change (matrix_apply (matrix_init U) v i + U i (inr tt) * 0 = c i).
        rewrite (ap10 e i), ring_mult_0_r. exact (monoid_unit_r (op := plus) _).
  Defined.

  Lemma pivoted_unsolvable {m n : nat} (U : matrix (R := F) m n) (p : nat) `{!IsPivoted U p}
    (c : fvec (R := F) m) (i : Fin m) (q : (p <= fin_to_nat i)%nat) (r : c i <> 0)
    : ~ solutions U c.
  Proof.
    intros [v e]. apply r. refine ((ap10 e i)^ @ _).
    exact (sum_fin_vanish n _ (fun l => ap (fun w => w * _) (pivoted_zero i q l) @ ring_mult_0_l _)).
  Qed.

  Definition pivoted_solutions_dec {m n : nat} (U : matrix (R := F) m n) (p : nat)
    `{!IsPivoted U p} (c : fvec (R := F) m) : solutions U c + ~ solutions U c.
  Proof.
    destruct (search_nonzero c p) as [[i [q r]] | z].
    - right. exact (pivoted_unsolvable U p c i q r).
    - left. exact (pivoted_solvable U p c z).
  Defined.

  (** * 4. Deciding a linear system *)

  Definition solutions_dec {m n : nat} (A : matrix (R := F) m n) (b : fvec (R := F) m)
    : solutions A b + ~ solutions A b.
  Proof.
    destruct (elimination_pivoted A) as [E [[E' e] [p hp]]].
    destruct (pivoted_solutions_dec (matrix_mult E A) p (matrix_apply E b)) as [s | ns].
    - left. exact ((equiv_solutions_mult E E' e A b)^-1 s).
    - right. intro s. exact (ns (equiv_solutions_mult E E' e A b s)).
  Defined.

End LinearSystem.

(** * 5. Over the two-element field

    The decision computes: [[1, 1], [0, 0]] v = (1, 0) is solved by
    [v = (1, 0)], the free unknown set to zero, and
    [[1, 1], [0, 0]] v = (1, 1) has no solution. *)

Section Bool.

  Local Existing Instances plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool inv_bool
    isdecfield_bool.

  Definition top_row_bool : matrix (R := Bool) 2 2
    := fun i _ => match i with inl _ => true | inr _ => false end.

  Definition pair_bool (x y : Bool) : Fin 2 -> Bool
    := fun i => match i with inl _ => x | inr _ => y end.

  Example solutions_bool_solved `{Funext}
    : match solutions_dec top_row_bool (pair_bool true false) with
      | inl s => (s.1 (inl (inr tt)), s.1 (inr tt)) | inr _ => (false, false) end = (true, false)
    := idpath.

  Example solutions_bool_none `{Funext}
    : match solutions_dec top_row_bool (pair_bool true true) with
      | inl _ => true | inr _ => false end = false
    := idpath.

End Bool.
