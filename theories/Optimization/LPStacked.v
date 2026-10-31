(** The system of linear inequalities in [(x, y)] that stacks a linear
    program and its dual: [A x ≤ b], [- x ≤ 0], [- Aᵀ y ≤ - c],
    [- y ≤ 0] and [- c · x + b · y ≤ 0], as one matrix with
    [m + (n + (n + (m + 1)))] rows over [Fin (n + m)], built with
    LinearAlgebra/BlockVector. Read at [(x, y)], each block of rows
    gives its own inequality; and a vector [r] with [rᵀ] times the
    matrix zero, the shape of a Farkas certificate, gives one identity
    in its blocks [u], [v], [w], [s], [t] for every [x] and [y]. This is
    what Optimization/LPDuality's strong duality reads off.

    Original, over Optimization/Farkas's statement shape and
    LinearAlgebra/BlockVector.

    Contents:
    1. The stacked matrix, its bounds and its blocks of rows
    2. The rows at [(x, y)]
    3. Certificates, block by block

    Layer: Optimization.
    Dependencies: Optimization LinearCone; LinearAlgebra DotProduct,
    BlockVector; Numbers Linarith; Algebra Module, FreeModule, Matrix,
    MatrixRing, MatrixTranspose, CRingTactic; Hierarchy Operations,
    Notations, Orders, Monoid, Ring, Field, DecField, OrderedRing,
    OrderedField, FinSets, FinBlocks; HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks Operations Notations Orders
  Monoid Ring Field DecField OrderedRing OrderedField.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing MatrixTranspose
  CRingTactic.
From Quince.LinearAlgebra Require Import DotProduct BlockVector.
From Quince.Optimization Require Import LinearCone.
Local Open Scope hierarchy_scope.


Section Stacked.

  Context {F : Type} `{IsOrderedField F} `{Funext}.
  Context {m n : nat} (A : matrix (R := F) m n) (b : fvec (R := F) m) (c : fvec (R := F) n).

  (** * 1. The stacked matrix, its bounds and its blocks of rows *)

  (** Unknowns [(x, y)] in [Fin (n + m)]; rows [A x ≤ b], [- x ≤ 0],
      [- Aᵀ y ≤ - c], [- y ≤ 0] and [- c · x + b · y ≤ 0], in that order. *)
  Local Notation P := (m + (n + (n + (m + 1))))%nat.

  Definition lp_matrix : matrix (R := F) P (n + m)%nat
    := fin_app m _ (fun i => fin_app n m (A i) 0)
         (fin_app n _ (fun j => fin_app n m (- fbasis n j) 0)
            (fin_app n _ (fun j => fin_app n m 0 (- matrix_transpose A j))
               (fin_app m 1 (fun i => fin_app n m 0 (- fbasis m i))
                  (fun _ => fin_app n m (- c) b)))).

  Definition lp_bound : fvec (R := F) P
    := fin_app m _ b (fin_app n _ 0 (fin_app n _ (- c) (fin_app m 1 0 (fun _ => 0)))).

  Definition lp_ix_primal (i : Fin m) : Fin P := fin_l m _ i.
  Definition lp_ix_xnonneg (j : Fin n) : Fin P := fin_r m _ (fin_l n _ j).
  Definition lp_ix_dual (j : Fin n) : Fin P := fin_r m _ (fin_r n _ (fin_l n _ j)).
  Definition lp_ix_ynonneg (i : Fin m) : Fin P
    := fin_r m _ (fin_r n _ (fin_r n _ (fin_l m 1 i))).
  Definition lp_ix_gap : Fin P := fin_r m _ (fin_r n _ (fin_r n _ (fin_r m 1 (inr tt)))).

  Lemma lp_bound_gap : lp_bound lp_ix_gap = 0.
  Proof.
    unfold lp_bound, lp_ix_gap.
    rewrite !fin_app_r. reflexivity.
  Qed.

  (** * 2. The rows at [(x, y)] *)

  Section Apply.

    Context (x : fvec (R := F) n) (y : fvec (R := F) m).

    Local Notation z := (fin_app n m x y).

    Lemma lp_apply_primal (i : Fin m)
      : matrix_apply lp_matrix z (lp_ix_primal i) = matrix_apply A x i.
    Proof.
      change (dot (lp_matrix (lp_ix_primal i)) (fin_app n m x y) = dot (A i) x).
      unfold lp_matrix, lp_ix_primal. rewrite fin_app_l, dot_app, dot_zero_l.
      apply monoid_unit_r.
    Qed.

    Lemma lp_apply_xnonneg (j : Fin n) : matrix_apply lp_matrix z (lp_ix_xnonneg j) = - x j.
    Proof.
      change (dot (lp_matrix (lp_ix_xnonneg j)) (fin_app n m x y) = - x j).
      unfold lp_matrix, lp_ix_xnonneg.
      rewrite fin_app_r, fin_app_l, dot_app, dot_zero_l, dot_neg_l, dot_comm, dot_fbasis_r.
      apply monoid_unit_r.
    Qed.

    Lemma lp_apply_dual (j : Fin n)
      : matrix_apply lp_matrix z (lp_ix_dual j) = - matrix_apply (matrix_transpose A) y j.
    Proof.
      change (dot (lp_matrix (lp_ix_dual j)) (fin_app n m x y)
              = - dot (matrix_transpose A j) y).
      unfold lp_matrix, lp_ix_dual. rewrite !fin_app_r, fin_app_l, dot_app, dot_zero_l, dot_neg_l.
      apply monoid_unit_l.
    Qed.

    Lemma lp_apply_ynonneg (i : Fin m) : matrix_apply lp_matrix z (lp_ix_ynonneg i) = - y i.
    Proof.
      change (dot (lp_matrix (lp_ix_ynonneg i)) (fin_app n m x y) = - y i).
      unfold lp_matrix, lp_ix_ynonneg.
      rewrite !fin_app_r, fin_app_l, dot_app, dot_zero_l, dot_neg_l, dot_comm, dot_fbasis_r.
      apply monoid_unit_l.
    Qed.

    Lemma lp_apply_gap : matrix_apply lp_matrix z lp_ix_gap = - dot c x + dot b y.
    Proof.
      change (dot (lp_matrix lp_ix_gap) (fin_app n m x y) = - dot c x + dot b y).
      unfold lp_matrix, lp_ix_gap. rewrite !fin_app_r. cbv beta.
      rewrite dot_app, dot_neg_l. reflexivity.
    Qed.

  End Apply.

  (** * 3. Certificates, block by block *)

  (** A dot product over the rows of the stacked system, block by block. *)
  Lemma lp_dot_blocks (q r : fvec (R := F) P)
    : dot q r = dot (fun i => q (lp_ix_primal i)) (fun i => r (lp_ix_primal i))
                + dot (fun j => q (lp_ix_xnonneg j)) (fun j => r (lp_ix_xnonneg j))
                + dot (fun j => q (lp_ix_dual j)) (fun j => r (lp_ix_dual j))
                + dot (fun i => q (lp_ix_ynonneg i)) (fun i => r (lp_ix_ynonneg i))
                + q lp_ix_gap * r lp_ix_gap.
  Proof.
    rewrite (dot_split m _ q r), (dot_split n _ (fun k => q (fin_r m _ k)) (fun k => r (fin_r m _ k))).
    rewrite (dot_split n _ (fun k => q (fin_r m _ (fin_r n _ k)))
               (fun k => r (fin_r m _ (fin_r n _ k)))).
    rewrite (dot_split m 1 (fun k => q (fin_r m _ (fin_r n _ (fin_r n _ k))))
               (fun k => r (fin_r m _ (fin_r n _ (fin_r n _ k))))).
    unfold lp_ix_primal, lp_ix_xnonneg, lp_ix_dual, lp_ix_ynonneg, lp_ix_gap.
    (* The last block has one index, so its dot product is [0 + q k * r k]. *)
    lazymatch goal with
    | |- _ + (_ + (_ + (_ + ?E))) = _ + ?x * ?y =>
        assert (e : E = 0 + x * y) by reflexivity; rewrite e; cring_paths
    end.
  Qed.

  (** A certificate for the stacked system, read on [(x, y)]: with [u], [v], [w], [s]
      and [t] its blocks, [Aᵀ] applied to it is [0] exactly when this vanishes for all
      [x] and [y]. *)
  Lemma lp_certificate_identity (r : fvec (R := F) P)
    (e : matrix_apply (matrix_transpose lp_matrix) r = 0) (x : fvec n) (y : fvec m)
    : dot (matrix_apply A x) (fun i => r (lp_ix_primal i)) - dot x (fun j => r (lp_ix_xnonneg j))
      - dot (matrix_apply (matrix_transpose A) y) (fun j => r (lp_ix_dual j))
      - dot y (fun i => r (lp_ix_ynonneg i)) + (- dot c x + dot b y) * r lp_ix_gap = 0.
  Proof.
    pose proof (dot_matrix_apply lp_matrix (fin_app n m x y) r) as e1.
    rewrite e, dot_zero_r, lp_dot_blocks in e1.
    rewrite (path_forall _ _ (lp_apply_primal x y)), (path_forall _ _ (lp_apply_xnonneg x y)),
      (path_forall _ _ (lp_apply_dual x y)), (path_forall _ _ (lp_apply_ynonneg x y)),
      (lp_apply_gap x y) in e1.
    change (fun j : Fin n => - x j) with (- x) in e1.
    change (fun j : Fin n => - matrix_apply (matrix_transpose A) y j)
      with (- matrix_apply (matrix_transpose A) y) in e1.
    change (fun i : Fin m => - y i) with (- y) in e1.
    rewrite !dot_neg_l in e1. exact e1.
  Qed.

  (** The value of a certificate on the bounds: [u · b - w · c]. *)
  Lemma lp_bound_value (r : fvec (R := F) P)
    : dot r lp_bound
      = dot (fun i => r (lp_ix_primal i)) b - dot (fun j => r (lp_ix_dual j)) c.
  Proof.
    rewrite lp_dot_blocks, lp_bound_gap.
    assert (e1 : (fun i => lp_bound (lp_ix_primal i)) = b).
    { apply path_forall; intro i. unfold lp_bound, lp_ix_primal. apply fin_app_l. }
    assert (e2 : (fun j => lp_bound (lp_ix_xnonneg j)) = 0).
    { apply path_forall; intro j. unfold lp_bound, lp_ix_xnonneg. rewrite fin_app_r.
      apply fin_app_l. }
    assert (e3 : (fun j => lp_bound (lp_ix_dual j)) = - c).
    { apply path_forall; intro j. unfold lp_bound, lp_ix_dual. rewrite !fin_app_r.
      apply fin_app_l. }
    assert (e4 : (fun i => lp_bound (lp_ix_ynonneg i)) = 0).
    { apply path_forall; intro i. unfold lp_bound, lp_ix_ynonneg. rewrite !fin_app_r.
      apply fin_app_l. }
    rewrite e1, e2, e3, e4, !dot_zero_r.
    rewrite (dot_comm _ (- c)), dot_neg_l, (dot_comm c). cring_paths.
  Qed.

End Stacked.

(** The stacked system for one constraint in one unknown, read at its rows. *)
Example lp_bound_dual_one {F : Type} `{IsOrderedField F} (b c : fvec (R := F) 1)
  : lp_bound b c (lp_ix_dual (m := 1) (n := 1) (inr tt : Fin 1)) = - c (inr tt) := idpath.

Example lp_matrix_gap_one {F : Type} `{IsOrderedField F} (A : matrix (R := F) 1 1)
  (b c : fvec (R := F) 1)
  : lp_matrix A b c lp_ix_gap = fin_app 1 1 (- c) b := idpath.
