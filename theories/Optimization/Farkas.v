(** Farkas's lemma over an ordered field. For a list of rows of
    [LinearCone] in [n] unknowns, either some [x] satisfies every row,
    or a non-negative combination of the rows is [0 · x ≤ c] with
    [c < 0]: by induction on [n], with one step of Fourier-Motzkin
    elimination ([FourierMotzkinStep]) from [n + 1] to [n], whose
    solutions extend and whose rows lie in the cone of the system. For
    a matrix [A] and a vector [b] this is the theorem of the
    alternative: either [A x ≤ b] has a solution, or some [y ≥ 0] has
    [Aᵀ y = 0] and [y · b < 0], and not both; so [A x ≤ b] has a
    solution exactly when [y · b ≥ 0] for every [y ≥ 0] with
    [Aᵀ y = 0]. The solution or the certificate is computed from the
    field's trichotomy.

    Original. Numbers/FourierMotzkin is the same elimination over
    rational coefficients, proved sound only. Mathlib's
    [ProperCone.hyperplane_separation] (Analysis.Convex.Cone.Dual) is
    the topological form over the reals, not followed.

    Contents:
    1. The alternative for a list of rows
    2. The rows of a matrix, and certificates as vectors
    3. Farkas's lemma for [A x ≤ b]

    Layer: Optimization.
    Dependencies: Optimization LinearCone, FourierMotzkinStep,
    FourierMotzkinExtend; Numbers
    Linarith; LinearAlgebra DotProduct; Algebra Module, FreeModule,
    Matrix, MatrixRing, MatrixTranspose, CRingTactic; Hierarchy
    Operations, Notations, Orders, Monoid, Ring, Field, DecField,
    OrderedRing, OrderedField; HoTT Basics, Types, Spaces.Finite,
    Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field DecField
  OrderedRing OrderedField.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing MatrixTranspose
  CRingTactic.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Optimization Require Import LinearCone FourierMotzkinStep FourierMotzkinExtend.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Farkas.

  Context {F : Type} `{IsOrderedField F} `{Funext}.

  Local Notation RowF n := (Row (F := F) n).

  (** * 1. The alternative for a list of rows *)

  (** The row [0 · x ≤ c]. *)
  Definition row_const (n : nat) (c : F) : RowF n := (fun _ => 0, c).

  Example row_const_bound (n : nat) (c : F) : snd (row_const n c) = c := idpath.

  Lemma row_extend_trivial (n : nat) : row_extend (row_trivial n) = row_trivial (F := F) (S n).
  Proof. apply path_row; [intros [j | []] |]; reflexivity. Qed.

  Lemma row_extend_comb {n : nat} (t : F) (r v : RowF n)
    : row_extend (row_plus (row_scale t r) v)
      = row_plus (row_scale t (row_extend r)) (row_extend v).
  Proof.
    apply path_row; [intros [j | []] |]; cbn; try reflexivity. cring_paths.
  Qed.

  Theorem fm_alternative (n : nat) (L : list (RowF n))
    : {x : fvec n & for_all (row_holds x) L}
      + {c : F & prod (c < 0) (in_cone (fun r => InList r L) (row_const n c))}.
  Proof.
    revert L. induction n as [| n IH]; intro L.
    - induction L as [| r L IHL].
      + left. exact (fun i : Fin 0 => match i with end; tt).
      + destruct (le_lt_dec 0 (snd r)) as [k | k].
        * destruct IHL as [[x hx] | [c [kc hc]]].
          -- left. refine (x; (_, hx)). exact k.
          -- right. refine (c; (kc, _)).
             exact (cone_mono _ _ (fun w i => cone_of_mem _ w (inr i)) _ hc).
        * right. refine (snd r; (k, _)).
          refine (transport (in_cone _) _ (cone_of_mem _ r (inl idpath))).
          apply path_row; [intros [] | reflexivity].
    - destruct (IH (fm_step L)) as [[x hx] | [c [kc hc]]].
      + left. destruct (fm_step_extend L x hx) as [t ht]. exact (vec_extend x t; ht).
      + right. refine (c; (kc, _)).
        refine (transport (in_cone _) _
                  (cone_map row_extend (row_extend_trivial n) row_extend_comb _ _
                     (inlist_for_all _ (fm_step_cone L)) _ hc)).
        apply path_row; [intros [j | []] |]; reflexivity.
  Qed.

  (** * 2. The rows of a matrix, and certificates as vectors *)

  (** The list [f (m - 1), ..., f 0]. *)
  Fixpoint fin_list {X : Type} (m : nat) : (Fin m -> X) -> list X :=
    match m with
    | O => fun _ => nil
    | S m => fun f => f (inr tt) :: fin_list m (fun k => f (inl k))
    end.

  Example fin_list_two {X : Type} (f : Fin 2 -> X)
    : fin_list 2 f = f (inr tt) :: f (inl (inr tt)) :: nil := idpath.

  Lemma for_all_fin_list {X : Type} (P : X -> Type) (m : nat) (f : Fin m -> X)
    (h : for_all P (fin_list m f)) (i : Fin m) : P (f i).
  Proof.
    induction m as [| m IH]; [destruct i |].
    destruct i as [i | []]; [exact (IH _ (snd h) i) | exact (fst h)].
  Qed.

  Lemma inlist_fin_list {X : Type} (m : nat) (f : Fin m -> X) (r : X)
    (h : InList r (fin_list m f)) : {i : Fin m & f i = r}.
  Proof.
    induction m as [| m IH]; [destruct h |].
    destruct h as [e | h]; [exact (inr tt; e) |].
    destruct (IH _ h) as [i e]. exact (inl i; e).
  Qed.

  Definition matrix_rows {m n : nat} (A : matrix (R := F) m n) (b : fvec m) (i : Fin m)
    : RowF n := (A i, b i).

  Example matrix_rows_bound {m n : nat} (A : matrix (R := F) m n) (b : fvec m) (i : Fin m)
    : snd (matrix_rows A b i) = b i := idpath.

  (** A row of the cone of the rows of [A] is [(Aᵀ y, y · b)] for some [y ≥ 0]. *)
  Lemma cone_weights {m n : nat} (A : matrix (R := F) m n) (b : fvec m) (v : RowF n)
    (h : in_cone (fun r => {i : Fin m & matrix_rows A b i = r}) v)
    : {y : fvec m & prod (forall i, 0 ≤ y i)
                      (prod (fst v = matrix_apply (matrix_transpose A) y) (snd v = dot y b))}.
  Proof.
    induction h as [| r [i e] t p w hw [y [hy [e1 e2]]]].
    - refine ((fun _ => 0); (fun _ => _, (_, _))).
      + linarith.
      + apply path_forall; intro j. exact (dot_zero_r (matrix_transpose A j))^.
      + exact (dot_zero_l b)^.
    - destruct e.
      refine ((fun l => t * fbasis m i l + y l); (fun l => _, (_, _))).
      + pose proof (hy l) as q.
        assert (q' : 0 ≤ t * fbasis m i l).
        { apply ordered_ring_mult_nonneg; [exact p |]. unfold fbasis, kronecker.
          destruct (dec_paths l i); [exact ordered_ring_zero_le_one | linarith]. }
        linarith.
      + apply path_forall; intro j. cbn.
        refine (_ @ (dot_comm _ _)^).
        refine (_ @ (dot_row_plus_scale t (fbasis m i) y (matrix_transpose A j))^).
        refine (ap011 plus _ (ap10 e1 j @ dot_comm _ _)).
        refine (ap (mult t) _). exact (dot_comm _ _ @ dot_fbasis_r _ i)^.
      + cbn. refine (_ @ (dot_row_plus_scale t (fbasis m i) y b)^).
        refine (ap011 plus _ e2).
        refine (ap (mult t) _). exact (dot_comm _ _ @ dot_fbasis_r _ i)^.
  Qed.

  (** * 3. Farkas's lemma for [A x ≤ b] *)

  Theorem farkas_alternative {m n : nat} (A : matrix (R := F) m n) (b : fvec m)
    : {x : fvec n & forall i, matrix_apply A x i ≤ b i}
      + {y : fvec m & prod (forall i, 0 ≤ y i)
                        (prod (matrix_apply (matrix_transpose A) y = 0) (dot y b < 0))}.
  Proof.
    destruct (fm_alternative n (fin_list m (matrix_rows A b))) as [[x hx] | [c [kc hc]]].
    - left. exact (x; for_all_fin_list _ m _ hx).
    - right.
      pose proof (cone_mono _ _ (fun r i => cone_of_mem _ r (inlist_fin_list m _ r i)) _ hc)
        as hc'.
      destruct (cone_weights A b _ hc') as [y [hy [e1 e2]]].
      exact (y; (hy, (e1^, transport (fun w => w < 0) e2 kc))).
  Qed.

  Theorem farkas_exclusive {m n : nat} (A : matrix (R := F) m n) (b : fvec m)
    (x : fvec n) (hx : forall i, matrix_apply A x i ≤ b i)
    (y : fvec m) (hy : forall i, 0 ≤ y i) (e : matrix_apply (matrix_transpose A) y = 0)
    (k : dot y b < 0) : Empty.
  Proof.
    pose proof (dot_le_of_le y _ _ hy hx) as q.
    assert (e' : dot y (matrix_apply A x) = 0).
    { exact (dot_comm _ _ @ dot_matrix_apply A x y @ ap (dot x) e @ dot_zero_r x). }
    linarith.
  Qed.

  Corollary farkas {m n : nat} (A : matrix (R := F) m n) (b : fvec m)
    : {x : fvec n & forall i, matrix_apply A x i ≤ b i}
      <-> (forall y : fvec m, (forall i, 0 ≤ y i) ->
             matrix_apply (matrix_transpose A) y = 0 -> 0 ≤ dot y b).
  Proof.
    split.
    - intros [x hx] y hy e. destruct (le_lt_dec 0 (dot y b)) as [k | k]; [exact k |].
      destruct (farkas_exclusive A b x hx y hy e k).
    - intro h. destruct (farkas_alternative A b) as [s | [y [hy [e k]]]]; [exact s |].
      pose proof (h y hy e). assert (z : Empty) by linarith. destruct z.
  Qed.

End Farkas.
