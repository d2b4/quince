(** One-variable ReLU networks, of any depth, are piecewise linear. By
    induction on the network, every coordinate of every layer is
    piecewise linear on [[a, b]]: an affine map keeps the knots of its
    inputs, and ReLU adds chord zeros (DeepLearning/ReluPiecewiseLinear),
    the input knots kept once and each coordinate's chord zeros
    appended to them.

    Original; Bach, *Learning Theory from First Principles* (author's
    PDF of May 26, 2025), section 9.3.1, p. 256, for the statement in
    one hidden layer ("the output of a neural network has to be
    continuous piecewise affine as well"); the case of any depth is
    proved here by the same route.

    Contents:
    1. Coordinates and their knots
    2. Networks

    Layer: DeepLearning.
    Dependencies: ReluPiecewiseLinear, PiecewiseLinear, Feedforward;
    Tensor AffineLayer; Algebra FreeModule, Matrix, MatrixRing;
    Combinatorics ListSum; Reals Axioms; Hierarchy List, ListLength,
    FinSets, Operations, Notations; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength FinSets Operations Notations.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing.
From Quince.Tensor Require Import AffineLayer.
From Quince.DeepLearning Require Import Feedforward PiecewiseLinear ReluPiecewiseLinear.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Coordinates and their knots *)

(** Every coordinate piecewise linear with the knots [l]. *)
Definition IsPwlVecOn {h : nat} (F : R -> fvec (R := R) h) (a b : R) (l : list R) : Type
  := forall i, IsPwlOn (fun x => F x i) a b l.

Example ispwlvecon_unfold {h : nat} (F : R -> fvec (R := R) h) (a b : R) (l : list R)
  : IsPwlVecOn F a b l = forall i, IsPwlOn (fun x => F x i) a b l
  := idpath.

(** The lists of the coordinates, appended. *)
Fixpoint fin_concat (h : nat) : (Fin h -> list R) -> list R
  := match h with
     | O => fun _ => nil
     | S h' => fun L => fin_concat h' (fun i => L (inl i)) ++ L (inr tt)
     end.

Example fin_concat_two (l1 l2 : list R)
  : fin_concat 2 (fun i => match i with inl _ => l1 | inr _ => l2 end) = (nil ++ l1) ++ l2
  := idpath.

Lemma inlist_fin_concat (h : nat) (L : Fin h -> list R) (i : Fin h) (t : R)
  (ht : InList t (L i))
  : InList t (fin_concat h L).
Proof.
  induction h as [|h IH]; [destruct i|].
  cbn. apply equiv_inlist_app. destruct i as [i | []].
  - left. exact (IH (fun j => L (inl j)) i ht).
  - right. exact ht.
Qed.

Lemma pwl_affine_vec {n h : nat} (W : matrix (R := R) h n) (c : fvec (R := R) h)
  (X : R -> fvec (R := R) n) (a b : R) (l : list R) (hX : IsPwlVecOn X a b l)
  : IsPwlVecOn (fun x => affine W c (X x)) a b l.
Proof.
  intro i. change (IsPwlOn (fun x => sum_fin n (fun j => W i j * X x j) + c i) a b l).
  apply pwl_plus; [|apply pwl_const].
  apply (pwl_sum_fin n (fun j x => W i j * X x j)). intro j. exact (pwl_scal _ _ a b l (hX j)).
Qed.

Lemma length_fin_concat (h c : nat) (L : Fin h -> list R) (hL : forall i, length (L i) = c)
  : length (fin_concat h L) = nat_mul h c.
Proof.
  induction h as [|h IH]; [reflexivity|].
  cbn. rewrite length_app, (IH (fun i => L (inl i)) (fun i => hL (inl i)) ), (hL (inr tt)).
  apply nat_add_comm.
Qed.

(** ReLU on each coordinate keeps the knots [l] and adds each
    coordinate's [succ_zeros]. *)
Lemma pwl_relu_vec {h : nat} (Y : R -> fvec (R := R) h) (a b : R) (l : list R)
  (hY : IsPwlVecOn Y a b l)
  : IsPwlVecOn (fun x => act_vec relu (Y x)) a b
      (l ++ fin_concat h (fun i => succ_zeros (fun x => Y x i) (a :: b :: l))).
Proof.
  intro i. refine (pwl_weaken _ a b _ _ _ (pwl_relu_comp (fun x => Y x i) a b l (hY i))).
  intros t ht. apply equiv_inlist_app. destruct ((equiv_inlist_app _ _ t)^-1 ht) as [h1 | h2].
  - exact (inl h1).
  - right. exact (inlist_fin_concat h (fun i => succ_zeros (fun x => Y x i) (a :: b :: l)) i t h2).
Qed.

(** * 2. Networks *)

(** A ReLU network fed by piecewise-linear inputs is piecewise linear. *)
Theorem ffnet_pwl_vec {n m : nat} (N : ffnet n m) (X : R -> fvec (R := R) n) (a b : R)
  (l : list R) (hX : IsPwlVecOn X a b l)
  : {l' : list R & IsPwlVecOn (fun x => ffnet_eval relu N (X x)) a b l'}.
Proof.
  revert X l hX. induction N as [n m W c | n h m W c N IH]; intros X l hX.
  - exact (l; pwl_affine_vec W c X a b l hX).
  - exact (IH _ _ (pwl_relu_vec _ a b l (pwl_affine_vec W c X a b l hX))).
Qed.

(** A network from [R] to [R], read at a real. *)
Definition net1 (N : ffnet 1 1) (x : R) : R := ffnet_eval relu N (fun _ => x) fin_last.

Example net1_affine (W : matrix (R := R) 1 1) (c : fvec (R := R) 1) (x : R)
  : net1 (ffnet_affine W c) x = sum_fin 1 (fun j => W fin_last j * x) + c fin_last
  := idpath.

(** Every one-variable ReLU network, of any depth, is piecewise linear on
    [[a, b]]. *)
Theorem net1_pwl (N : ffnet 1 1) (a b : R) : {l : list R & IsPwlOn (net1 N) a b l}.
Proof.
  destruct (ffnet_pwl_vec N (fun x _ => x) a b nil (fun _ => pwl_id a b nil)) as [l hl].
  exact (l; hl fin_last).
Qed.
