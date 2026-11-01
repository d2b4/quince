(** Feedforward networks. A network alternates affine maps [x ↦ W x + b]
    and an activation [σ] applied in each coordinate, and ends with an
    affine map: [x ↦ W_L σ(⋯ σ(W_1 x + b_1) ⋯) + b_L]. It is an inductive
    family indexed by its input and output widths, so that the widths of
    consecutive layers agree by construction. Composing two networks
    merges the last affine map of the first into the first affine map of
    the second, so the depth of the composite is the sum of the depths
    less one. A network of one hidden layer with one output is a sum of
    neurons [aⱼ σ(wⱼ · x + bⱼ) + c], and the sum of two such networks is
    one, with the hidden units of both. A bound on the width of every
    hidden layer passes to composites. ReLU is the positive part
    [max(z, 0)] of Reals/Parts; it is positively homogeneous and
    1-Lipschitz, and the identity passes through a ReLU layer of twice
    the width, as [z = relu z - relu (-z)].

    Original; Telgarsky, *Deep learning theory lecture notes*, version
    2021-10-27 v0.0-e7150f2d, "Basic setup", the shallow network and
    eq. (1), p. 4, for the definitions. The last activation of eq. (1),
    [σ_L], is taken to be the identity here.

    Contents:
    1. ReLU and activation layers
    2. Networks, their evaluation, depth and width
    3. Composition
    4. Shallow networks and their sums
    5. The identity through a ReLU layer

    Layer: DeepLearning.
    Dependencies: Tensor AffineLayer; LinearAlgebra BlockVector;
    Algebra Module, FreeModule, Matrix, MatrixRing; Combinatorics
    ListSum, FiniteSum, FiniteSumRing; Reals Axioms, Derived, Ring,
    Order, MinMax, Parts, Dist, Abs; Hierarchy FinSets, FinBlocks,
    Operations, Notations; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order MinMax Parts Dist Abs.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import BlockVector.
From Quince.Tensor Require Import AffineLayer.

Local Open Scope hierarchy_scope.

(** * 1. ReLU and activation layers *)

(** ReLU is the positive part; Reals/Parts gives it non-negative, equal
    to [z] for [z ≥ 0] and to [0] for [z ≤ 0]. *)
Definition relu (z : R) : R := pos_part z.

Example relu_at (z : R) : relu z = Rmax z 0 := idpath.

Lemma relu_sub_opp (z : R) : relu z - relu (- z) = z.
Proof. exact (pos_part_minus_neg_part z). Qed.

Lemma relu_homogeneous (c z : R) (hc : 0 ≤ c) : relu (c * z) = c * relu z.
Proof.
  unfold relu, pos_part. refine (_ @ Rmax_mult_l c z 0 hc). apply ap. ring_paths.
Qed.

Lemma relu_lipschitz (y z : R) : Rdist (relu y) (relu z) ≤ Rdist y z.
Proof.
  unfold relu, pos_part. rewrite (Rmax_comm y 0), (Rmax_comm z 0).
  exact (Rmax_dist 0 y z).
Qed.

(** An activation applied in each coordinate. *)
Definition act_vec {n : nat} (sigma : R -> R) (v : fvec (R := R) n) : fvec (R := R) n
  := fun i => sigma (v i).

Example act_vec_at {n : nat} (sigma : R -> R) (v : fvec (R := R) n) (i : Fin n)
  : act_vec sigma v i = sigma (v i)
  := idpath.

(** * 2. Networks, their evaluation, depth and width *)

(** A network from [Rⁿ] to [Rᵐ]: an affine map, or an affine map into a
    hidden layer of width [h], the activation, and a network from [Rʰ]. *)
Inductive ffnet : nat -> nat -> Type :=
| ffnet_affine {n m : nat} (W : matrix (R := R) m n) (b : fvec (R := R) m) : ffnet n m
| ffnet_layer {n h m : nat} (W : matrix (R := R) h n) (b : fvec (R := R) h) (N : ffnet h m)
  : ffnet n m.

Fixpoint ffnet_eval (sigma : R -> R) {n m : nat} (N : ffnet n m)
  : fvec (R := R) n -> fvec (R := R) m
  := match N with
     | @ffnet_affine _ _ W b => affine W b
     | @ffnet_layer _ _ _ W b N' => fun x => ffnet_eval sigma N' (act_vec sigma (affine W b x))
     end.

Example ffnet_eval_layer (sigma : R -> R) {n h m : nat} (W : matrix (R := R) h n)
  (b : fvec (R := R) h) (V : matrix (R := R) m h) (c : fvec (R := R) m) (x : fvec (R := R) n)
  : ffnet_eval sigma (ffnet_layer W b (ffnet_affine V c)) x
    = matrix_apply V (act_vec sigma (matrix_apply W x + b)) + c
  := idpath.

(** The depth counts the affine maps. *)
Fixpoint ffnet_depth {n m : nat} (N : ffnet n m) : nat
  := match N with
     | @ffnet_affine _ _ _ _ => 1%nat
     | @ffnet_layer _ _ _ _ _ N' => S (ffnet_depth N')
     end.

(** The number of hidden units, summed over the hidden layers. *)
Fixpoint ffnet_hidden {n m : nat} (N : ffnet n m) : nat
  := match N with
     | @ffnet_affine _ _ _ _ => 0%nat
     | @ffnet_layer _ h _ _ _ N' => nat_add h (ffnet_hidden N')
     end.

(** Every hidden layer has at most [w] units. *)
Fixpoint ffnet_width_le {n m : nat} (N : ffnet n m) (w : nat) : Type
  := match N with
     | @ffnet_affine _ _ _ _ => Unit
     | @ffnet_layer _ h _ _ _ N' => ((h <= w)%nat * ffnet_width_le N' w)%type
     end.

Example ffnet_width_le_two {n h m : nat} (W : matrix (R := R) h n) (b : fvec (R := R) h)
  (V : matrix (R := R) m h) (c : fvec (R := R) m) (w : nat)
  : ffnet_width_le (ffnet_layer W b (ffnet_affine V c)) w = ((h <= w)%nat * Unit)%type
  := idpath.

Example ffnet_depth_hidden_two {n h m : nat} (W : matrix (R := R) h n) (b : fvec (R := R) h)
  (V : matrix (R := R) m h) (c : fvec (R := R) m)
  : (ffnet_depth (ffnet_layer W b (ffnet_affine V c)),
     ffnet_hidden (ffnet_layer W b (ffnet_affine V c))) = (2%nat, nat_add h 0)
  := idpath.

(** * 3. Composition *)

(** A network after an affine map [W₁ x + b₁] absorbs it into its first
    affine map, [W₂ (W₁ x + b₁) + b₂ = (W₂ W₁) x + (W₂ b₁ + b₂)]. *)
Definition ffnet_pre {n k m : nat} (W1 : matrix (R := R) k n) (b1 : fvec (R := R) k)
  (N2 : ffnet k m) : ffnet n m
  := match N2 in ffnet k' m' return matrix (R := R) k' n -> fvec (R := R) k' -> ffnet n m' with
     | @ffnet_affine _ _ W2 b2 => fun W1 b1 =>
         ffnet_affine (matrix_mult W2 W1) (matrix_apply W2 b1 + b2)
     | @ffnet_layer _ _ _ W2 b2 N2' => fun W1 b1 =>
         ffnet_layer (matrix_mult W2 W1) (matrix_apply W2 b1 + b2) N2'
     end W1 b1.

Example ffnet_pre_affine {n k m : nat} (W1 : matrix (R := R) k n) (b1 : fvec (R := R) k)
  (W2 : matrix (R := R) m k) (b2 : fvec (R := R) m)
  : ffnet_pre W1 b1 (ffnet_affine W2 b2)
    = ffnet_affine (matrix_mult W2 W1) (matrix_apply W2 b1 + b2)
  := idpath.

(** The composite: [N₁]'s last affine map is absorbed by [N₂]. *)
Fixpoint ffnet_comp {n k m : nat} (N1 : ffnet n k) (N2 : ffnet k m) : ffnet n m
  := match N1 in ffnet n' k' return ffnet k' m -> ffnet n' m with
     | @ffnet_affine _ _ W1 b1 => fun N2 => ffnet_pre W1 b1 N2
     | @ffnet_layer _ _ _ W b N1' => fun N2 => ffnet_layer W b (ffnet_comp N1' N2)
     end N2.

Example ffnet_comp_layer {n h k m : nat} (W : matrix (R := R) h n) (b : fvec (R := R) h)
  (W1 : matrix (R := R) k h) (b1 : fvec (R := R) k) (N2 : ffnet k m)
  : ffnet_comp (ffnet_layer W b (ffnet_affine W1 b1)) N2 = ffnet_layer W b (ffnet_pre W1 b1 N2)
  := idpath.

Lemma ffnet_pre_depth {n k m : nat} (W1 : matrix (R := R) k n) (b1 : fvec (R := R) k)
  (N2 : ffnet k m)
  : ffnet_depth (ffnet_pre W1 b1 N2) = ffnet_depth N2.
Proof. destruct N2; reflexivity. Qed.

(** The depth of the composite is the sum of the depths less one. *)
Theorem ffnet_comp_depth {n k m : nat} (N1 : ffnet n k) (N2 : ffnet k m)
  : S (ffnet_depth (ffnet_comp N1 N2)) = nat_add (ffnet_depth N1) (ffnet_depth N2).
Proof.
  induction N1 as [n k W b | n h k W b N1 IH].
  - exact (ap S (ffnet_pre_depth W b N2)).
  - exact (ap S (IH N2)).
Qed.

Lemma ffnet_pre_width {n k m : nat} (W1 : matrix (R := R) k n) (b1 : fvec (R := R) k)
  (N2 : ffnet k m) (w : nat) (h2 : ffnet_width_le N2 w)
  : ffnet_width_le (ffnet_pre W1 b1 N2) w.
Proof. destruct N2; exact h2. Qed.

(** The composite's hidden layers are those of its parts. *)
Theorem ffnet_comp_width {n k m : nat} (N1 : ffnet n k) (N2 : ffnet k m) (w : nat)
  (h1 : ffnet_width_le N1 w) (h2 : ffnet_width_le N2 w)
  : ffnet_width_le (ffnet_comp N1 N2) w.
Proof.
  induction N1 as [n k W b | n h k W b N1 IH].
  - exact (ffnet_pre_width W b N2 w h2).
  - exact (fst h1, IH N2 (snd h1) h2).
Qed.

Section Networks.

  Context `{Funext}.

  Lemma affine_affine {n k m : nat} (W1 : matrix (R := R) k n) (b1 : fvec (R := R) k)
    (W2 : matrix (R := R) m k) (b2 : fvec (R := R) m) (x : fvec (R := R) n)
    : affine W2 b2 (affine W1 b1 x) = affine (matrix_mult W2 W1) (matrix_apply W2 b1 + b2) x.
  Proof.
    unfold affine. rewrite matrix_apply_plus, matrix_apply_mult.
    apply path_forall; intro i.
    change (matrix_apply W2 (matrix_apply W1 x) i + matrix_apply W2 b1 i + b2 i
            = matrix_apply W2 (matrix_apply W1 x) i + (matrix_apply W2 b1 i + b2 i)).
    ring_paths.
  Qed.

  Lemma ffnet_pre_eval (sigma : R -> R) {n k m : nat} (W1 : matrix (R := R) k n)
    (b1 : fvec (R := R) k) (N2 : ffnet k m) (x : fvec (R := R) n)
    : ffnet_eval sigma (ffnet_pre W1 b1 N2) x = ffnet_eval sigma N2 (affine W1 b1 x).
  Proof.
    destruct N2 as [k m W2 b2 | k h m W2 b2 N2]; cbn.
    - exact (affine_affine W1 b1 W2 b2 x)^.
    - exact (ap (fun v => ffnet_eval sigma N2 (act_vec sigma v)) (affine_affine W1 b1 W2 b2 x)^).
  Qed.

  (** The composite computes the composite function. *)
  Theorem ffnet_comp_eval (sigma : R -> R) {n k m : nat} (N1 : ffnet n k) (N2 : ffnet k m)
    (x : fvec (R := R) n)
    : ffnet_eval sigma (ffnet_comp N1 N2) x = ffnet_eval sigma N2 (ffnet_eval sigma N1 x).
  Proof.
    revert N2 x.
    induction N1 as [n k W b | n h k W b N1 IH]; intros N2 x.
    - exact (ffnet_pre_eval sigma W b N2 x).
    - exact (IH _ _).
  Qed.

End Networks.

(** * 4. Shallow networks and their sums *)

(** The shallow network [x ↦ Σⱼ aⱼ σ(wⱼ · x + bⱼ) + c], [wⱼ] the [j]th
    row of [W]. *)
Definition shallow (sigma : R -> R) {n m : nat} (a : fvec (R := R) m)
  (W : matrix (R := R) m n) (b : fvec (R := R) m) (c : R) (x : fvec (R := R) n) : R
  := sum_fin m (fun j => a j * sigma (sum_fin n (fun i => W j i * x i) + b j)) + c.

(** The output weights as a matrix of one row. *)
Definition row_matrix {m : nat} (a : fvec (R := R) m) : matrix (R := R) 1 m := fun _ j => a j.

Example row_matrix_apply {m : nat} (a v : fvec (R := R) m)
  : matrix_apply (row_matrix a) v fin_last = sum_fin m (fun j => a j * v j)
  := idpath.

(** A shallow network is the network of one hidden layer. *)
Theorem shallow_eval (sigma : R -> R) {n m : nat} (a : fvec (R := R) m)
  (W : matrix (R := R) m n) (b : fvec (R := R) m) (c : R) (x : fvec (R := R) n)
  : ffnet_eval sigma (ffnet_layer W b (ffnet_affine (row_matrix a) (fun _ => c))) x fin_last
    = shallow sigma a W b c x.
Proof. reflexivity. Qed.

(** The sum of two shallow networks is the shallow network with the
    hidden units of both, joined by [fin_app]. *)
Theorem shallow_plus (sigma : R -> R) {n m1 m2 : nat}
  (a1 : fvec (R := R) m1) (W1 : matrix (R := R) m1 n) (b1 : fvec (R := R) m1) (c1 : R)
  (a2 : fvec (R := R) m2) (W2 : matrix (R := R) m2 n) (b2 : fvec (R := R) m2) (c2 : R)
  (x : fvec (R := R) n)
  : shallow sigma (fin_app m1 m2 a1 a2) (fin_app m1 m2 W1 W2) (fin_app m1 m2 b1 b2) (c1 + c2) x
    = shallow sigma a1 W1 b1 c1 x + shallow sigma a2 W2 b2 c2 x.
Proof.
  unfold shallow. rewrite sum_fin_split.
  rewrite (sum_fin_ext m1 _ (fun j => a1 j * sigma (sum_fin n (fun i => W1 j i * x i) + b1 j))).
  2:{ intro j. rewrite !fin_app_l. reflexivity. }
  rewrite (sum_fin_ext m2 _ (fun j => a2 j * sigma (sum_fin n (fun i => W2 j i * x i) + b2 j))).
  2:{ intro j. rewrite !fin_app_r. reflexivity. }
  ring_paths.
Qed.

(** * 5. The identity through a ReLU layer *)

(** [I] stacked over [-I], and [[I, -I]] to read the layer back. *)
Definition relu_id_in (n : nat) : matrix (R := R) (nat_add n n) n
  := fin_app n n (identity_matrix n) (fun k l => - identity_matrix n k l).

Definition relu_id_out (n : nat) : matrix (R := R) n (nat_add n n)
  := fun i => fin_app n n (identity_matrix n i) (fun k => - identity_matrix n i k).

Example relu_id_in_at (n : nat) (k l : Fin n)
  : (relu_id_in n (fin_l n n k) l, relu_id_in n (fin_r n n k) l)
    = (kronecker n k l, - kronecker n k l).
Proof. unfold relu_id_in. rewrite fin_app_l, fin_app_r. reflexivity. Qed.

Example relu_id_out_at (n : nat) (i k : Fin n)
  : (relu_id_out n i (fin_l n n k), relu_id_out n i (fin_r n n k))
    = (kronecker n i k, - kronecker n i k).
Proof. unfold relu_id_out. rewrite fin_app_l, fin_app_r. reflexivity. Qed.

Theorem relu_identity_layer `{Funext} {n : nat} (x : fvec (R := R) n)
  : matrix_apply (relu_id_out n) (act_vec relu (matrix_apply (relu_id_in n) x)) = x.
Proof.
  apply path_forall; intro i. unfold matrix_apply. rewrite sum_fin_split.
  rewrite (sum_fin_ext n (fun k => relu_id_out n i (fin_l n n k) * _)
             (fun k => relu (x k) * kronecker n i k)).
  2:{ intro k. unfold relu_id_out, act_vec, relu_id_in. rewrite !fin_app_l.
      rewrite (sum_fin_ext n _ (fun l => x l * kronecker n k l)).
      2:{ intro l. exact (Rmult_comm _ _). }
      rewrite (sum_kronecker n x k). exact (Rmult_comm _ _). }
  rewrite (sum_fin_ext n (fun k => relu_id_out n i (fin_r n n k) * _)
             (fun k => - relu (- x k) * kronecker n i k)).
  2:{ intro k. unfold relu_id_out, act_vec, relu_id_in. rewrite !fin_app_r.
      rewrite (sum_fin_ext n _ (fun l => - x l * kronecker n k l)).
      2:{ intro l. change (- kronecker n k l * x l = - x l * kronecker n k l). ring_paths. }
      rewrite (sum_kronecker n (fun l => - x l) k).
      change (- kronecker n i k * relu (- x k) = - relu (- x k) * kronecker n i k).
      ring_paths. }
  rewrite (sum_kronecker n (fun k => relu (x k)) i), (sum_kronecker n (fun k => - relu (- x k)) i).
  exact (relu_sub_opp (x i)).
Qed.
