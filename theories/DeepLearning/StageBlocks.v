(** The blocks of the stages (eq. 114). Stage [j] of the recursion
    (DeepLearning/MaxMarginStages) has spanned the set [T_j] of indices
    ([st_T (mm_stage j)]), the paper's [S₁ ∪ ⋯ ∪ S_j], with [T_0]
    empty; its support among the data ([stage_supp j]) is the paper's
    [S_{j+1}], and [T_{j+1} = T_j ∪ S_{j+1}] ([stage_T_succ]). So the
    sets grow ([stage_T_mono]), and the block
    [Q_j = P̄_{T_j} - P̄_{T_{j+1}}] ([stage_block],
    DeepLearning/BlockProjection's [bproj]) is the paper's [Q_{j+1}].

    Eq. 114 holds in the telescoping form
    [v = Σ_{j<m} Q_j v + P̄_{T_m} v] ([blocks_decomp]); the blocks are
    orthogonal to each other ([stage_block_orth_l], [stage_block_orth_r])
    and to [P̄_{T_m}] for [j < m] ([cproj_stage_block]), and [Q_j] kills
    the points of [T_j] ([stage_block_point]), so those of every earlier
    support ([stage_block_supp]). It does not kill the points of a later
    support: for [n ∈ S_l] with [l > j], [Q_j xₙ] need not be [0]. So
    eq. 112, projected on the blocks, is block-triangular, not
    block-diagonal as Appendix C.5 has it.

    Lemma 18 holds for each stage block, with the points of its support
    ([stage_block_lemma18], by [BlockProjection.block_lemma18]), and its
    solution is unique ([stage_block_unique]).

    The stages are built by [mm_stage], which assumes excluded middle
    and countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.5, eqs. 112-116 (p. 41).

    Contents:
    1. The sets of the stages
    2. The blocks and eq. 114
    3. Lemma 18 for a stage block
    4. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct OrthogonalProjection.
From Quince.DeepLearning Require Import LogisticSeparable MaxMarginStep MaxMarginStages
  BlockProjection QuadSystem.

Local Open Scope hierarchy_scope.

Section Blocks.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X).

  #[local] Existing Instance R_decpaths.

  Local Notation stT j := (st_T X (mm_stage X sep j)).

  (** * 1. The sets of the stages *)

  (** Stage [j]'s support among the data, the paper's [S_{j+1}]. *)
  Definition stage_supp `{lem : ExcludedMiddle} `{ua : Univalence} (j : nat) : Fin N -> Bool
    := lift_supp X (st_idx X (mm_stage X sep j)) (stT j) (st_wh X (mm_stage X sep j))
         (mm_stage X sep j).2.2.2.2.

  Lemma st_T_step `{lem : ExcludedMiddle} `{ua : Univalence} (s : StageState X)
    : st_T X (mm_stage_step X s) = next_T X (st_idx X s) (st_T X s) (st_wh X s) s.2.2.2.2.
  Proof. destruct s as [K [idx [T [wh hwh]]]]. reflexivity. Qed.

  (** [T_{j+1} = T_j ∪ S_{j+1}]. *)
  Lemma stage_T_succ `{lem : ExcludedMiddle} `{ua : Univalence}
      (j : nat) : stT j.+1 = fun i => orb (stT j i) (stage_supp j i).
  Proof. exact (st_T_step (mm_stage X sep j)). Qed.

  Lemma stage_T_sub_succ `{lem : ExcludedMiddle} `{ua : Univalence}
      (j : nat) : SubIdx (stT j) (stT j.+1).
  Proof. intros i e. rewrite stage_T_succ. cbn beta. rewrite e. reflexivity. Qed.

  Lemma stage_supp_T `{lem : ExcludedMiddle} `{ua : Univalence}
      (j : nat) (i : Fin N) (e : stage_supp j i = true) : stT j.+1 i = true.
  Proof. rewrite stage_T_succ. cbn beta. rewrite e. destruct (stT j i); reflexivity. Qed.

  Lemma stage_T_cover `{lem : ExcludedMiddle} `{ua : Univalence}
      (j : nat) (i : Fin N) (e : stT j.+1 i = true)
    : ((stT j i = true) + (stage_supp j i = true))%type.
  Proof.
    rewrite stage_T_succ in e. cbn beta in e.
    destruct (stT j i); [left; reflexivity | right; exact e].
  Qed.

  Lemma stage_T_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      (j m : nat) (h : (j <= m)%nat) : SubIdx (stT j) (stT m).
  Proof.
    induction m as [| m IH].
    - rewrite (path_zero_leq_zero_r j h). intros i e. exact e.
    - destruct (leq_succ_dichotomy h) as [p | l].
      + rewrite p. intros i e. exact e.
      + intros i e. exact (stage_T_sub_succ m i (IH l i e)).
  Qed.

  (** * 2. The blocks and eq. 114 *)

  (** [Q_j = P̄_{T_j} - P̄_{T_{j+1}}], the paper's [Q_{j+1}]. *)
  Definition stage_block `{lem : ExcludedMiddle} `{ua : Univalence}
      (j : nat) (u : fvec (R := R) d) : fvec (R := R) d
    := bproj X (stT j) (stT j.+1) u.

  (** [Σ_{j<m} Q_j v]. *)
  Fixpoint blocks_upto `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (v : fvec (R := R) d) : fvec (R := R) d
    := match m with
       | O => 0
       | S m' => blocks_upto m' v + stage_block m' v
       end.

  Lemma cproj_stage0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : fvec (R := R) d) : cproj X (stT 0) v = v.
  Proof. apply cproj_fix. intro i. rewrite (mask_false X _ i idpath). exact (dot_zero_l _). Qed.

  (** Eq. 114: [v = Σ_{j<m} Q_j v + P̄_{T_m} v]. *)
  Theorem blocks_decomp `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (v : fvec (R := R) d)
    : blocks_upto m v + cproj X (stT m) v = v.
  Proof.
    induction m as [| m IH].
    - rewrite cproj_stage0. apply path_forall; intro k. change (0 + v k = v k). cring_paths.
    - apply path_forall; intro k. pose proof (ap10 IH k) as e.
      change (blocks_upto m v k + cproj X (stT m) v k = v k) in e.
      change (blocks_upto m v k + (cproj X (stT m) v k + - cproj X (stT m.+1) v k)
              + cproj X (stT m.+1) v k = v k).
      rewrite <- e. cring_paths.
  Qed.

  (** [P̄_T] kills the points of [T]. *)
  Lemma cproj_point `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) (i : Fin N) (e : T i = true) : cproj X T (X i) = 0.
  Proof.
    apply cproj_zero. apply span_of_perp. intros z hz.
    rewrite <- (mask_true X T i e). exact (hz i).
  Qed.

  Lemma stage_block_point `{lem : ExcludedMiddle} `{ua : Univalence}
      (j : nat) (i : Fin N) (e : stT j i = true)
    : stage_block j (X i) = 0.
  Proof.
    unfold stage_block, bproj.
    rewrite (cproj_point _ i e), (cproj_point _ i (stage_T_sub_succ j i e)).
    apply path_forall; intro k. change (0 + - 0 = (0 : R)). cring_paths.
  Qed.

  (** [Q_j xₙ = 0] for [n ∈ S_{l+1}], [l < j]. *)
  Lemma stage_block_supp `{lem : ExcludedMiddle} `{ua : Univalence}
      (j l : nat) (h : (l < j)%nat) (i : Fin N) (e : stage_supp l i = true)
    : stage_block j (X i) = 0.
  Proof. exact (stage_block_point j i (stage_T_mono l.+1 j h i (stage_supp_T l i e))). Qed.

  (** [P̄_{T_m} Q_j = 0] for [j < m]. *)
  Lemma cproj_stage_block `{lem : ExcludedMiddle} `{ua : Univalence}
      (j m : nat) (h : (j < m)%nat) (u : fvec (R := R) d)
    : cproj X (stT m) (stage_block j u) = 0.
  Proof.
    unfold stage_block, bproj. rewrite cproj_minus.
    rewrite (cproj_nest_r X _ _ (stage_T_mono j m (leq_succ_l h))),
      (cproj_nest_r X _ _ (stage_T_mono j.+1 m h)).
    apply path_forall; intro k. change (cproj X (stT m) u k + - cproj X (stT m) u k = 0).
    cring_paths.
  Qed.

  (** [Q_l Q_j = 0] for [j < l]. *)
  Lemma stage_block_orth_l `{lem : ExcludedMiddle} `{ua : Univalence}
      (j l : nat) (h : (j < l)%nat) (u : fvec (R := R) d)
    : stage_block l (stage_block j u) = 0.
  Proof.
    unfold stage_block at 1, bproj.
    rewrite (cproj_stage_block j l h), (cproj_stage_block j l.+1 (leq_succ_r h)).
    apply path_forall; intro k. change (0 + - 0 = (0 : R)). cring_paths.
  Qed.

  (** [Q_j Q_l = 0] for [j < l]. *)
  Lemma stage_block_orth_r `{lem : ExcludedMiddle} `{ua : Univalence}
      (j l : nat) (h : (j < l)%nat) (u : fvec (R := R) d)
    : stage_block j (stage_block l u) = 0.
  Proof.
    unfold stage_block, bproj.
    rewrite (cproj_minus X (stT j) (cproj X (stT l) u) (cproj X (stT l.+1) u)),
      (cproj_minus X (stT j.+1) (cproj X (stT l) u) (cproj X (stT l.+1) u)).
    rewrite (cproj_nest_l X _ _ (stage_T_mono j l (leq_succ_l h))),
      (cproj_nest_l X _ _ (stage_T_mono j l.+1 (leq_succ_r (leq_succ_l h)))),
      (cproj_nest_l X _ _ (stage_T_mono j.+1 l h)),
      (cproj_nest_l X _ _ (stage_T_mono j.+1 l.+1 (leq_succ_r h))).
    apply path_forall; intro k.
    change (cproj X (stT l) u k + - cproj X (stT l.+1) u k
            + - (cproj X (stT l) u k + - cproj X (stT l.+1) u k) = 0).
    cring_paths.
  Qed.

  (** * 3. Lemma 18 for a stage block *)

  (** Eq. 112 projected on [Q_j], with the points of [S_{j+1}]. *)
  Theorem stage_block_lemma18 `{lem : ExcludedMiddle} `{ua : Univalence}
      (j : nat) (beta : Fin N -> R) (hb : forall i, 0 < beta i)
    (r : fvec (R := R) d)
    : {w : fvec (R := R) d
       & (stage_block j w = w)
         * (stage_block j (quad_comb (mask X (stage_supp j)) beta w) = stage_block j r)}%type.
  Proof.
    exact (block_lemma18 X (stT j) (stT j.+1) (stage_T_sub_succ j) (stage_supp j)
             (stage_T_cover j) beta hb r).
  Qed.

  Theorem stage_block_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (j : nat) (beta : Fin N -> R) (hb : forall i, 0 < beta i)
    (w1 w2 : fvec (R := R) d) (h1 : stage_block j w1 = w1) (h2 : stage_block j w2 = w2)
    (e : stage_block j (quad_comb (mask X (stage_supp j)) beta w1)
         = stage_block j (quad_comb (mask X (stage_supp j)) beta w2))
    : w1 = w2.
  Proof.
    pose proof (bproj_self_adj X (stT j) (stT j.+1)) as hs.
    pose proof (bproj_idem X (stT j) (stT j.+1) (stage_T_sub_succ j)) as hi.
    pose proof (bproj_rank X (stT j) (stT j.+1) (stage_T_sub_succ j) (stage_supp j)
                  (stage_T_cover j)) as hr.
    apply (quad_comb_unique _ beta hb w1 w2 (range_in_span _ _ hs hi hr w1 h1)
             (range_in_span _ _ hs hi hr w2 h2)).
    rewrite <- (proj_quad_comb _ _ hs beta w1 h1), <- (proj_quad_comb _ _ hs beta w2 h2).
    exact e.
  Qed.

End Blocks.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X).

  #[local] Existing Instance R_decpaths.

  Example stage_block_at `{lem : ExcludedMiddle} `{ua : Univalence} (j : nat) (u : fvec (R := R) d)
    : stage_block X sep j u
      = cproj X (st_T X (mm_stage X sep j)) u - cproj X (st_T X (mm_stage X sep j.+1)) u
    := idpath.

  Example blocks_upto_one `{lem : ExcludedMiddle} `{ua : Univalence} (v : fvec (R := R) d)
    : blocks_upto X sep 1 v = 0 + stage_block X sep 0 v
    := idpath.

  Example stage_supp_at `{lem : ExcludedMiddle} `{ua : Univalence} (j : nat)
    : stage_supp X sep j
      = lift_supp X (st_idx X (mm_stage X sep j)) (st_T X (mm_stage X sep j))
          (st_wh X (mm_stage X sep j)) (mm_stage X sep j).2.2.2.2
    := idpath.

  (** The first block is [I - P̄_{T_1}]. *)
  Example stage_block_zero `{lem : ExcludedMiddle} `{ua : Univalence} (u : fvec (R := R) d)
    : stage_block X sep 0 u = u - cproj X (st_T X (mm_stage X sep 1)) u.
  Proof. unfold stage_block, bproj. rewrite cproj_stage0. reflexivity. Qed.

End Examples.
