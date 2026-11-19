(** The vectors [w̌_{k,m}] of eqs. 65-66. At stage [m] of the recursion
    (DeepLearning/MaxMarginStages; the paper's stage [m + 1]) eq. 65 asks
    for [w_j], [j < m] (the paper's [w̌_{j+1,m+1}]), with
    [Σ_{j<m} Σ_{n ∈ S_{j+1}} βₙ ⟨xₙ, w_j⟩ xₙ = r] ([check_sum]), where [r]
    is [Σ_{n ∈ S_{m+1}} βₙ P_{T_m} xₙ] ([check_rhs], written as
    [P_{T_m}] of the sum, by linearity), and eq. 66 asks that each [w_j]
    lie in the range of the block [Q_j] (DeepLearning/StageBlocks).

    Appendix C.5 solves the system one block at a time, but [Q_k] does
    not kill the points of later supports, so the projected system is
    block-triangular. It is solved here by back-substitution from the
    top block ([check_exists]): [Q_{m-1}]'s equation is Lemma 18 for
    that block ([stage_block_lemma18]), and what is left of [r] lies in
    the span of [T_{m-1}], so the lower blocks solve it by induction.
    Uniqueness runs in the same order ([check_unique]). Any [r] in the
    span of [T_m] and any weights [βₙ > 0] are allowed; [w_check] takes
    eq. 65's weights [exp(-⟨xₙ, w̃⟩)] with [w̃] of eq. 63
    (DeepLearning/StageTildes), and [w_check_eq65], [w_check_cond] and
    [w_check_unique] are eqs. 65-66 with uniqueness.

    The stages are built by [mm_stage], which assumes excluded middle
    and countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.1, eqs. 65-66 (p. 27), and
    Appendix C.5, eqs. 112-118 (pp. 41-42).

    Contents:
    1. Linearity of the projections
    2. The system of eq. 65 and its back-substitution
    3. Eqs. 65-66 at the weights of [w̃]
    4. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.Algebra Require Import FreeModule FreeModuleRec.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm VectorSpace
  OrthogonalProjection.
From Quince.DeepLearning Require Import LogisticSeparable MaxMarginStages
  BlockProjection QuadSystem StageTildes StageBlocks.

Local Open Scope hierarchy_scope.

Section Checks.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X)
    (beta : Fin N -> R) (hb : forall i, 0 < beta i).

  #[local] Existing Instance R_decpaths.

  Local Notation stT j := (st_T X (mm_stage X sep j)).
  Local Notation A j w := (quad_comb (mask X (stage_supp X sep j)) beta w).

  (** * 1. Linearity of the projections *)

  Lemma cproj_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) (u v : fvec (R := R) d)
    : cproj X T (u + v) = cproj X T u + cproj X T v.
  Proof.
    apply eq_of_dot_all. intro z.
    rewrite (cproj_self_adj X T (u + v) z), (dot_plus_l u v),
      (dot_plus_l (cproj X T u) (cproj X T v)), (cproj_self_adj X T u z),
      (cproj_self_adj X T v z).
    reflexivity.
  Qed.

  Lemma cproj_vzero `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) : cproj X T 0 = 0.
  Proof. apply cproj_zero. apply span_of_perp. intros w hw. exact (dot_zero_l _). Qed.

  Lemma cproj_sub_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (T T' : Fin N -> Bool) (h : SubIdx T T') (z : fvec (R := R) d)
    (hz : cproj X T z = 0)
    : cproj X T' z = 0.
  Proof. rewrite <- (cproj_nest_r X T T' h z), hz. exact (cproj_vzero T'). Qed.

  Lemma vzero_plus `{ua : Univalence} (u : fvec (R := R) d) : 0 + u = u.
  Proof. apply path_forall; intro k. change (0 + u k = u k). cring_paths. Qed.

  Lemma stage_block_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      (j : nat) (u v : fvec (R := R) d)
    : stage_block X sep j (u + v) = stage_block X sep j u + stage_block X sep j v.
  Proof.
    unfold stage_block, bproj. rewrite (cproj_plus (stT j) u v), (cproj_plus (stT j.+1) u v).
    apply path_forall; intro k.
    change (cproj X (stT j) u k + cproj X (stT j) v k
            + - (cproj X (stT j.+1) u k + cproj X (stT j.+1) v k)
            = cproj X (stT j) u k + - cproj X (stT j.+1) u k
              + (cproj X (stT j) v k + - cproj X (stT j.+1) v k)).
    cring_paths.
  Qed.

  (** A vector of the span of [T_k] has no [Q_k] part. *)
  Lemma stage_block_of_cproj `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (z : fvec (R := R) d) (hz : cproj X (stT k) z = 0)
    : stage_block X sep k z = 0.
  Proof.
    unfold stage_block, bproj.
    rewrite hz, (cproj_sub_zero _ _ (stage_T_sub_succ X sep k) z hz).
    apply path_forall; intro i. change (0 + - 0 = (0 : R)). cring_paths.
  Qed.

  (** [Σ_{n ∈ S_{j+1}} βₙ ⟨xₙ, w⟩ xₙ] lies in the span of [T_{j+1}]. *)
  Lemma cproj_quad `{lem : ExcludedMiddle} `{ua : Univalence}
      (j : nat) (w : fvec (R := R) d) : cproj X (stT j.+1) (A j w) = 0.
  Proof.
    apply cproj_zero.
    exact (in_span_mask_mono X _ _ (stage_supp_T X sep j) _ (span_combination _ _)).
  Qed.

  (** * 2. The system of eq. 65 and its back-substitution *)

  (** [Σ_{j<m} Σ_{n ∈ S_{j+1}} βₙ ⟨xₙ, w_j⟩ xₙ], eq. 65's right side. *)
  Fixpoint check_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (w : nat -> fvec (R := R) d) : fvec (R := R) d
    := match m with
       | O => 0
       | S m' => check_sum m' w + A m' (w m')
       end.

  Lemma cproj_check_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (w : nat -> fvec (R := R) d)
    : cproj X (stT m) (check_sum m w) = 0.
  Proof.
    induction m as [| m IH].
    - exact (cproj_vzero _).
    - change (cproj X (stT m.+1) (check_sum m w + A m (w m)) = 0).
      rewrite cproj_plus, (cproj_sub_zero _ _ (stage_T_sub_succ X sep m) _ IH), cproj_quad.
      exact (vzero_plus 0).
  Qed.

  Lemma check_sum_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (w w' : nat -> fvec (R := R) d)
    (h : forall j, (j < m)%nat -> w j = w' j)
    : check_sum m w = check_sum m w'.
  Proof.
    induction m as [| m IH]; [reflexivity |].
    change (check_sum m w + A m (w m) = check_sum m w' + A m (w' m)).
    rewrite (IH (fun j l => h j (leq_succ_r l))), (h m (leq_refl _)). reflexivity.
  Qed.

  Lemma check_lt_succ (j m : nat) (l : (j < m.+1)%nat) : ((j = m) + (j < m)%nat)%type.
  Proof.
    destruct (leq_succ_dichotomy l) as [p | l'].
    - left. exact (path_nat_succ _ _ p).
    - right. exact l'.
  Qed.

  (** Eqs. 65-66 at stage [m], by back-substitution over the blocks: for [r] in the span
      of [T_m], there are [w_j], [j < m], each in the range of [Q_j], with
      [Σ_{j<m} Σ_{n ∈ S_{j+1}} βₙ ⟨xₙ, w_j⟩ xₙ = r]. The top block is solved first. *)
  Theorem check_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (r : fvec (R := R) d) (hr : cproj X (stT m) r = 0)
    : {w : nat -> fvec (R := R) d
       & (forall j, (j < m)%nat -> stage_block X sep j (w j) = w j)
         * (check_sum m w = r)}%type.
  Proof.
    revert r hr. induction m as [| m IH]; intros r hr.
    - exists (fun _ => 0). split.
      + intros j l. destruct (not_lt_zero_r _ l).
      + rewrite (cproj_stage0 X sep r) in hr. exact hr^.
    - destruct (stage_block_lemma18 X sep m beta hb r) as [v [hv e]].
      assert (hr' : cproj X (stT m) (r - A m v) = 0).
      { rewrite (cproj_minus X (stT m) r (A m v)).
        unfold stage_block, bproj in e. rewrite hr, cproj_quad in e.
        apply path_forall; intro k. pose proof (ap10 e k) as ek.
        change (cproj X (stT m) (A m v) k + - 0 = cproj X (stT m) r k + - 0) in ek.
        change (cproj X (stT m) r k + - cproj X (stT m) (A m v) k = 0).
        linarith. }
      destruct (IH _ hr') as [w [hw es]].
      exists (fun j => match dec (j = m) with inl _ => v | inr _ => w j end). split.
      + intros j l. destruct (dec (j = m)) as [p | np].
        * rewrite p. exact hv.
        * destruct (check_lt_succ j m l) as [p | l'];
            [destruct (np p) | exact (hw j l')].
      + change (check_sum m (fun j => match dec (j = m) with inl _ => v | inr _ => w j end)
                + A m (match dec (m = m) with inl _ => v | inr _ => w m end) = r).
        destruct (dec (m = m)) as [_ | np]; [| destruct (np idpath)].
        rewrite (check_sum_ext m _ w).
        * rewrite es. apply path_forall; intro k.
          change (r k + - A m v k + A m v k = r k). cring_paths.
        * intros j l. destruct (dec (j = m)) as [p | _]; [| reflexivity].
          rewrite p in l. destruct (lt_irrefl _ l).
  Qed.

  (** The solution is unique; the top block is fixed first. *)
  Theorem check_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (w1 w2 : nat -> fvec (R := R) d)
    (h1 : forall j, (j < m)%nat -> stage_block X sep j (w1 j) = w1 j)
    (h2 : forall j, (j < m)%nat -> stage_block X sep j (w2 j) = w2 j)
    (e : check_sum m w1 = check_sum m w2)
    : forall j, (j < m)%nat -> w1 j = w2 j.
  Proof.
    induction m as [| m IH]; intros j l.
    - destruct (not_lt_zero_r _ l).
    - change (check_sum m w1 + A m (w1 m) = check_sum m w2 + A m (w2 m)) in e.
      assert (em : w1 m = w2 m).
      { apply (stage_block_unique X sep m beta hb _ _ (h1 m (leq_refl _)) (h2 m (leq_refl _))).
        pose proof (ap (stage_block X sep m) e) as e'.
        rewrite (stage_block_plus m (check_sum m w1)), (stage_block_plus m (check_sum m w2)),
          (stage_block_of_cproj m _ (cproj_check_sum m w1)),
          (stage_block_of_cproj m _ (cproj_check_sum m w2)), !vzero_plus in e'.
        exact e'. }
      destruct (check_lt_succ j m l) as [p | l'].
      + rewrite p. exact em.
      + refine (IH (fun i li => h1 i (leq_succ_r li)) (fun i li => h2 i (leq_succ_r li)) _ j l').
        rewrite em in e. apply path_forall; intro k. pose proof (ap10 e k) as ek.
        change (check_sum m w1 k + A m (w2 m) k = check_sum m w2 k + A m (w2 m) k) in ek.
        linarith.
  Qed.

  (** Eq. 65's left side at stage [m]: [Σ_{n ∈ S_{m+1}} βₙ P_{T_m} xₙ], as
      [P_{T_m} (Σ_{n ∈ S_{m+1}} βₙ xₙ)], with [P_{T_m} = I - P̄_{T_m}]. *)
  Definition check_rhs `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) : fvec (R := R) d
    := fvec_rec N (mask X (stage_supp X sep m)) beta
       - cproj X (stT m) (fvec_rec N (mask X (stage_supp X sep m)) beta).

  Lemma cproj_check_rhs `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) : cproj X (stT m) (check_rhs m) = 0.
  Proof.
    unfold check_rhs. rewrite cproj_minus, cproj_idem.
    apply path_forall; intro k.
    change (cproj X (stT m) (fvec_rec N (mask X (stage_supp X sep m)) beta) k
            + - cproj X (stT m) (fvec_rec N (mask X (stage_supp X sep m)) beta) k = 0).
    cring_paths.
  Qed.

End Checks.

Section Eq65.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta).

  #[local] Existing Instance R_decpaths.

  (** * 3. Eqs. 65-66 at the weights of [w̃] *)

  (** Eq. 65's weights [exp(-⟨xₙ, w̃⟩)], with [w̃ = Σ_m w̃_m] of eq. 63. *)
  Definition tilde_beta `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : Fin N) : R := exp (- dot (X i) (w_tilde_total X sep eta heta)).

  Lemma tilde_beta_pos `{lem : ExcludedMiddle} `{ua : Univalence} (i : Fin N) : 0 < tilde_beta i.
  Proof. exact (exp_pos _). Qed.

  (** [w_check m j] is the paper's [w̌_{j+1,m+1}], for [j < m]. *)
  Definition w_check `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) : nat -> fvec (R := R) d
    := (check_exists X sep tilde_beta tilde_beta_pos m (check_rhs X sep tilde_beta m)
          (cproj_check_rhs X sep tilde_beta m)).1.

  (** Eq. 65. *)
  Theorem w_check_eq65 `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat)
    : check_sum X sep tilde_beta m (w_check m) = check_rhs X sep tilde_beta m.
  Proof.
    exact (snd (check_exists X sep tilde_beta tilde_beta_pos m (check_rhs X sep tilde_beta m)
                  (cproj_check_rhs X sep tilde_beta m)).2).
  Qed.

  (** Eq. 66: [w̌_{j+1,m+1}] lies in the range of [Q_{j+1}]. *)
  Theorem w_check_cond `{lem : ExcludedMiddle} `{ua : Univalence} (m j : nat) (l : (j < m)%nat)
    : stage_block X sep j (w_check m j) = w_check m j.
  Proof.
    exact (fst (check_exists X sep tilde_beta tilde_beta_pos m (check_rhs X sep tilde_beta m)
                  (cproj_check_rhs X sep tilde_beta m)).2 j l).
  Qed.

  Theorem w_check_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (w : nat -> fvec (R := R) d)
    (hw : forall j, (j < m)%nat -> stage_block X sep j (w j) = w j)
    (e : check_sum X sep tilde_beta m w = check_rhs X sep tilde_beta m)
    : forall j, (j < m)%nat -> w j = w_check m j.
  Proof.
    apply (check_unique X sep tilde_beta tilde_beta_pos m w (w_check m) hw (w_check_cond m)).
    rewrite e. exact (w_check_eq65 m)^.
  Qed.

End Eq65.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X).

  #[local] Existing Instance R_decpaths.

  Example check_sum_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (beta : Fin N -> R) (w : nat -> fvec (R := R) d)
    : check_sum X sep beta 1 w = 0 + quad_comb (mask X (stage_supp X sep 0)) beta (w 0%nat)
    := idpath.

  Example check_rhs_at `{lem : ExcludedMiddle} `{ua : Univalence} (beta : Fin N -> R) (m : nat)
    : check_rhs X sep beta m
      = fvec_rec N (mask X (stage_supp X sep m)) beta
        - cproj X (st_T X (mm_stage X sep m)) (fvec_rec N (mask X (stage_supp X sep m)) beta)
    := idpath.

  Example tilde_beta_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (eta : R) (heta : 0 < eta) (i : Fin N)
    : tilde_beta X sep eta heta i = exp (- dot (X i) (w_tilde_total X sep eta heta))
    := idpath.

  (** Stage [0] has no blocks below it, so eq. 65's right side is empty there. *)
  Example w_check_zero `{lem : ExcludedMiddle} `{ua : Univalence} (eta : R) (heta : 0 < eta)
    : check_sum X sep (tilde_beta X sep eta heta) 0 (w_check X sep eta heta 0) = 0
    := idpath.

  (** At stage [0], eq. 65's left side vanishes: [P_{T_0} = 0]. *)
  Example check_rhs_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (beta : Fin N -> R) : check_rhs X sep beta 0 = 0.
  Proof.
    unfold check_rhs. rewrite (cproj_stage0 X sep).
    apply path_forall; intro k.
    change (fvec_rec N (mask X (stage_supp X sep 0)) beta k
            + - fvec_rec N (mask X (stage_supp X sep 0)) beta k = 0).
    cring_paths.
  Qed.

End Examples.
