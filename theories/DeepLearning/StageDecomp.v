(** The decomposition of eq. 67. At stage [m] of the recursion
    (DeepLearning/MaxMarginStages; the paper's stage [m + 1]),
    [ŵ_{m+1} = η Σ_{n ∈ S_{m+1}} exp(-⟨xₙ, w̃⟩) xₙ
    - η Σ_{k ≤ m} [Σ_{n ∈ S_k} exp(-⟨xₙ, w̃⟩) xₙ xₙᵀ] w̌_{k,m+1}]
    ([w_hat_eq67]), with [w̃] of eqs. 63-64 (DeepLearning/StageTildes)
    and [w̌] of eqs. 65-66 (DeepLearning/StageChecks).

    Eq. 63 sums over the stage's own list of points ([Fin K], through
    [st_idx]), and eq. 65 over the data ([Fin N], through [stage_supp]).
    The stage lists no point twice ([stage_idx_inj]), so the two sums
    agree ([sum_hit]). On [S_{m+1}], the exponent of eq. 63,
    [Σ_{l ≤ m} ⟨xₙ, w̃_l⟩], is [⟨xₙ, w̃⟩] ([dot_tilde_total]): each later
    [w̃_l] is orthogonal to the span of [T_l], which holds [xₙ] (eq. 64),
    and the stages after the stopping stage add nothing. Then eq. 67 is
    eq. 63 with [P̄_{T_m} xₙ = xₙ - P_{T_m} xₙ] and eq. 65 for the second
    part. The paper calls the decomposition unique; its parts are, by
    [StageTildes.w_tilde_unique] and [StageChecks.w_check_unique].

    The stages are built by [mm_stage], which assumes excluded middle
    and countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.1, eq. 67 (p. 28).

    Contents:
    1. Sums over an injective list
    2. The stages' lists, the exponent, and eq. 67
    3. Examples

    Layer: DeepLearning.
    Dependencies: DeepLearning StageChecks, StageBlocks, StageTildes,
    StageTilde, QuadSystem, BlockProjection, MaxMarginStages,
    MaxMarginStep, MaxMarginStage, MaxMargin, LogisticSeparable;
    LinearAlgebra DotProduct, EuclideanNorm, VectorSpace,
    OrthogonalProjection; Combinatorics ListSum, FiniteSum,
    FiniteSumRing, FinSubsets, FinSubsetEnum; Algebra Module,
    FreeModule, FreeModuleRec; Analysis Exp; Numbers Linarith; Reals
    Axioms, Ring, Order, Inequalities; Hierarchy FinSets, Operations,
    Notations, Projective; HoTT Basics, Types, Spaces.Nat,
    Truncations.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Projective.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.Algebra Require Import Module FreeModule FreeModuleRec.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing FinSubsets FinSubsetEnum.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm VectorSpace
  OrthogonalProjection.
From Quince.DeepLearning Require Import LogisticSeparable MaxMargin MaxMarginStage MaxMarginStep
  MaxMarginStages BlockProjection QuadSystem StageTilde StageTildes StageBlocks StageChecks.

Local Open Scope hierarchy_scope.

(** * 1. Sums over an injective list *)

Section Reindex.

  Context `{Funext} {K N : nat} (idx : Fin K -> Fin N)
    (inj : forall k k', idx k = idx k' -> k = k') (S : Fin K -> Bool).

  (** The indices of [Fin N] hit by [idx] on [S], as [MaxMarginStep.lift_supp] has them. *)
  Definition hit (i : Fin N) : Bool
    := fin_any K (fun k => andb (S k) (if dec (idx k = i) then true else false)).

  Lemma sum_hit (g : Fin N -> R)
    : sum_fin K (fun k => if S k then g (idx k) else 0)
      = sum_fin N (fun i => if hit i then g i else 0).
  Proof.
    pose (D := fun k i => if andb (S k) (if dec (idx k = i) then true else false)
                          then g i else 0).
    transitivity (sum_fin K (fun k => sum_fin N (fun i => D k i))).
    - apply sum_fin_ext. intro k. symmetry.
      refine (sum_fin_single N (fun i => D k i) (idx k) _ @ _).
      + intros i ni. unfold D. destruct (dec (idx k = i)) as [p | _];
          [destruct (ni p^) | destruct (S k); reflexivity].
      + unfold D. destruct (dec (idx k = idx k)) as [_ | c]; [| destruct (c idpath)].
        destruct (S k); reflexivity.
    - refine (sum_fin_swap K N D @ _). apply sum_fin_ext. intro i.
      destruct (bool_cases (hit i)) as [t | f].
      + rewrite t. destruct (fin_any_witness K _ t) as [k0 hk0].
        refine (sum_fin_single K (fun k => D k i) k0 _ @ _).
        * intros k nk. unfold D. destruct (S k); [| reflexivity].
          destruct (dec (idx k = i)) as [p | _]; [| reflexivity].
          destruct (bool_cases (S k0)) as [s | s]; rewrite s in hk0; cbn in hk0;
            [| destruct (false_ne_true hk0)].
          destruct (dec (idx k0 = i)) as [p0 | _]; [| destruct (false_ne_true hk0)].
          destruct (nk (inj k k0 (p @ p0^))).
        * unfold D. rewrite hk0. reflexivity.
      + rewrite f. apply sum_fin_vanish. intro k. unfold D.
        destruct (bool_cases (andb (S k) (if dec (idx k = i) then true else false))) as [c | c];
          [| rewrite c; reflexivity].
        assert (a : hit i = true) by exact (fin_any_intro K _ k c).
        rewrite f in a. destruct (false_ne_true a).
  Qed.

End Reindex.

(** * 2. The stages' lists, the exponent, and eq. 67 *)

Section Decomp.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta).

  #[local] Existing Instance R_decpaths.

  Local Notation stage m := (mm_stage X sep m).
  Local Notation stT j := (st_T X (mm_stage X sep j)).

  Lemma step_idx_inj (s : StageState X)
    (inj : forall k k', st_idx X s k = st_idx X s k' -> k = k')
    : forall k k', st_idx X (mm_stage_step X s) k = st_idx X (mm_stage_step X s) k' -> k = k'.
  Proof.
    destruct s as [K [idx [T [wh hwh]]]]. intros k k' e.
    exact (sub_enum_inj _ _ k k' (inj _ _ e)).
  Qed.

  (** Each stage lists its points without repetition. *)
  Lemma stage_idx_inj (m : nat)
    : forall k k', st_idx X (stage m) k = st_idx X (stage m) k' -> k = k'.
  Proof.
    induction m as [| m IH].
    - intros k k' e. exact e.
    - exact (step_idx_inj _ IH).
  Qed.

  (** A later [w̃_l] is orthogonal to the points of [S_{m+1}]. *)
  Lemma dot_tilde_acc_after (m : nat) (i : Fin N) (e : stage_supp X sep m i = true)
    : forall j, (m.+1 <= j)%nat
      -> dot (X i) (tilde_acc X sep eta heta j) = dot (X i) (tilde_acc X sep eta heta m.+1).
  Proof.
    intro j. induction j as [| j IH]; intro l.
    - destruct (not_lt_zero_r _ l).
    - destruct (leq_succ_dichotomy l) as [p | l'].
      + rewrite p. reflexivity.
      + rewrite (tilde_acc_succ X sep eta heta j), dot_plus_r, (IH l').
        rewrite <- (fst (w_tilde_cond X sep eta heta j)).
        rewrite <- (cproj_self_adj X (stT j) (X i)).
        rewrite (cproj_point X (stT j) i
                   (stage_T_mono X sep m.+1 j l' i (stage_supp_T X sep m i e))).
        rewrite dot_zero_l. ring_paths.
  Qed.

  (** On [S_{m+1}], [⟨xₙ, w̃⟩ = Σ_{l ≤ m} ⟨xₙ, w̃_l⟩]. *)
  Theorem dot_tilde_total (m : nat) (i : Fin N) (e : stage_supp X sep m i = true)
    : dot (X i) (w_tilde_total X sep eta heta) = dot (X i) (tilde_acc X sep eta heta m.+1).
  Proof.
    rewrite (w_tilde_total_stop X sep eta heta).
    apply (dot_tilde_acc_after m i e).
    destruct (stop_stage X sep) as [M [[hM hK] hmin]]. cbn.
    destruct (leq_dichotomy M m) as [l | l]; [| exact l].
    destruct (lift_supp_witness X _ _ _ _ i e) as [k _].
    revert k. rewrite (stage_K_after X sep M m l hK). intros [].
  Qed.

  Local Notation ss m := (s_supp _ (st_wh X (mm_stage X sep m)) (mm_stage X sep m).2.2.2.2).

  (** Eq. 67: [ŵ_{m+1} = η Σ_{n ∈ S_{m+1}} exp(-⟨xₙ, w̃⟩) xₙ
      - η Σ_{k ≤ m} [Σ_{n ∈ S_k} exp(-⟨xₙ, w̃⟩) xₙ xₙᵀ] w̌_{k,m+1}]. *)
  Theorem w_hat_eq67 (m : nat)
    : st_wh X (stage m)
      = scalar eta (fvec_rec N (mask X (stage_supp X sep m)) (tilde_beta X sep eta heta)
                    - check_sum X sep (tilde_beta X sep eta heta) m (w_check X sep eta heta m)).
  Proof.
    rewrite (w_check_eq65 X sep eta heta m). unfold check_rhs.
    set (v := fvec_rec N (mask X (stage_supp X sep m)) (tilde_beta X sep eta heta)).
    assert (ev : v - (v - cproj X (stT m) v) = cproj X (stT m) v).
    { apply path_forall; intro k. change (v k + - (v k + - cproj X (stT m) v k)
                                           = cproj X (stT m) v k). ring_paths. }
    rewrite ev. apply eq_of_dot_all. intro z.
    rewrite dot_scalar_l, cproj_self_adj. unfold v. rewrite dot_fvec_rec_l.
    rewrite <- (w_tilde_eq63 X sep eta heta m), dot_fvec_rec_l.
    pose (g := fun i => tilde_beta X sep eta heta i * dot (X i) (cproj X (stT m) z)).
    transitivity (eta * sum_fin _ (fun k => if ss m k then g (st_idx X (stage m) k) else 0)).
    - rewrite sum_fin_mult_l. apply sum_fin_ext. intro k. unfold supp_pts.
      destruct (bool_cases (ss m k)) as [t | f].
      + rewrite (mask_true _ _ k t), t.
        change (eta * exp (- dot (X (st_idx X (stage m) k)) (tilde_acc X sep eta heta m.+1))
                * dot (cproj X (stT m) (X (st_idx X (stage m) k))) z
                = eta * (exp (- dot (X (st_idx X (stage m) k)) (w_tilde_total X sep eta heta))
                         * dot (X (st_idx X (stage m) k)) (cproj X (stT m) z))).
        rewrite cproj_self_adj,
          (dot_tilde_total m _ (lift_supp_of X _ _ _ (stage m).2.2.2.2 k t)).
        unfold st_idx. ring_paths.
      + rewrite (mask_false _ _ k f), f, dot_zero_l. ring_paths.
    - apply ap. rewrite (sum_hit _ (stage_idx_inj m) (ss m) g). apply sum_fin_ext. intro i.
      change ((if stage_supp X sep m i then g i else 0)
              = tilde_beta X sep eta heta i
                * dot (if stage_supp X sep m i then X i else 0) (cproj X (stT m) z)).
      destruct (stage_supp X sep m i); [reflexivity |]. rewrite dot_zero_l. ring_paths.
  Qed.

End Decomp.

(** * 3. Examples *)

Section Examples.

  Context `{Funext}.

  Example hit_last
    : hit (K := 3) (N := 3) idmap (fun _ => true) fin_last = true
    := idpath.

  Example hit_none
    : hit (K := 3) (N := 3) idmap (fun _ => false) fin_last = false
    := idpath.

End Examples.
