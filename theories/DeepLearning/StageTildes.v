(** The vectors [w̃_m] of eqs. 63-64 for every stage, and their sum
    [w̃]. Stage [m] of the recursion (DeepLearning/MaxMarginStages,
    [mm_stage m]) keeps the points of [S̄_m], its separator is
    [ŵ_{m+1}], and its support is [S_{m+1}]; so the paper's [w̃_{m+1}]
    is the vector of DeepLearning/StageTilde for stage [m], here
    [w_tilde m], with the weights

      [βₙ = η exp(-Σ_{l ≤ m} ⟨xₙ, w̃_l⟩)]   (eq. 63, the paper's indices)

    The recursion carries the running sum [Σ_{l<m} w̃_l] ([tilde_acc m]):
    stage [m]'s weights are [η exp(-⟨x_{ι k}, tilde_acc m⟩)]
    ([stage_weights]), positive since [exp] is ([stage_weights_pos]),
    and [w_tilde m] is [StageTilde.stage_tilde] at them. With
    [exp(-⟨x, a + w⟩) = exp(-⟨x, a⟩) exp(-⟨x, w⟩)] this is eq. 63 with
    the whole sum [Σ_{l ≤ m} w̃_l] in the exponent ([w_tilde_eq63]), and
    [w_tilde m] is the only vector that meets eqs. 63-64 there
    ([w_tilde_unique]).

    A stage without points has [w̃ = 0] ([tilde_step_empty]): both sides
    of eq. 63 are empty sums, so uniqueness applies. Every stage after
    the stopping stage [M] has none ([stage_K_after]), so the running
    sum stops growing at [M] ([tilde_acc_after]), and the paper's
    [w̃ = Σ_{m=1}^M w̃_m] is [tilde_acc N] ([w_tilde_total],
    [w_tilde_total_stop]), with no need to compute [M].

    The vectors come from [stage_tilde], which assumes excluded middle,
    and the stages from [mm_stage], which also assumes countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.1, eqs. 63-64 and the
    definition of [w̃] (p. 27).

    Contents:
    1. The weights
    2. The recursion
    3. Eqs. 63-64 at every stage
    4. After the stopping stage
    5. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Algebra Require Import Subgroup Submodule FreeModule FreeModuleRec.
From Quince.LinearAlgebra Require Import DotProduct VectorSpace.
From Quince.Analysis Require Import Exp.
From Quince.DeepLearning Require Import LogisticSeparable MaxMarginStage MaxMarginStep
  MaxMarginStages BlockProjection StageTilde.

Local Open Scope hierarchy_scope.

Section Tildes.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta).

  #[local] Existing Instance R_decpaths.

  (** The points of a stage's support [S], as [StageTilde.tilde_comb] masks them. *)
  Definition supp_pts `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : StageState X) : Fin (st_K X s) -> fvec (R := R) d
    := mask (stage_pts X (st_idx X s) (st_T X s)) (s_supp _ (st_wh X s) s.2.2.2.2).

  (** * 1. The weights *)

  (** Stage [s]'s weights after the running sum [a]: [η exp(-⟨x_{ι k}, a⟩)]. *)
  Definition stage_weights `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : StageState X) (a : fvec (R := R) d) : Fin (st_K X s) -> R
    := fun k => eta * exp (- dot (X (st_idx X s k)) a).

  Lemma stage_weights_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : StageState X) (a : fvec (R := R) d) (k : Fin (st_K X s))
    : 0 < stage_weights s a k.
  Proof. exact (Rmult_lt_0_compat _ _ heta (exp_pos _)). Qed.

  (** [η exp(-⟨x, a + w⟩) = βₖ exp(-⟨x, w⟩)], with [β] the weights after [a]. *)
  Lemma stage_weights_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : StageState X) (a w : fvec (R := R) d)
    : (fun k => eta * exp (- dot (X (st_idx X s k)) (a + w)))
      = (fun k => stage_weights s a k * exp (- dot (X (st_idx X s k)) w)).
  Proof.
    apply path_forall; intro k. unfold stage_weights. rewrite dot_plus_r.
    set (u := dot (X (st_idx X s k)) a). set (v := dot (X (st_idx X s k)) w).
    assert (e : - (u + v) = - u + - v) by cring_paths.
    rewrite e, exp_plus. cring_paths.
  Qed.

  (** * 2. The recursion *)

  (** Stage [s]'s [w̃] after the running sum [a]. *)
  Definition tilde_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : StageState X) (a : fvec (R := R) d) : fvec (R := R) d
    := (stage_tilde X (st_idx X s) (st_T X s) (st_wh X s) s.2.2.2.2
          (stage_weights s a) (stage_weights_pos s a)).1.

  (** [Σ_{l<m} w̃_l]. *)
  Fixpoint tilde_acc `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) : fvec (R := R) d
    := match m with
       | O => 0
       | S m' => tilde_acc m' + tilde_step (mm_stage X sep m') (tilde_acc m')
       end.

  (** The paper's [w̃_{m+1}]. *)
  Definition w_tilde `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) : fvec (R := R) d := tilde_step (mm_stage X sep m) (tilde_acc m).

  (** The paper's [w̃ = Σ_{m=1}^M w̃_m]; [w_tilde_total_stop] shows the
      terms after [M] add nothing. *)
  Definition w_tilde_total `{lem : ExcludedMiddle} `{ua : Univalence}
      : fvec (R := R) d := tilde_acc N.

  Lemma tilde_acc_succ `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) : tilde_acc m.+1 = tilde_acc m + w_tilde m.
  Proof. reflexivity. Qed.

  (** * 3. Eqs. 63-64 at every stage *)

  Lemma tilde_step_cond `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : StageState X) (a : fvec (R := R) d)
    : TildeCond X (st_idx X s) (st_T X s) (st_wh X s) s.2.2.2.2 (tilde_step s a).
  Proof.
    exact (fst (stage_tilde X (st_idx X s) (st_T X s) (st_wh X s) s.2.2.2.2
                  (stage_weights s a) (stage_weights_pos s a)).2).
  Qed.

  (** Eq. 63 with the sum [a + w̃] in the exponent. *)
  Lemma tilde_step_eq63 `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : StageState X) (a : fvec (R := R) d)
    : fvec_rec (st_K X s) (supp_pts s)
        (fun k => eta * exp (- dot (X (st_idx X s k)) (a + tilde_step s a)))
      = st_wh X s.
  Proof.
    rewrite stage_weights_plus.
    exact (snd (stage_tilde X (st_idx X s) (st_T X s) (st_wh X s) s.2.2.2.2
                  (stage_weights s a) (stage_weights_pos s a)).2).
  Qed.

  Lemma tilde_step_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : StageState X) (a w : fvec (R := R) d)
    (c : TildeCond X (st_idx X s) (st_T X s) (st_wh X s) s.2.2.2.2 w)
    (e : fvec_rec (st_K X s) (supp_pts s)
           (fun k => eta * exp (- dot (X (st_idx X s k)) (a + w))) = st_wh X s)
    : w = tilde_step s a.
  Proof.
    apply (stage_tilde_unique X (st_idx X s) (st_T X s) (st_wh X s) s.2.2.2.2
             (stage_weights s a) (stage_weights_pos s a) w (tilde_step s a) c
             (tilde_step_cond s a)).
    unfold tilde_comb. rewrite <- !stage_weights_plus. exact (e @ (tilde_step_eq63 s a)^).
  Qed.

  (** [P_{m-1} w̃_m = 0] and [P̄_m w̃_m = 0] (eq. 64). *)
  Theorem w_tilde_cond `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat)
    : TildeCond X (st_idx X (mm_stage X sep m)) (st_T X (mm_stage X sep m))
        (st_wh X (mm_stage X sep m)) (mm_stage X sep m).2.2.2.2 (w_tilde m).
  Proof. exact (tilde_step_cond _ _). Qed.

  (** [η Σ_{n ∈ S_m} exp(-Σ_{l ≤ m} ⟨xₙ, w̃_l⟩) P̄_{m-1} xₙ = ŵ_m] (eq. 63). *)
  Theorem w_tilde_eq63 `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat)
    : fvec_rec (st_K X (mm_stage X sep m)) (supp_pts (mm_stage X sep m))
        (fun k => eta * exp (- dot (X (st_idx X (mm_stage X sep m) k)) (tilde_acc m.+1)))
      = st_wh X (mm_stage X sep m).
  Proof. exact (tilde_step_eq63 _ _). Qed.

  Theorem w_tilde_unique `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (w : fvec (R := R) d)
    (c : TildeCond X (st_idx X (mm_stage X sep m)) (st_T X (mm_stage X sep m))
           (st_wh X (mm_stage X sep m)) (mm_stage X sep m).2.2.2.2 w)
    (e : fvec_rec (st_K X (mm_stage X sep m)) (supp_pts (mm_stage X sep m))
           (fun k => eta * exp (- dot (X (st_idx X (mm_stage X sep m) k)) (tilde_acc m + w)))
         = st_wh X (mm_stage X sep m))
    : w = w_tilde m.
  Proof. exact (tilde_step_unique _ _ w c e). Qed.

  (** * 4. After the stopping stage *)

  (** A stage without points has [w̃ = 0]. *)
  Lemma tilde_step_empty `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : StageState X) (a : fvec (R := R) d) (e : st_K X s = 0%nat)
    : tilde_step s a = 0.
  Proof.
    symmetry. apply (stage_tilde_unique X (st_idx X s) (st_T X s) (st_wh X s) s.2.2.2.2
                       (stage_weights s a) (stage_weights_pos s a) 0 (tilde_step s a)).
    - exact (tilde_cond_of_span _ _ _ _ _ 0 (subgroup_unit (span _))).
    - exact (tilde_step_cond s a).
    - destruct s as [K [idx [T [wh hwh]]]]. cbn in e.
      destruct K as [| k]; [reflexivity | destruct (neq_nat_zero_succ k e^)].
  Qed.

  Lemma stage_K_after `{lem : ExcludedMiddle} `{ua : Univalence}
      (M m : nat) (hm : (M <= m)%nat) (e : st_K X (mm_stage X sep M) = 0%nat)
    : st_K X (mm_stage X sep m) = 0%nat.
  Proof.
    induction m as [| m IH].
    - rewrite (path_zero_leq_zero_r M hm) in e. exact e.
    - destruct (leq_succ_dichotomy hm) as [p | l].
      + rewrite <- p. exact e.
      + exact (step_K_zero X _ (IH l)).
  Qed.

  Theorem tilde_acc_after `{lem : ExcludedMiddle} `{ua : Univalence}
      (M m : nat) (hm : (M <= m)%nat) (e : st_K X (mm_stage X sep M) = 0%nat)
    : tilde_acc m = tilde_acc M.
  Proof.
    induction m as [| m IH].
    - rewrite (path_zero_leq_zero_r M hm). reflexivity.
    - destruct (leq_succ_dichotomy hm) as [p | l].
      + rewrite p. reflexivity.
      + change (tilde_acc m + w_tilde m = tilde_acc M). unfold w_tilde.
        rewrite (tilde_step_empty _ _ (stage_K_after M m l e)), (IH l).
        apply path_forall; intro j. change (tilde_acc M j + 0 = tilde_acc M j). cring_paths.
  Qed.

  (** [w̃] is the sum up to the stopping stage. *)
  Theorem w_tilde_total_stop `{lem : ExcludedMiddle} `{ua : Univalence}
    : w_tilde_total = tilde_acc (stop_stage X sep).1.
  Proof.
    exact (tilde_acc_after _ N (fst (fst (stop_stage X sep).2)) (snd (fst (stop_stage X sep).2))).
  Qed.

End Tildes.

(** * 5. Examples *)

Section Examples.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X) (eta : R) (heta : 0 < eta).

  #[local] Existing Instance R_decpaths.

  Example supp_pts_at `{lem : ExcludedMiddle} `{ua : Univalence} (s : StageState X)
    : supp_pts X s = mask (stage_pts X (st_idx X s) (st_T X s)) (s_supp _ (st_wh X s) s.2.2.2.2)
    := idpath.

  Example w_tilde_at `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat)
    : w_tilde X sep eta heta m
      = tilde_step X eta heta (mm_stage X sep m) (tilde_acc X sep eta heta m)
    := idpath.

  Example w_tilde_total_at `{lem : ExcludedMiddle} `{ua : Univalence}
      : w_tilde_total X sep eta heta = tilde_acc X sep eta heta N := idpath.

  Example tilde_acc_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      : tilde_acc X sep eta heta 0 = 0 := idpath.

  Example tilde_acc_one `{lem : ExcludedMiddle} `{ua : Univalence}
      : tilde_acc X sep eta heta 1 = 0 + w_tilde X sep eta heta 0 := idpath.

  (** Stage [0]'s weights are [η exp(-⟨xₙ, 0⟩)]. *)
  Example stage_weights_zero `{lem : ExcludedMiddle} `{ua : Univalence} (k : Fin N)
    : stage_weights X eta (mm_stage X sep 0) 0 k = eta * exp (- dot (X k) 0)
    := idpath.

End Examples.
