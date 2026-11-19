(** One stage of eqs. 63-64: the vector [w̃_m]. Stage [m - 1] of the
    recursion keeps the points [x_{ι k}] of [S̄_{m-1}] with the set [T]
    of the indices already spanned (DeepLearning/MaxMarginStep), so
    [P̄_{m-1}] is [cproj X T] and [P̄_m] is [cproj X next_T]; its
    separator is [ŵ_m], and its support [S] is [S_m]. For any weights
    [βₖ > 0], Soudry et al. ask for [w̃] with

      [Σ_{k ∈ S} βₖ exp(-⟨x_{ι k}, w̃⟩) P̄_{m-1} x_{ι k} = ŵ_m]   (eq. 63)

    and [P_{m-1} w̃ = 0], [P̄_m w̃ = 0] (eq. 64). Eq. 63 takes [βₖ] to be
    [η exp(-Σ_{l<m} ⟨x_{ι k}, w̃_l⟩)]; any positive weights will do.

    There is exactly one ([stage_tilde], [stage_tilde_unique]). As
    Appendix C.4 does, apply Lemma 17 ([ExpSystemExists.lemma17]) to
    the projected points of [S], here [mask (stage_pts X idx T) S]
    over [Fin K], with [α] from [MaxMarginStage.dual_pos_all], which is
    positive on [S] and [0] off it; a point outside [S] is [0], so its
    weights may be anything positive. Eq. 64 says that [w̃] lies in the
    span of those points ([tilde_span_of], [tilde_cond_of_span]):
    [P̄_T w̃ = w̃] makes [w̃] orthogonal to the points of [T], and
    [P̄_{T ∪ S} w̃ = 0] puts it in the span of the points of [T ∪ S].
    On that span [⟨P̄_T x, w̃⟩ = ⟨x, w̃⟩] ([dot_stage_pts]), so the raw
    points of eq. 63 may replace the projected ones of Lemma 17.
    Existence ([stage_tilde]) assumes excluded middle, as Lemma 17's
    does.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.1, eqs. 63-64 (p. 27), and
    Appendix C.4 (p. 38).

    Contents:
    1. The support among the data
    2. The constraints of eq. 64
    3. Eq. 63
    4. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Algebra Require Import Subgroup Submodule FreeModule FreeModuleRec.
From Quince.Combinatorics Require Import ListSum FinSubsets FinSubsetEnum.
From Quince.LinearAlgebra Require Import DotProduct VectorSpace OrthogonalProjection.
From Quince.Analysis Require Import Exp.
From Quince.DeepLearning Require Import MaxMargin
  MaxMarginStage MaxMarginStep BlockProjection ExpSystem ExpSystemExists.

Local Open Scope hierarchy_scope.

Section Tilde.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) {K : nat} (idx : Fin K -> Fin N)
    (T : Fin N -> Bool) (wh : fvec (R := R) d).

  #[local] Existing Instance R_decpaths.

  Local Notation Y := (stage_pts X idx T).
  Local Notation S hwh := (s_supp Y wh hwh).
  Local Notation T' hwh := (next_T X idx T wh hwh).

  (** * 1. The support among the data *)

  Lemma lift_supp_of `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts X idx T) wh)
      (k : Fin K) (t : (S hwh) k = true) : lift_supp X idx T wh hwh (idx k) = true.
  Proof.
    apply (fin_any_intro K _ k). rewrite t. cbn.
    destruct (dec (idx k = idx k)) as [_ | c]; [reflexivity | destruct (c idpath)].
  Qed.

  Lemma lift_supp_witness `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts X idx T) wh) (i : Fin N) (t : lift_supp X idx T wh hwh i = true)
    : {k : Fin K & ((S hwh) k = true) * (idx k = i)}%type.
  Proof.
    destruct (fin_any_witness K _ t) as [k hk]. exists k.
    destruct (bool_cases ((S hwh) k)) as [s | s]; rewrite s in hk; cbn in hk;
      [| destruct (false_ne_true hk)].
    destruct (dec (idx k = i)) as [p | _]; [exact (s, p) | destruct (false_ne_true hk)].
  Qed.

  (** * 2. The constraints of eq. 64 *)

  (** [P_{m-1} w̃ = 0] and [P̄_m w̃ = 0]. *)
  Definition TildeCond `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts X idx T) wh) (w : fvec (R := R) d) : Type
    := (cproj X T w = w) * (cproj X (T' hwh) w = 0).

  Lemma tilde_cond_of_span `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts X idx T) wh)
      (w : fvec (R := R) d) (hw : span (mask Y (S hwh)) w) : TildeCond hwh w.
  Proof.
    assert (fT : cproj X T w = w).
    { apply cproj_fix. intro i. rewrite dot_comm. apply (perp_of_span (mask Y (S hwh)) w hw). intro k.
      destruct (bool_cases ((S hwh) k)) as [t | f].
      - rewrite (mask_true Y (S hwh) k t). change (dot (cproj X T (X (idx k))) (mask X T i) = 0).
        rewrite dot_comm. destruct (bool_cases (T i)) as [t' | f'].
        + rewrite (mask_true X T i t'). exact (cproj_orth X T _ i t').
        + rewrite (mask_false X T i f'). exact (dot_zero_l _).
      - rewrite (mask_false Y (S hwh) k f). exact (dot_zero_l _). }
    split; [exact fT |].
    (* [w] is orthogonal to whatever is orthogonal to the points of [T ∪ S] *)
    apply cproj_zero. apply span_of_perp. intros z hz. apply (perp_of_span (mask Y (S hwh)) w hw).
    intro k. destruct (bool_cases ((S hwh) k)) as [t | f].
    - rewrite (mask_true Y (S hwh) k t). change (dot (cproj X T (X (idx k))) z = 0).
      rewrite dot_cproj_l.
      assert (a : dot (X (idx k)) z = 0).
      { pose proof (hz (idx k)) as q. rewrite (mask_true X (T' hwh) (idx k)) in q; [exact q |].
        unfold next_T. rewrite (lift_supp_of hwh k t). destruct (T (idx k)); reflexivity. }
      assert (b : dot (orth_proj (mask X T) (X (idx k))) z = 0).
      { apply (perp_of_span (mask X T)); [apply orth_proj_span |]. intro i.
        destruct (bool_cases (T i)) as [t' | f'].
        - rewrite (mask_true X T i t'). pose proof (hz i) as q.
          rewrite (mask_true X (T' hwh) i) in q; [exact q |]. unfold next_T. rewrite t'. reflexivity.
        - rewrite (mask_false X T i f'). exact (dot_zero_l _). }
      rewrite a, b. cring_paths.
    - rewrite (mask_false Y (S hwh) k f). exact (dot_zero_l _).
  Qed.

  Lemma tilde_span_of `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts X idx T) wh)
      (w : fvec (R := R) d) (hw : TildeCond hwh w) : span (mask Y (S hwh)) w.
  Proof.
    destruct hw as [fT f0]. apply span_of_perp. intros z hz.
    rewrite <- fT, cproj_self_adj.
    (* [P̄_T z] is orthogonal to the points of [T ∪ S], and [w] lies in their span *)
    apply (perp_of_span (mask X (T' hwh)) w (in_span_of_cproj_zero X (T' hwh) w f0)). intro i.
    destruct (bool_cases ((T' hwh) i)) as [t | f].
    - rewrite (mask_true X (T' hwh) i t). unfold next_T in t. destruct (bool_cases (T i)) as [ti | fi].
      + exact (cproj_orth X T z i ti).
      + rewrite fi in t. cbn in t. destruct (lift_supp_witness hwh i t) as [k [sk p]]. destruct p.
        rewrite <- cproj_self_adj. pose proof (hz k) as q. rewrite (mask_true Y (S hwh) k sk) in q.
        exact q.
    - rewrite (mask_false X (T' hwh) i f). exact (dot_zero_l _).
  Qed.

  (** On [P̄_T w = w], [⟨P̄_T x, w⟩ = ⟨x, w⟩]. *)
  Lemma dot_stage_pts `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : fvec (R := R) d) (hw : cproj X T w = w) (k : Fin K)
    : dot (Y k) w = dot (X (idx k)) w.
  Proof.
    change (dot (cproj X T (X (idx k))) w = dot (X (idx k)) w).
    rewrite cproj_self_adj, hw. reflexivity.
  Qed.

  (** * 3. Eq. 63 *)

  (** The left side of eq. 63, [Σ_{k ∈ S} βₖ exp(-⟨x_{ι k}, w⟩) P̄_T x_{ι k}]. *)
  Definition tilde_comb `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts X idx T) wh)
      (beta : Fin K -> R) (w : fvec (R := R) d) : fvec (R := R) d
    := fvec_rec K (mask Y (S hwh)) (fun k => beta k * exp (- dot (X (idx k)) w)).

  Lemma tilde_comb_exp_comb `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts X idx T) wh)
      (beta : Fin K -> R) (w : fvec (R := R) d) (hw : cproj X T w = w)
    : tilde_comb hwh beta w = exp_comb (mask Y (S hwh)) beta w.
  Proof.
    apply sum_fin_ext. intro k. destruct (bool_cases ((S hwh) k)) as [t | f].
    - rewrite (mask_true Y (S hwh) k t), (dot_stage_pts w hw k). reflexivity.
    - rewrite (mask_false Y (S hwh) k f). apply path_forall; intro j.
      change (beta k * exp (- dot (X (idx k)) w) * 0 = beta k * exp (- dot 0 w) * 0).
      cring_paths.
  Qed.

  Theorem stage_tilde `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts X idx T) wh) (beta : Fin K -> R) (hb : forall k, 0 < beta k)
    : {w : fvec (R := R) d & (TildeCond hwh) w * (tilde_comb hwh beta w = wh)}%type.
  Proof.
    destruct (dual_pos_all Y wh hwh) as [alpha [[[a0 aoff] ha] apos]].
    (* [α] is [0] off [S]; there any positive weight will do *)
    set (a' := fun k => if (S hwh) k then alpha k else 1).
    assert (ha' : forall k, 0 < a' k).
    { intro k. unfold a'. destruct (bool_cases ((S hwh) k)) as [t | f]; rewrite ?t, ?f;
        [exact (apos k t) | exact Rlt_0_1]. }
    assert (hwa : wh = fvec_rec K (mask Y (S hwh)) a').
    { refine (ha @ _). apply sum_fin_ext. intro k. unfold a'.
      destruct (bool_cases ((S hwh) k)) as [t | f]; rewrite ?t, ?f.
      - rewrite (mask_true Y (S hwh) k t). reflexivity.
      - rewrite (mask_false Y (S hwh) k f).
        assert (z : alpha k = 0).
        { destruct (Rle_lt_dec (alpha k) 0) as [le | lt];
            [exact (Rle_antisym _ _ le (a0 k)) |].
          pose proof (s_supp_of_pos_dual Y wh hwh k (alpha; (((a0, aoff), ha), lt))) as s.
          destruct (false_ne_true (f^ @ s)). }
        apply path_forall; intro j. change (alpha k * Y k j = 1 * 0). rewrite z. cring_paths. }
    destruct (lemma17 (mask Y (S hwh)) a' beta ha' hb wh hwa) as [w [sw ew]].
    exists w. pose proof (tilde_cond_of_span hwh w sw) as c. refine (c, _).
    rewrite (tilde_comb_exp_comb hwh beta w (fst c)). exact ew.
  Qed.

  Theorem stage_tilde_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts X idx T) wh) (beta : Fin K -> R) (hb : forall k, 0 < beta k)
    (w1 w2 : fvec (R := R) d) (c1 : TildeCond hwh w1) (c2 : TildeCond hwh w2)
    (e : tilde_comb hwh beta w1 = (tilde_comb hwh) beta w2)
    : w1 = w2.
  Proof.
    apply (exp_comb_unique (mask Y (S hwh)) beta hb w1 w2 (tilde_span_of hwh w1 c1) (tilde_span_of hwh w2 c2)).
    rewrite <- (tilde_comb_exp_comb hwh beta w1 (fst c1)), <- (tilde_comb_exp_comb hwh beta w2 (fst c2)).
    exact e.
  Qed.

End Tilde.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) {K : nat} (idx : Fin K -> Fin N)
    (T : Fin N -> Bool) (wh : fvec (R := R) d).

  #[local] Existing Instance R_decpaths.

  Example tilde_comb_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts X idx T) wh) (beta : Fin K -> R) (w : fvec (R := R) d)
    : tilde_comb X idx T wh hwh beta w
      = fvec_rec K (mask (stage_pts X idx T) (s_supp _ wh hwh))
          (fun k => beta k * exp (- dot (X (idx k)) w))
    := idpath.

  (** [0] meets eq. 64. *)
  Example tilde_cond_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts X idx T) wh) : TildeCond X idx T wh hwh 0
    := tilde_cond_of_span X idx T wh hwh 0 (subgroup_unit (span _)).

End Examples.
