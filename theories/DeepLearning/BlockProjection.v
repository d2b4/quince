(** The projections of the recursive decomposition. For points [xₙ]
    and a set [T] of indices, given as [T : Fin N -> Bool],
    [P̄_T x = x - Π_T x] ([cproj]) is the orthogonal projection onto
    the complement of the span of [{xₙ : n ∈ T}], with [Π_T] the
    orthogonal projection onto that span ([orth_proj] of the points
    with those outside [T] replaced by [0], [mask]). It is self-adjoint
    ([cproj_self_adj]), idempotent ([cproj_idem]) and linear
    ([cproj_minus]), it kills the span ([cproj_zero]) and fixes its
    complement ([cproj_fix]); [cproj_unique] characterises it. For
    [T ⊆ T'], [P̄_T P̄_{T'} = P̄_{T'} P̄_T = P̄_{T'}] ([cproj_nest_l],
    [cproj_nest_r]).

    The paper's [P̄_m] (eq. 61) is
    [P̄_{m-1} (I - X_{S_m} X_{S_m}^†)], meant as the projection onto the
    complement of the span of [S₁ ∪ ⋯ ∪ S_m]; as written the product of
    [P̄_{m-1}] with the projection onto the complement of the span of
    [X_{S_m}] need not be a projection, since the two need not commute,
    while its proof of
    Lemma 18 uses that [P̄_m] and [Q_k = P_k P̄_{k-1}] are orthogonal
    projections (eq. 114). [cproj_step] proves the form that is one:
    [P̄_{T ∪ S} = P̄_T (I - Π)], with [Π] the projection onto the span
    of the projected points [P̄_T xₙ], [n ∈ S].

    The block [Q = P̄_T - P̄_{T'}] for [T ⊆ T'] ([bproj]) is the
    paper's [Q_k = P_k P̄_{k-1}] with [T = S₁ ∪ ⋯ ∪ S_{k-1}] and
    [T' = T ∪ S_k]. It is self-adjoint and idempotent, [P̄_{T'} Q = 0]
    and [P̄_T Q = Q], and the projected points [Q xₙ] of any [D] with
    [T' ⊆ T ∪ D] span its range ([bproj_rank], eq. 116). So Lemma 18
    holds for each block ([block_lemma18]), and its solution meets the
    constraints of eq. 113, [P_{k-1} w = 0] and [P̄_k w = 0]
    ([block_constraints]).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.1, eq. 61 (p. 26), and
    Appendix C.5, eqs. 113-116 (p. 41).

    Contents:
    1. The projection onto the complement of a span
    2. Nested sets and eq. 61
    3. The blocks of eq. 114 and Lemma 18
    4. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.Combinatorics Require Import FinSubsetEnum.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm VectorSpace
  OrthogonalProjection.
From Quince.DeepLearning Require Import QuadSystem.

Local Open Scope hierarchy_scope.

(** * 1. The projection onto the complement of a span *)

Section Complement.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d).

  #[local] Existing Instance R_decpaths.

  (** The points indexed by [T], the others replaced by [0]. *)
  Definition mask (T : Fin N -> Bool) : Fin N -> fvec (R := R) d
    := fun i => if T i then X i else 0.

  (** [P̄_T x = x - Π_T x]. *)
  Definition cproj `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) (x : fvec (R := R) d) : fvec (R := R) d
    := x - orth_proj (mask T) x.

  Lemma mask_true (T : Fin N -> Bool) (i : Fin N) (e : T i = true) : mask T i = X i.
  Proof. unfold mask. rewrite e. reflexivity. Qed.

  Lemma mask_false (T : Fin N -> Bool) (i : Fin N) (e : T i = false) : mask T i = 0.
  Proof. unfold mask. rewrite e. reflexivity. Qed.

  (** A vector orthogonal to the points of [T] is orthogonal to the
      masked points. *)
  Lemma mask_orth `{ua : Univalence} (T : Fin N -> Bool) (z : fvec (R := R) d)
    (h : forall i, T i = true -> dot (X i) z = 0) (i : Fin N)
    : dot (mask T i) z = 0.
  Proof.
    destruct (bool_cases (T i)) as [e | e].
    - rewrite (mask_true T i e). exact (h i e).
    - rewrite (mask_false T i e). exact (dot_zero_l z).
  Qed.

  Lemma dot_cproj_l `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) (x z : fvec (R := R) d)
    : dot (cproj T x) z = dot x z - dot (orth_proj (mask T) x) z.
  Proof. unfold cproj. rewrite dot_plus_l, dot_neg_l. reflexivity. Qed.

  Lemma mask_cproj `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) (x : fvec (R := R) d) (i : Fin N)
    : dot (mask T i) (cproj T x) = 0.
  Proof. rewrite dot_comm. exact (orth_proj_residual (mask T) x i). Qed.

  Lemma cproj_orth `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) (x : fvec (R := R) d) (i : Fin N)
    (e : T i = true)
    : dot (X i) (cproj T x) = 0.
  Proof. rewrite <- (mask_true T i e). exact (mask_cproj T x i). Qed.

  (** [P̄_T x] is the only [p] with [x - p] in the span and [p]
      orthogonal to it. *)
  Lemma cproj_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) (x p : fvec (R := R) d)
    (hs : span (mask T) (x - p)) (ho : forall i, dot (mask T i) p = 0)
    : cproj T x = p.
  Proof.
    set (v := cproj T x - p).
    assert (sv : span (mask T) v).
    { apply span_of_perp. intros z hz. unfold v. rewrite dot_plus_l, dot_neg_l, dot_cproj_l.
      pose proof (perp_of_span _ _ hs z hz) as h1. rewrite dot_plus_l, dot_neg_l in h1.
      pose proof (perp_of_span (mask T) _ (orth_proj_span (mask T) x) z hz) as h2. linarith. }
    assert (ov : forall i, dot (mask T i) v = 0).
    { intro i. unfold v. rewrite dot_plus_r, dot_neg_r, mask_cproj, ho. cring_paths. }
    pose proof (span_orth_zero (mask T) v sv ov) as v0.
    apply path_forall; intro j. pose proof (ap10 v0 j) as vj.
    change (cproj T x j + - p j = 0) in vj. linarith.
  Qed.

  Lemma in_span_sub_self `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) (z : fvec (R := R) d)
    : span (mask T) (z - z).
  Proof. apply span_of_perp. intros w hw. rewrite dot_plus_l, dot_neg_l. cring_paths. Qed.

  (** [P̄_T] fixes the vectors orthogonal to the points of [T]. *)
  Lemma cproj_fix `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) (z : fvec (R := R) d)
    (ho : forall i, dot (mask T i) z = 0)
    : cproj T z = z.
  Proof. exact (cproj_unique T z z (in_span_sub_self T z) ho). Qed.

  (** [P̄_T] kills their span. *)
  Lemma cproj_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) (z : fvec (R := R) d)
    (hs : span (mask T) z)
    : cproj T z = 0.
  Proof.
    apply cproj_unique.
    - apply span_of_perp. intros w hw.
      rewrite dot_plus_l, dot_neg_l, dot_zero_l, (perp_of_span _ _ hs w hw). cring_paths.
    - intro i. exact (dot_zero_r _).
  Qed.

  Lemma in_span_of_cproj_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) (z : fvec (R := R) d)
    (h0 : cproj T z = 0)
    : span (mask T) z.
  Proof.
    apply span_of_perp. intros w hw. pose proof (ap (fun v => dot v w) h0) as e. cbn beta in e.
    rewrite dot_cproj_l, dot_zero_l in e.
    pose proof (perp_of_span (mask T) _ (orth_proj_span (mask T) z) w hw). linarith.
  Qed.

  Lemma cproj_idem `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) (u : fvec (R := R) d)
    : cproj T (cproj T u) = cproj T u.
  Proof. exact (cproj_fix T _ (mask_cproj T u)). Qed.

  Theorem cproj_self_adj `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) (u v : fvec (R := R) d)
    : dot (cproj T u) v = dot u (cproj T v).
  Proof.
    assert (h1 : dot (orth_proj (mask T) u) (cproj T v) = 0).
    { exact (perp_of_span (mask T) _ (orth_proj_span (mask T) u) _ (mask_cproj T v)). }
    assert (h2 : dot (orth_proj (mask T) v) (cproj T u) = 0).
    { exact (perp_of_span (mask T) _ (orth_proj_span (mask T) v) _ (mask_cproj T u)). }
    unfold cproj in h1, h2 |- *.
    rewrite dot_plus_r, dot_neg_r in h1, h2. rewrite dot_plus_l, dot_neg_l, dot_plus_r, dot_neg_r.
    rewrite (dot_comm (orth_proj (mask T) v) (orth_proj (mask T) u)),
      (dot_comm (orth_proj (mask T) v) u) in h2.
    linarith.
  Qed.

  Lemma cproj_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) (u v : fvec (R := R) d)
    : cproj T (u - v) = cproj T u - cproj T v.
  Proof.
    apply eq_of_dot_all. intro z.
    rewrite (cproj_self_adj T (u - v) z), (dot_plus_l u (- v)), (dot_neg_l v),
      (dot_plus_l (cproj T u) (- cproj T v)), (dot_neg_l (cproj T v)),
      (cproj_self_adj T u z), (cproj_self_adj T v z).
    reflexivity.
  Qed.

  (** * 2. Nested sets and eq. 61 *)

  Definition SubIdx (T T' : Fin N -> Bool) : Type := forall i, T i = true -> T' i = true.

  Lemma in_span_mask_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      (T T' : Fin N -> Bool) (h : SubIdx T T') (w : fvec (R := R) d)
    (hw : span (mask T) w)
    : span (mask T') w.
  Proof.
    apply span_of_perp. intros z hz. apply (perp_of_span _ _ hw). apply mask_orth. intros i e.
    rewrite <- (mask_true T' i (h i e)). exact (hz i).
  Qed.

  Lemma cproj_nest_l `{lem : ExcludedMiddle} `{ua : Univalence}
      (T T' : Fin N -> Bool) (h : SubIdx T T') (u : fvec (R := R) d)
    : cproj T (cproj T' u) = cproj T' u.
  Proof.
    apply cproj_fix. apply mask_orth. intros i e. exact (cproj_orth T' u i (h i e)).
  Qed.

  Lemma cproj_nest_r `{lem : ExcludedMiddle} `{ua : Univalence}
      (T T' : Fin N -> Bool) (h : SubIdx T T') (u : fvec (R := R) d)
    : cproj T' (cproj T u) = cproj T' u.
  Proof.
    apply eq_of_dot_all. intro z.
    rewrite (cproj_self_adj T' (cproj T u) z), (cproj_self_adj T u),
      (cproj_nest_l T T' h z).
    exact (cproj_self_adj T' u z)^.
  Qed.

  (** The corrected eq. 61: [P̄_{T ∪ S} = P̄_T (I - Π)], with [Π] the
      projection onto the span of the projected points of [S]. *)
  Theorem cproj_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (T S : Fin N -> Bool) (u : fvec (R := R) d)
    : cproj (fun i => orb (T i) (S i)) u
      = cproj T u - orth_proj (fun i => cproj T (mask S i)) (cproj T u).
  Proof.
    set (TS := fun i => orb (T i) (S i)).
    set (Y := fun i => cproj T (mask S i)).
    set (v := cproj T u). set (q := v - orth_proj Y v).
    assert (hT : SubIdx T TS).
    { intros i e. unfold TS. rewrite e. reflexivity. }
    (* the projection onto the projected points is orthogonal to [T] *)
    assert (pT : forall i, dot (mask T i) (orth_proj Y v) = 0).
    { intro i. rewrite dot_comm. apply (perp_of_span Y _ (orth_proj_span Y v)). intro j.
      unfold Y. rewrite cproj_self_adj, (cproj_zero T (mask T i)).
      - exact (dot_zero_r _).
      - exact (span_in (mask T) i). }
    assert (qT : forall i, dot (mask T i) q = 0).
    { intro i. unfold q. rewrite dot_plus_r, dot_neg_r, (pT i). unfold v. rewrite mask_cproj.
      cring_paths. }
    apply cproj_unique.
    - apply span_of_perp. intros z hz.
      assert (zT : forall i, dot (mask T i) z = 0).
      { apply mask_orth. intros i e. rewrite <- (mask_true TS i (hT i e)). exact (hz i). }
      assert (zS : forall j, dot (Y j) z = 0).
      { intro j. unfold Y. rewrite cproj_self_adj, (cproj_fix T z zT).
        apply mask_orth. intros i e. rewrite <- (mask_true TS i).
        - exact (hz i).
        - unfold TS. rewrite e. destruct (T i); reflexivity. }
      pose proof (perp_of_span Y _ (orth_proj_span Y v) z zS) as h1.
      pose proof (perp_of_span (mask T) _ (orth_proj_span (mask T) u) z zT) as h2.
      unfold q, v. rewrite !dot_plus_l, !dot_neg_l, dot_plus_l, dot_neg_l, dot_cproj_l.
      rewrite h1, h2. cring_paths.
    - intro i. destruct (bool_cases (T i)) as [e | e].
      + rewrite (mask_true TS i (hT i e)), <- (mask_true T i e). exact (qT i).
      + destruct (bool_cases (S i)) as [f | f].
        * rewrite (mask_true TS i), <- (mask_true S i f).
          2: { unfold TS. rewrite e, f. reflexivity. }
          rewrite <- (cproj_fix T q qT), <- cproj_self_adj. fold (Y i).
          rewrite dot_comm. exact (orth_proj_residual Y v i).
        * rewrite (mask_false TS i). 1: exact (dot_zero_l _).
          unfold TS. rewrite e, f. reflexivity.
  Qed.

  (** * 3. The blocks of eq. 114 and Lemma 18 *)

  (** [Q = P̄_T - P̄_{T'}], the paper's [Q_k = P_k P̄_{k-1}]. *)
  Definition bproj `{lem : ExcludedMiddle} `{ua : Univalence}
      (T T' : Fin N -> Bool) (u : fvec (R := R) d) : fvec (R := R) d
    := cproj T u - cproj T' u.

  Section Block.

    Context (T T' : Fin N -> Bool) (hT : SubIdx T T').

    Lemma bproj_self_adj `{lem : ExcludedMiddle} `{ua : Univalence} (u v : fvec (R := R) d)
      : dot (bproj T T' u) v = dot u (bproj T T' v).
    Proof.
      unfold bproj. rewrite dot_plus_l, dot_neg_l, dot_plus_r, dot_neg_r, !cproj_self_adj.
      reflexivity.
    Qed.

    Lemma cproj_bproj `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : fvec (R := R) d) : cproj T (bproj T T' u) = bproj T T' u.
    Proof. unfold bproj. rewrite cproj_minus, cproj_idem, (cproj_nest_l T T' hT). reflexivity. Qed.

    Lemma cproj'_bproj `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : fvec (R := R) d) : cproj T' (bproj T T' u) = 0.
    Proof.
      unfold bproj. rewrite cproj_minus, cproj_idem, (cproj_nest_r T T' hT).
      apply path_forall; intro j. change (cproj T' u j + - cproj T' u j = 0). cring_paths.
    Qed.

    Lemma bproj_idem `{lem : ExcludedMiddle} `{ua : Univalence}
        (u : fvec (R := R) d) : bproj T T' (bproj T T' u) = bproj T T' u.
    Proof.
      unfold bproj at 1. rewrite cproj_bproj, cproj'_bproj.
      apply path_forall; intro j. change (bproj T T' u j + - 0 = bproj T T' u j). cring_paths.
    Qed.

    (** Eq. 116: the projected points of [D] span the range of [Q]. *)
    Theorem bproj_rank `{lem : ExcludedMiddle} `{ua : Univalence} (D : Fin N -> Bool)
      (hD : forall i, T' i = true -> ((T i = true) + (D i = true))%type)
      (z : fvec (R := R) d) (hz : bproj T T' z = z)
      (ho : forall i, dot (bproj T T' (mask D i)) z = 0)
      : z = 0.
    Proof.
      assert (s : span (mask T') z).
      { apply in_span_of_cproj_zero. rewrite <- hz. exact (cproj'_bproj z). }
      assert (f : cproj T z = z) by (rewrite <- hz; exact (cproj_bproj z)).
      apply (span_orth_zero (mask T') z s). apply mask_orth. intros i e.
      destruct (hD i e) as [a | a].
      - rewrite <- f. exact (cproj_orth T z i a).
      - rewrite <- (mask_true D i a), <- hz, <- bproj_self_adj. exact (ho i).
    Qed.

    (** Lemma 18 for the block, with eq. 112's sum over the points of [D]. *)
    Theorem block_lemma18 `{lem : ExcludedMiddle} `{ua : Univalence} (D : Fin N -> Bool)
      (hD : forall i, T' i = true -> ((T i = true) + (D i = true))%type)
      (beta : Fin N -> R) (hb : forall i, 0 < beta i) (r : fvec (R := R) d)
      : {w : fvec (R := R) d
         & (bproj T T' w = w) * (bproj T T' (quad_comb (mask D) beta w) = bproj T T' r)}%type.
    Proof.
      exact (lemma18 (mask D) (bproj T T') bproj_self_adj bproj_idem (bproj_rank D hD)
               beta hb r).
    Qed.

    (** Eq. 113: a vector of the block's range has [P_{k-1} w = 0], that
        is [P̄_{k-1} w = w], and [P̄_k w = 0]. *)
    Corollary block_constraints `{lem : ExcludedMiddle} `{ua : Univalence}
        (w : fvec (R := R) d) (hw : bproj T T' w = w)
      : (cproj T w = w) * (cproj T' w = 0).
    Proof.
      split.
      - rewrite <- hw. exact (cproj_bproj w).
      - rewrite <- hw. exact (cproj'_bproj w).
    Qed.

  End Block.

End Complement.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d).

  #[local] Existing Instance R_decpaths.

  Example mask_at (T : Fin N -> Bool) (i : Fin N)
    : mask X T i = if T i then X i else 0
    := idpath.

  (** With no index in [T], the mask is [0]. *)
  Example mask_empty (i : Fin N) : mask X (fun _ => false) i = 0 := idpath.

  Example cproj_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : Fin N -> Bool) (x : fvec (R := R) d)
    : cproj X T x = x - orth_proj (mask X T) x
    := idpath.

  Example bproj_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (T T' : Fin N -> Bool) (u : fvec (R := R) d)
    : bproj X T T' u = cproj X T u - cproj X T' u
    := idpath.

  (** With no index in [T], [P̄_T] is the identity. *)
  Example cproj_empty `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : fvec (R := R) d) : cproj X (fun _ => false) x = x.
  Proof. apply cproj_fix. intro i. exact (dot_zero_l x). Qed.

End Examples.
