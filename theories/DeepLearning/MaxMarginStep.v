(** One step of the recursion of eqs. 59-61. A stage keeps its points
    as indices [ι : Fin K -> Fin N] into the data, with the set [T] of
    the indices already spanned, and its points are the projections
    [P̄_T x_{ι k}] ([stage_pts]). For their maximum-margin separator
    [ŵ], DeepLearning/MaxMarginStage gives [S] and [S̄] over [Fin K].
    The next stage keeps the members of [S̄], listed by
    Combinatorics/FinSubsetEnum ([next_K], [next_idx]), and adds the
    indices of [S] to [T] ([lift_supp], [next_T]).

    Its points are the projections of the current ones off the span of
    the points of [S] ([next_pts]): by the corrected eq. 61
    ([BlockProjection.cproj_step]) both are [P̄_T x] less a projection
    onto the span of [{P̄_T x_{ι k} : k ∈ S}], listed once over [Fin K]
    and once over [Fin N]; two families with the same orthogonal
    complement project alike ([orth_proj_same_perp]). So they are
    separable ([next_separable], from
    [MaxMarginStage.s_bar_separable]). A stage with a point has a
    point in [S] ([supp_exists]), since [ŵ ≠ 0] is a combination of
    the points weighted by a dual solution; so the next stage has fewer
    points ([next_K_lt]).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.1, eqs. 59-61 (p. 26).

    Contents:
    1. Projections onto equal spans
    2. The next stage
    3. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Subgroup Submodule FreeModule.
From Quince.Combinatorics Require Import ListSum FiniteSum FinSubsets FinSubsetEnum.
From Quince.LinearAlgebra Require Import DotProduct VectorSpace OrthogonalProjection.
From Quince.DeepLearning Require Import LogisticSeparable MaxMargin MaxMarginDual
  MaxMarginStage BlockProjection.

Local Open Scope hierarchy_scope.

Section Step.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d).

  #[local] Existing Instance R_decpaths.

  (** * 1. Projections onto equal spans *)

  Lemma orth_proj_same_perp `{lem : ExcludedMiddle} `{ua : Univalence}
      {k l : nat} (F : Fin k -> fvec (R := R) d)
    (G : Fin l -> fvec (R := R) d)
    (hFG : forall z, (forall i, dot (F i) z = 0) -> forall j, dot (G j) z = 0)
    (hGF : forall z, (forall j, dot (G j) z = 0) -> forall i, dot (F i) z = 0)
    (x : fvec (R := R) d)
    : orth_proj F x = orth_proj G x.
  Proof.
    set (v := orth_proj F x - orth_proj G x).
    assert (sF : span G (orth_proj F x)).
    { apply span_of_perp. intros z hz.
      exact (perp_of_span F _ (orth_proj_span F x) z (hGF z hz)). }
    assert (sv : span G v)
      by exact (subgroup_op_inv (op := plus) (span G) _ _ sF (orth_proj_span G x)).
    assert (rF : forall j, dot (G j) (x - orth_proj F x) = 0).
    { apply hFG. intro i. rewrite dot_comm. exact (orth_proj_residual F x i). }
    assert (ov : forall j, dot (G j) v = 0).
    { intro j. pose proof (rF j) as a. pose proof (orth_proj_residual G x j) as b.
      rewrite dot_comm in b. unfold v. rewrite dot_plus_r, dot_neg_r.
      rewrite dot_plus_r, dot_neg_r in a, b. linarith. }
    pose proof (span_orth_zero G v sv ov) as v0.
    apply path_forall; intro j. pose proof (ap10 v0 j) as vj.
    change (orth_proj F x j + - orth_proj G x j = 0) in vj. linarith.
  Qed.

  (** * 2. The next stage *)

  (** The points [P̄_T x_{ι k}] of a stage. *)
  Definition stage_pts `{lem : ExcludedMiddle} `{ua : Univalence}
      {K : nat} (idx : Fin K -> Fin N) (T : Fin N -> Bool) (k : Fin K)
    : fvec (R := R) d
    := cproj X T (X (idx k)).

  Context {K : nat} (idx : Fin K -> Fin N) (T : Fin N -> Bool) (wh : fvec (R := R) d).

  Local Notation Y := (stage_pts idx T).

  (** The indices of [S] among the data. *)
  Definition lift_supp `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts idx T) wh) (i : Fin N) : Bool
    := fin_any K (fun k => andb (s_supp Y wh hwh k) (if dec (idx k = i) then true else false)).

  Definition next_T `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts idx T) wh) (i : Fin N) : Bool := orb (T i) (lift_supp hwh i).

  Definition next_K `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts idx T) wh) : nat := sub_count K (s_bar Y wh hwh).

  Definition next_idx `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts idx T) wh)
      (j : Fin (next_K hwh)) : Fin N := idx (sub_enum K (s_bar Y wh hwh) j).

  Theorem next_pts `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts idx T) wh) (j : Fin (next_K hwh))
    : cproj Y (s_supp Y wh hwh) (Y (sub_enum K (s_bar Y wh hwh) j)) = stage_pts (next_idx hwh) (next_T hwh) j.
  Proof.
    set (u := X (idx (sub_enum K (s_bar Y wh hwh) j))).
    change (cproj Y (s_supp Y wh hwh) (cproj X T u) = cproj X (fun i => orb (T i) (lift_supp hwh i)) u).
    rewrite (cproj_step X T (lift_supp hwh) u).
    change (cproj X T u - orth_proj (mask Y (s_supp Y wh hwh)) (cproj X T u)
            = cproj X T u - orth_proj (fun i => cproj X T (mask X (lift_supp hwh) i)) (cproj X T u)).
    apply (ap (fun p => cproj X T u - p)).
    (* both families are [{P̄_T x_{ι k} : k ∈ S}] and some [0]s *)
    apply orth_proj_same_perp.
    - intros z hz i. destruct (bool_cases (lift_supp hwh i)) as [t | f].
      + rewrite (mask_true X (lift_supp hwh) i t).
        destruct (fin_any_witness K _ t) as [k hk].
        destruct (bool_cases (s_supp Y wh hwh k)) as [s | s]; rewrite s in hk; cbn in hk;
          [| destruct (false_ne_true hk)].
        destruct (dec (idx k = i)) as [p | _]; [| destruct (false_ne_true hk)].
        pose proof (hz k) as q. rewrite (mask_true Y _ k s) in q. destruct p. exact q.
      + rewrite (mask_false X (lift_supp hwh) i f), (cproj_zero X T 0 (subgroup_unit (span _))).
        exact (dot_zero_l _).
    - intros z hz k. destruct (bool_cases (s_supp Y wh hwh k)) as [t | f].
      + rewrite (mask_true Y _ k t).
        assert (l : lift_supp hwh (idx k) = true).
        { apply (fin_any_intro K _ k). rewrite t. cbn.
          destruct (dec (idx k = idx k)) as [_ | c]; [reflexivity | destruct (c idpath)]. }
        pose proof (hz (idx k)) as q. rewrite (mask_true X (lift_supp hwh) _ l) in q. exact q.
      + rewrite (mask_false Y _ k f). exact (dot_zero_l _).
  Qed.

  Theorem next_separable `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts idx T) wh)
      : IsSeparable (stage_pts (next_idx hwh) (next_T hwh)).
  Proof.
    destruct (s_bar_separable Y wh hwh) as [V [_ hV]].
    refine (V; fun j => _). rewrite <- (next_pts hwh).
    pose proof (hV _ (sub_enum_mem K _ j)). linarith.
  Qed.

  Lemma supp_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts idx T) wh)
      (k0 : Fin K) : {k : Fin K & s_supp Y wh hwh k = true}.
  Proof.
    destruct (bool_cases (fin_any K (s_supp Y wh hwh))) as [t | f];
      [exact (fin_any_witness K _ t) |].
    (* else every dual weight is [0], so [ŵ = 0] *)
    destruct (dual_sol0 Y wh hwh) as [a ha].
    assert (az : forall k, a k = 0).
    { intro k. destruct (Rle_lt_dec (a k) 0) as [c | c].
      - exact (Rle_antisym _ _ c (fst (fst ha) k)).
      - pose proof (fin_any_intro K _ k (s_supp_of_pos_dual Y wh hwh k (a; (ha, c)))) as t.
        destruct (false_ne_true (f^ @ t)). }
    pose proof (dot_wh_dual Y wh a ha (Y k0)) as e.
    rewrite (sum_fin_ext K _ (fun _ => 0)) in e; [rewrite sum_fin_zero in e |].
    2: { intro k. rewrite (az k). cring_paths. }
    pose proof (fst hwh k0 : 1 ≤ dot (Y k0) wh) as h1. rewrite dot_comm in h1.
    assert (z : Empty) by linarith. destruct z.
  Qed.

  Theorem next_K_lt `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts idx T) wh) (k0 : Fin K) : (next_K hwh < K)%nat.
  Proof.
    destruct (supp_exists hwh k0) as [k t]. apply (sub_count_lt K _ k).
    unfold s_bar. rewrite t. destruct (s_eq Y wh k); reflexivity.
  Qed.

End Step.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d).

  #[local] Existing Instance R_decpaths.

  Example stage_pts_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {K : nat} (idx : Fin K -> Fin N) (T : Fin N -> Bool) (k : Fin K)
    : stage_pts X idx T k = cproj X T (X (idx k))
    := idpath.

  Example orth_proj_same_perp_self `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (F : Fin k -> fvec (R := R) d) (x : fvec (R := R) d)
    : orth_proj F x = orth_proj F x
    := orth_proj_same_perp F F (fun _ h => h) (fun _ h => h) x.

  Context {K : nat} (idx : Fin K -> Fin N) (T : Fin N -> Bool) (wh : fvec (R := R) d).

  (** The spanned indices only grow. *)
  Example next_T_old `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts X idx T) wh)
      (i : Fin N) (t : T i = true) : next_T X idx T wh hwh i = true.
  Proof. unfold next_T. rewrite t. reflexivity. Qed.

  Example next_idx_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts X idx T) wh) (j : Fin (next_K X idx T wh hwh))
    : next_idx X idx T wh hwh j = idx (sub_enum K (s_bar (stage_pts X idx T) wh hwh) j)
    := idpath.

  Example next_K_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts X idx T) wh)
      : (next_K X idx T wh hwh <= K)%nat := sub_count_le K _.

  Example lift_supp_none `{lem : ExcludedMiddle} `{ua : Univalence}
      (hwh : IsMaxMargin (stage_pts X idx T) wh) (i : Fin N) (h : forall k, idx k <> i)
    : lift_supp X idx T wh hwh i = false.
  Proof.
    unfold lift_supp.
    set (p := fun k => andb (s_supp (stage_pts X idx T) wh hwh k)
                            (if dec (idx k = i) then true else false)).
    destruct (bool_cases (fin_any K p)) as [t | f]; [| exact f].
    destruct (fin_any_witness K p t) as [k hk]. unfold p in hk.
    destruct (dec (idx k = i)) as [q | _]; [destruct (h k q) |].
    destruct (s_supp _ wh hwh k); destruct (false_ne_true hk).
  Qed.

End Examples.
