(** One stage of the recursive decomposition of eq. 60. For points
    [xₙ] (in the paper, the projected points [P̄_{m-1} xₙ] of
    [S̄_{m-1}]) and their maximum-margin separator [ŵ] ([MaxMargin]),
    the index sets of eq. 60 are [S⁺] ([s_plus], [⟨xₙ, ŵ⟩ > 1]), [S⁼]
    ([s_eq], [⟨xₙ, ŵ⟩ = 1]), [S] ([s_supp], the support points that
    some dual solution weights) and [S̄ = S⁼ \ S] ([s_bar]). [S] is
    decided without excluded middle, by the alternative of
    DeepLearning/MaxMarginDual ([s_supp_pos_dual],
    [s_supp_of_pos_dual], [s_bar_zero_dir]).

    Averaging one dual solution for each point gives one positive on
    all of [S] ([dual_pos_all]). A direction [u] with [⟨xᵢ, u⟩ ≥ 0] on
    the support set and [⟨ŵ, u⟩ = 0] is orthogonal to the points of [S]
    ([zero_dir_orth]), so the sum of one such direction for each point
    of [S̄], scaled, is fixed by the projection [P̄_S] off their span
    (DeepLearning/BlockProjection) and separates the projected points
    [P̄_S xₙ], [n ∈ S̄], with margin [1] ([s_bar_separable]): the
    points of the next stage are separable, so
    ([MaxMargin.max_margin_exists]) they have a maximum-margin
    separator.

    The paper prints [S_m⁼ = S̄_m \ S_m⁺]; its set-builder form, over
    [S̄_{m-1}], gives [S̄_{m-1} \ S_m⁺].

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.1, eqs. 59-61 (p. 26),
    which defines the sets and takes the separability of the next
    stage for granted.

    Contents:
    1. The index sets of eq. 60
    2. One dual solution positive on all of [S]
    3. The next stage is separable
    4. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule FreeModuleRec.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing FinSubsetEnum.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.DeepLearning Require Import MaxMargin MaxMarginDual ExpSystem BlockProjection.

Local Open Scope hierarchy_scope.

Section Stage.

  #[local] Existing Instance R_decpaths.

  (** * 1. The index sets of eq. 60 *)

  (** [S⁼]: [⟨xᵢ, ŵ⟩ = 1]. *)
  Definition s_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (i : Fin N) : Bool := if dec (dot (X i) wh = 1) then true else false.

  (** [S⁺]: [⟨xᵢ, ŵ⟩ > 1]. *)
  Definition s_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (i : Fin N) : Bool := negb (s_eq X wh i).

  (** [S]: the support points that some dual solution weights. *)
  Definition s_supp `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh) (i : Fin N) : Bool
    := match dec (dot (X i) wh = 1) with
       | inl e => if dual_pos_alternative X wh hwh i e then true else false
       | inr _ => false
       end.

  (** [S̄ = S⁼ \ S]. *)
  Definition s_bar `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh) (i : Fin N) : Bool := andb (s_eq X wh i) (negb (s_supp X wh hwh i)).

  Lemma s_eq_true `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (i : Fin N) (t : s_eq X wh i = true) : dot (X i) wh = 1.
  Proof.
    unfold s_eq in t. destruct (dec (dot (X i) wh = 1)) as [e | _]; [exact e |].
    destruct (false_ne_true t).
  Qed.

  Lemma s_eq_of `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (i : Fin N) (e : dot (X i) wh = 1) : s_eq X wh i = true.
  Proof.
    unfold s_eq. destruct (dec (dot (X i) wh = 1)) as [_ | c]; [reflexivity | destruct (c e)].
  Qed.

  Lemma s_plus_true `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh) (i : Fin N) (t : s_plus X wh i = true) : 1 < dot (X i) wh.
  Proof.
    unfold s_plus, s_eq in t. pose proof (fst hwh i : 1 ≤ dot (X i) wh) as h1.
    destruct (dec (dot (X i) wh = 1)) as [_ | c]; [destruct (false_ne_true t) |].
    destruct (Rle_lt_dec (dot (X i) wh) 1) as [k | k]; [| exact k].
    destruct (c (Rle_antisym _ _ k h1)).
  Qed.

  Lemma s_plus_of `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (i : Fin N) (h : 1 < dot (X i) wh) : s_plus X wh i = true.
  Proof.
    unfold s_plus, s_eq. destruct (dec (dot (X i) wh = 1)) as [e | _]; [| reflexivity].
    assert (z : Empty) by linarith. destruct z.
  Qed.

  Lemma s_supp_pos_dual `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh) (i : Fin N) (t : s_supp X wh hwh i = true) : PosDual X wh i.
  Proof.
    unfold s_supp in t.
    destruct (dec (dot (X i) wh = 1)) as [e | _]; [| destruct (false_ne_true t)].
    destruct (dual_pos_alternative X wh hwh i e) as [p | _]; [exact p | destruct (false_ne_true t)].
  Qed.

  Lemma s_supp_of_pos_dual `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh) (i : Fin N) (p : PosDual X wh i) : s_supp X wh hwh i = true.
  Proof.
    unfold s_supp. destruct (dec (dot (X i) wh = 1)) as [e | c].
    - destruct (dual_pos_alternative X wh hwh i e) as [_ | z]; [reflexivity |].
      destruct (pos_dual_not_zero_dir X wh i p z).
    - destruct p as [alpha [ha pn]]. rewrite (snd (fst ha) i c) in pn.
      destruct (Rlt_irrefl _ pn).
  Qed.

  Lemma s_supp_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh) (i : Fin N) (t : s_supp X wh hwh i = true) : dot (X i) wh = 1.
  Proof.
    unfold s_supp in t. destruct (dec (dot (X i) wh = 1)) as [e | _]; [exact e |].
    destruct (false_ne_true t).
  Qed.

  Lemma s_bar_zero_dir `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh)
      (i : Fin N) (t : s_bar X wh hwh i = true) : (dot (X i) wh = 1) * ZeroDir X wh i.
  Proof.
    unfold s_bar, s_eq, s_supp in t. destruct (dec (dot (X i) wh = 1)) as [e | _].
    - destruct (dual_pos_alternative X wh hwh i e) as [_ | z];
        [destruct (false_ne_true t) | exact (e, z)].
    - destruct (false_ne_true t).
  Qed.

  Lemma s_bar_of `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh)
      (i : Fin N) (e : dot (X i) wh = 1) (np : PosDual X wh i -> Empty) : s_bar X wh hwh i = true.
  Proof.
    unfold s_bar, s_eq, s_supp. destruct (dec (dot (X i) wh = 1)) as [e' | c]; [| destruct (c e)].
    destruct (dual_pos_alternative X wh hwh i e') as [p | _]; [destruct (np p) | reflexivity].
  Qed.

  (** * 2. One dual solution positive on all of [S] *)

  Theorem dual_pos_all `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh)
    : {alpha : Fin N -> R & IsDualSol X wh alpha * (forall i, (s_supp X wh hwh) i = true -> 0 < alpha i)}%type.
  Proof.
    destruct (dual_sol0 X wh hwh) as [a0 ha0].
    assert (pick : forall j,
               {alpha : Fin N -> R & IsDualSol X wh alpha * (s_supp X wh hwh j = true -> 0 < alpha j)}%type).
    { intro j. destruct (bool_cases (s_supp X wh hwh j)) as [t | f].
      - destruct (s_supp_pos_dual X wh hwh j t) as [alpha [ha p]]. exact (alpha; (ha, fun _ => p)).
      - exact (a0; (ha0, fun t => Empty_rec (false_ne_true (f^ @ t)))). }
    (* [α = (α⁰ + Σⱼ pⱼ) / (1 + N)] *)
    set (p := fun j => (pick j).1).
    set (M := sum_fin N (fun _ : Fin N => 1)).
    assert (hM : 0 ≤ M) by (apply sum_fin_nonneg; intro; linarith).
    assert (h1M : 0 < 1 + M) by linarith.
    pose proof (Rinv_pos _ h1M) as hi.
    assert (hp0 : forall j i, 0 ≤ p j i) by (intros j i; exact (fst (fst (fst (pick j).2)) i)).
    assert (hsum0 : forall i, 0 ≤ sum_fin N (fun j => p j i))
      by (intro i; exact (sum_fin_nonneg N _ (fun j => hp0 j i))).
    refine (fun i => / (1 + M) * (a0 i + sum_fin N (fun j => p j i));
            (((fun i => _, fun i c => _), _), fun i t => _)); cbn beta.
    - pose proof (fst (fst ha0) i). pose proof (hsum0 i). apply Rmult_le_pos; linarith.
    - rewrite (snd (fst ha0) i c).
      rewrite (sum_fin_ext N _ (fun _ => 0)); [rewrite sum_fin_zero; cring_paths |].
      intro j. exact (snd (fst (fst (pick j).2)) i c).
    - apply path_forall. intro k. rewrite fvec_rec_coord.
      rewrite (sum_fin_ext N _ (fun i => / (1 + M) * (a0 i * X i k
                                                      + sum_fin N (fun j => p j i * X i k)))).
      2: { intro i. rewrite <- sum_fin_mult_r. cring_paths. }
      rewrite <- sum_fin_mult_l, sum_fin_plus, (sum_fin_swap N N (fun i j => p j i * X i k)).
      rewrite <- (fvec_rec_coord X a0 k),
        <- (sum_fin_ext N (fun j => fvec_rec N X (p j) k) _ (fun j => fvec_rec_coord X (p j) k)).
      rewrite (sum_fin_ext N _ (fun _ => 1 * wh k)).
      2: { intro j. rewrite <- (snd (fst (pick j).2)). cring_paths. }
      rewrite <- sum_fin_mult_r, <- (snd ha0).
      change (sum_fin N (fun _ : Fin N => 1)) with M. cfield_paths. repeat split; positivity.
    - pose proof (snd (pick i).2 t) as q. pose proof (fst (fst ha0) i).
      pose proof (sum_fin_term_le N _ (fun j => hp0 j i) i) as r.
      change ((pick i).1 i ≤ sum_fin N (fun j : Fin N => p j i)) in r.
      apply Rmult_lt_0_compat; [exact hi | linarith].
  Qed.

  (** * 3. The next stage is separable *)

  (** A direction as [ZeroDir] gives is orthogonal to the points of [S]. *)
  Lemma zero_dir_orth `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh) (u : fvec (R := R) d) (hu : NonnegSupp X wh u) (e : dot wh u = 0)
    (k : Fin N) (t : s_supp X wh hwh k = true)
    : dot (X k) u = 0.
  Proof.
    destruct (s_supp_pos_dual X wh hwh k t) as [alpha [ha pk]].
    pose proof (dual_term_zero X wh alpha ha u hu ltac:(rewrite e; exact (Rle_refl 0)) k) as z.
    assert (q : dot (X k) u = / alpha k * (alpha k * dot (X k) u))
      by (cfield_paths; repeat split; positivity).
    rewrite q, z. cring_paths.
  Qed.

  Theorem s_bar_separable `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh)
    : {v : fvec (R := R) d & (cproj X (s_supp X wh hwh) v = v) * (dot wh v = 0)
        * (forall i, (s_bar X wh hwh) i = true -> 1 ≤ dot (cproj X (s_supp X wh hwh) (X i)) v)}%type.
  Proof.
    (* one direction for each point of [S̄], scaled to [⟨xᵢ, u⟩ = 1] *)
    assert (pick : forall i, {u : fvec (R := R) d & NonnegSupp X wh u * (dot wh u = 0)
                                                    * (s_bar X wh hwh i = true -> 1 ≤ dot (X i) u)}%type).
    { intro i. destruct (bool_cases (s_bar X wh hwh i)) as [t | f].
      - destruct (s_bar_zero_dir X wh hwh i t) as [_ [u [[hu pu] zu]]].
        pose proof (Rinv_pos _ pu) as ci.
        refine (scalar (/ dot (X i) u) u; ((fun k ek => _, _), fun _ => _)).
        + rewrite dot_scalar_r. exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ ci) (hu k ek)).
        + rewrite dot_scalar_r, zu. cring_paths.
        + rewrite dot_scalar_r. assert (q : / dot (X i) u * dot (X i) u = 1)
            by (cfield_paths; repeat split; positivity).
          rewrite q. exact (Rle_refl 1).
      - refine (0; ((fun k _ => _, _), fun t => Empty_rec (false_ne_true (f^ @ t)))).
        + rewrite dot_zero_r. exact (Rle_refl 0).
        + exact (dot_zero_r _). }
    (* their sum *)
    set (Y := fun i => (pick i).1).
    set (V := fvec_rec N Y (fun _ => 1)).
    assert (dV : forall z, dot z V = sum_fin N (fun i => 1 * dot z (Y i)))
      by (intro z; rewrite dot_comm, dot_fvec_rec_l; apply sum_fin_ext; intro i;
          rewrite dot_comm; reflexivity).
    assert (hV : NonnegSupp X wh V).
    { intros k ek. rewrite dV. apply sum_fin_nonneg. intro i.
      pose proof (fst (fst (pick i).2) k ek). change (0 ≤ 1 * dot (X k) (pick i).1). linarith. }
    assert (zV : dot wh V = 0).
    { rewrite dV, (sum_fin_ext N _ (fun _ => 0)); [exact (sum_fin_zero N) |].
      intro i. change (1 * dot wh (pick i).1 = 0). rewrite (snd (fst (pick i).2)). cring_paths. }
    assert (fV : cproj X (s_supp X wh hwh) V = V).
    { apply cproj_fix. intro i. destruct (bool_cases (s_supp X wh hwh i)) as [t | f].
      - rewrite (mask_true X (s_supp X wh hwh) i t). exact (zero_dir_orth X wh hwh V hV zV i t).
      - rewrite (mask_false X (s_supp X wh hwh) i f). exact (dot_zero_l _). }
    refine (V; ((fV, zV), fun i t => _)).
    rewrite cproj_self_adj, fV, dV.
    pose proof (snd (pick i).2 t) as q.
    assert (h0 : forall k, 0 ≤ 1 * dot (X i) (Y k)).
    { intro k. pose proof (fst (fst (pick k).2) i (fst (s_bar_zero_dir X wh hwh i t))) as r.
      change (0 ≤ dot (X i) (pick k).1) in r. change (0 ≤ 1 * dot (X i) (pick k).1). linarith. }
    pose proof (sum_fin_term_le N _ h0 i) as r.
    change (1 * dot (X i) (pick i).1 ≤ sum_fin N (fun k => 1 * dot (X i) (Y k))) in r. linarith.
  Qed.

End Stage.

(** * 4. Examples *)

Section Examples.

  #[local] Existing Instance R_decpaths.

  Example pos_dual_of_supp `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh) (i : Fin N) (t : s_supp X wh hwh i = true) : PosDual X wh i
    := s_supp_pos_dual X wh hwh i t.

  Example zero_dir_of_bar `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh) (i : Fin N) (t : s_bar X wh hwh i = true) : ZeroDir X wh i
    := snd (s_bar_zero_dir X wh hwh i t).

  Example s_plus_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (i : Fin N) : s_plus X wh i = negb (s_eq X wh i) := idpath.

  (** [S] and [S̄] are disjoint. *)
  Example s_bar_of_supp `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh)
      (i : Fin N) (t : s_supp X wh hwh i = true) : s_bar X wh hwh i = false.
  Proof. unfold s_bar. rewrite t. destruct (s_eq X wh i); reflexivity. Qed.

End Examples.
