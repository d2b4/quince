(** The margins of the stages at the data, for Lemma 14 of Soudry et al.
    At stage [m] (DeepLearning/MaxMarginStages; the paper's stage
    [m + 1]) the points are [P̄_{T_m} x_{ι k}], [k : Fin K_m], and
    [ŵ_m] is their max-margin separator. Eq. 63 writes [ŵ_m] as a
    combination of these points, so [ŵ_m] is orthogonal to every [xᵢ],
    [i ∈ T_m] ([wh_orth]), fixed by [P̄_{T_m}] ([wh_cproj]), and
    [⟨x_{ι k}, ŵ_m⟩ = ⟨P̄_{T_m} x_{ι k}, ŵ_m⟩] ([dot_point_wh]): the
    margins of the data are those of the stage's points.

    A point listed at stage [m] ([Alive]) was in [S̄_l] at every [l < m],
    so [⟨xᵢ, ŵ_l⟩ = 1] there ([alive_margin]). A point of [S_m]
    ([StageBlocks.stage_supp]) has margin [1] at every [l ≤ m]
    ([supp_margin_le]) and [0] after, since it lies in [T_l]
    ([supp_margin_after]); a point of [S_m⁺] ([stage_plus]) has margin
    [1] before [m] and above [1] at [m] ([plus_margin]). Every point
    leaves at exactly one stage before the stopping stage [M], through
    [S_m] or [S_m⁺] ([leave_exists], [leave_unique]): the partition of
    eq. 87's step (1).

    The stages are built by [mm_stage], which assumes excluded middle
    and countable choice.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.1, eqs. 59-61 (pp. 26-27),
    and Appendix C.3, eqs. 87-88 (pp. 31-32), which use the margins
    without stating them and assert the partition from eq. 60 (p. 32).

    Contents:
    1. [ŵ_m] in the range of [P̄_{T_m}]
    2. The points listed at a stage
    3. [S_m] and [S_m⁺] at the data
    4. Eq. 87's partition
    5. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Algebra Require Import FreeModule.
From Quince.Combinatorics Require Import FiniteSum FinSubsets FinSubsetEnum.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.DeepLearning Require Import LogisticSeparable MaxMarginStage MaxMarginStep
  MaxMarginStages BlockProjection StageTildes StageBlocks StageChecks StageDecomp.

Local Open Scope hierarchy_scope.

Section Margins.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X).

  #[local] Existing Instance R_decpaths.

  Local Notation stage m := (mm_stage X sep m).
  Local Notation wh m := (st_wh X (stage m)).
  Local Notation stT m := (st_T X (stage m)).
  Local Notation idx m := (st_idx X (stage m)).
  Local Notation Y m := (stage_pts X (idx m) (stT m)).
  Local Notation hw m := (stage m).2.2.2.2.

  (** * 1. [ŵ_m] in the range of [P̄_{T_m}] *)

  (** [⟨xᵢ, ŵ_m⟩ = 0] for [i ∈ T_m]: eq. 63 with [η = 1] writes [ŵ_m]
      as a combination of the points [P̄_{T_m} x]. *)
  Lemma wh_orth `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) (e : stT m i = true) : dot (X i) (wh m) = 0.
  Proof.
    rewrite <- (w_tilde_eq63 X sep 1 Rlt_0_1 m), dot_comm, dot_fvec_rec_l.
    rewrite <- (sum_fin_zero (st_K X (stage m))). apply ap. apply path_forall; intro k.
    unfold supp_pts.
    destruct (bool_cases (s_supp _ (wh m) (hw m) k)) as [t | f].
    - rewrite (mask_true _ _ k t). unfold stage_pts.
      rewrite (dot_comm (cproj _ _ _)), (cproj_orth X (stT m) _ i e). cring_paths.
    - rewrite (mask_false _ _ k f), dot_zero_l. cring_paths.
  Qed.

  Lemma wh_cproj `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) : cproj X (stT m) (wh m) = wh m.
  Proof.
    apply cproj_fix. intro i. destruct (bool_cases (stT m i)) as [t | f].
    - rewrite (mask_true X _ i t). exact (wh_orth m i t).
    - rewrite (mask_false X _ i f). exact (dot_zero_l _).
  Qed.

  (** The margin of a listed point is that of its projection. *)
  Lemma dot_point_wh `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (k : Fin (st_K X (stage m)))
    : dot (X (idx m k)) (wh m) = dot (Y m k) (wh m).
  Proof.
    unfold stage_pts. rewrite cproj_self_adj, wh_cproj. reflexivity.
  Qed.

  (** * 2. The points listed at a stage *)

  (** [xᵢ] is a point of stage [m]. *)
  Definition Alive `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) : Type := {k : Fin (st_K X (stage m)) & idx m k = i}.

  Definition alive_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : Fin N) : Alive 0 i := (i; idpath).

  (** A point of stage [m + 1] was a point of [S̄_m]. *)
  Lemma alive_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) (a : Alive m.+1 i)
    : {k : Fin (st_K X (stage m)) & ((idx m k = i) * (s_bar (Y m) (wh m) (hw m) k = true))%type}.
  Proof.
    destruct a as [j e].
    exact (sub_enum _ _ j; (e, sub_enum_mem _ _ j)).
  Qed.

  (** A point of [S̄_m] is a point of stage [m + 1]. *)
  Lemma alive_of_bar `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (k : Fin (st_K X (stage m)))
    (b : s_bar (Y m) (wh m) (hw m) k = true) : Alive m.+1 (idx m k).
  Proof.
    destruct (sub_enum_hit _ _ k b) as [j e].
    exact (j; ap (idx m) e).
  Qed.

  (** [⟨xᵢ, ŵ_l⟩ = 1] for [l < m] when [xᵢ] is a point of stage [m]. *)
  Theorem alive_margin `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) (a : Alive m i) (l : nat) (hl : (l < m)%nat)
    : dot (X i) (wh l) = 1.
  Proof.
    revert i a l hl. induction m as [| m IH]; intros i a l hl; [destruct (not_lt_zero_r _ hl)|].
    destruct (alive_step m i a) as [k [e b]].
    destruct (check_lt_succ l m hl) as [p | q].
    - destruct p, e. rewrite dot_point_wh. exact (fst (s_bar_zero_dir _ _ _ k b)).
    - exact (IH i (k; e) l q).
  Qed.

  (** * 3. [S_m] and [S_m⁺] at the data *)

  Lemma supp_witness `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) (e : stage_supp X sep m i = true)
    : {k : Fin (st_K X (stage m)) & ((idx m k = i) * (s_supp (Y m) (wh m) (hw m) k = true))%type}.
  Proof.
    destruct (fin_any_witness _ _ e) as [k hk].
    destruct (bool_cases (s_supp (Y m) (wh m) (hw m) k)) as [s | s]; rewrite s in hk; cbn in hk;
      [| destruct (false_ne_true hk)].
    destruct (dec (idx m k = i)) as [p | _]; [| destruct (false_ne_true hk)].
    exact (k; (p, s)).
  Qed.

  (** On [S_m], [⟨xᵢ, ŵ_l⟩ = 1] for [l ≤ m]. *)
  Theorem supp_margin_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) (e : stage_supp X sep m i = true)
    (l : nat) (hl : (l <= m)%nat) : dot (X i) (wh l) = 1.
  Proof.
    destruct (supp_witness m i e) as [k [p s]].
    destruct (check_lt_succ l m (leq_succ hl)) as [q | q].
    - destruct q, p. rewrite dot_point_wh. exact (s_supp_eq _ _ _ k s).
    - exact (alive_margin m i (k; p) l q).
  Qed.

  (** On [S_m], [⟨xᵢ, ŵ_l⟩ = 0] for [l > m]. *)
  Theorem supp_margin_after `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) (e : stage_supp X sep m i = true)
    (l : nat) (hl : (m < l)%nat) : dot (X i) (wh l) = 0.
  Proof.
    apply wh_orth. exact (stage_T_mono X sep m.+1 l hl i (stage_supp_T X sep m i e)).
  Qed.

  (** The indices of [S_m⁺] among the data. *)
  Definition stage_plus `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (i : Fin N) : Bool
    := fin_any _ (fun k => andb (s_plus (Y m) (wh m) k)
                             (if dec (idx m k = i) then true else false)).

  Lemma plus_witness `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) (e : stage_plus m i = true)
    : {k : Fin (st_K X (stage m)) & ((idx m k = i) * (s_plus (Y m) (wh m) k = true))%type}.
  Proof.
    destruct (fin_any_witness _ _ e) as [k hk].
    destruct (bool_cases (s_plus (Y m) (wh m) k)) as [s | s]; rewrite s in hk; cbn in hk;
      [| destruct (false_ne_true hk)].
    destruct (dec (idx m k = i)) as [p | _]; [| destruct (false_ne_true hk)].
    exact (k; (p, s)).
  Qed.

  (** On [S_m⁺], [⟨xᵢ, ŵ_l⟩ = 1] for [l < m] and [⟨xᵢ, ŵ_m⟩ > 1]. *)
  Theorem plus_margin `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) (e : stage_plus m i = true)
    : ((forall l, (l < m)%nat -> dot (X i) (wh l) = 1) * (1 < dot (X i) (wh m)))%type.
  Proof.
    destruct (plus_witness m i e) as [k [p s]]. split.
    - exact (alive_margin m i (k; p)).
    - destruct p. rewrite dot_point_wh. exact (s_plus_true _ _ (hw m) k s).
  Qed.

  (** * 4. Eq. 87's partition *)

  (** [xᵢ] leaves at stage [m], through [S_m] ([true]) or [S_m⁺] ([false]). *)
  Definition Leaves `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) (b : Bool) : Type
    := if b then stage_supp X sep m i = true else stage_plus m i = true.

  Lemma leaves_of `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (k : Fin (st_K X (stage m)))
    : ((s_bar (Y m) (wh m) (hw m) k = true)
       + {b : Bool & Leaves m (idx m k) b})%type.
  Proof.
    assert (self : (if dec (idx m k = idx m k) then true else false) = true).
    { destruct (dec (idx m k = idx m k)) as [_ | c]; [reflexivity | destruct (c idpath)]. }
    destruct (bool_cases (s_supp (Y m) (wh m) (hw m) k)) as [t | f].
    - right. exists true. change (fin_any _ (fun k' => andb (s_supp (Y m) (wh m) (hw m) k')
               (if dec (idx m k' = idx m k) then true else false)) = true).
      apply (fin_any_intro _ _ k). rewrite t, self. reflexivity.
    - destruct (bool_cases (s_eq (Y m) (wh m) k)) as [q | q].
      + left. unfold s_bar. rewrite q, f. reflexivity.
      + right. exists false. apply (fin_any_intro _ _ k).
        change (andb (negb (s_eq (Y m) (wh m) k))
                  (if dec (idx m k = idx m k) then true else false) = true).
        rewrite q, self. reflexivity.
  Qed.

  (** Every point leaves at a stage before the stopping stage. *)
  Theorem leave_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      (M : nat) (hM : st_K X (stage M) = 0%nat) (i : Fin N)
    : {m : nat & ((m < M)%nat * {b : Bool & Leaves m i b})%type}.
  Proof.
    assert (aux : forall n m, (m + n)%nat = M -> Alive m i
                  -> {l : nat & ((l < M)%nat * {b : Bool & Leaves l i b})%type}).
    { induction n as [| n IH]; intros m e [k p].
      - rewrite nat_add_zero_r in e. destruct e. destruct (transport Fin hM k).
      - destruct (leaves_of m k) as [b | [b l]].
        + refine (IH (S m) _ (transport (Alive (S m)) p (alive_of_bar m k b))).
          rewrite nat_add_succ_l, <- nat_add_succ_r. exact e.
        + refine (m; (_, (b; transport (fun j => Leaves m j b) p l))).
          destruct e. rewrite nat_add_succ_r. exact (leq_succ (leq_add_r m n)). }
    exact (aux M 0%nat idpath (alive_zero i)).
  Qed.

  (** A point of stage [m] is a point of every earlier stage. *)
  Lemma alive_down `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) (a : Alive m i) (l : nat) (hl : (l <= m)%nat)
    : Alive l i.
  Proof.
    induction m as [| m IH].
    - destruct (path_zero_leq_zero_r l hl)^. exact a.
    - destruct (check_lt_succ l (S m) (leq_succ hl)) as [p | q].
      + destruct p. exact a.
      + destruct (alive_step m i a) as [k [e _]]. exact (IH (k; e) (leq_pred' q)).
  Qed.

  Lemma leaves_witness `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (i : Fin N) (b : Bool) (l : Leaves m i b)
    : {k : Fin (st_K X (stage m)) & ((idx m k = i)
         * (if b then s_supp (Y m) (wh m) (hw m) k = true else s_plus (Y m) (wh m) k = true))%type}.
  Proof.
    destruct b.
    - destruct (supp_witness m i l) as [k [p s]]. exact (k; (p, s)).
    - destruct (plus_witness m i l) as [k [p s]]. exact (k; (p, s)).
  Qed.

  Lemma s_eq_of_supp `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (k : Fin (st_K X (stage m)))
    (s : s_supp (Y m) (wh m) (hw m) k = true) : s_eq (Y m) (wh m) k = true.
  Proof. exact (s_eq_of _ _ k (s_supp_eq _ _ _ k s)). Qed.

  (** A point leaving at stage [m] is not in [S̄_m]. *)
  Lemma leaves_not_bar `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (k : Fin (st_K X (stage m))) (b : Bool)
    (h : if b then s_supp (Y m) (wh m) (hw m) k = true else s_plus (Y m) (wh m) k = true)
    (c : s_bar (Y m) (wh m) (hw m) k = true) : Empty.
  Proof.
    unfold s_bar in c. destruct b.
    - rewrite h in c. destruct (bool_cases (s_eq (Y m) (wh m) k)) as [q | q];
        rewrite q in c; exact (false_ne_true c).
    - unfold s_plus in h. destruct (bool_cases (s_eq (Y m) (wh m) k)) as [q | q];
        rewrite q in c, h; [exact (false_ne_true h) | exact (false_ne_true c)].
  Qed.

  (** At one stage only, and one way only. *)
  Theorem leave_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (m m' : nat) (i : Fin N) (b b' : Bool)
    (l : Leaves m i b) (l' : Leaves m' i b') : ((m = m') * (b = b'))%type.
  Proof.
    (* leaving at [m] and being a point of a later stage contradict *)
    assert (later : forall m1 m2 b1 (l1 : Leaves m1 i b1) (a : Alive m2 i), (m1 < m2)%nat -> Empty).
    { intros m1 m2 b1 l1 a h.
      destruct (leaves_witness m1 i b1 l1) as [k [p hk]].
      destruct (alive_step m1 i (alive_down m2 i a (S m1) h)) as [k' [p' c]].
      destruct (stage_idx_inj X sep m1 k k' (p @ p'^)).
      exact (leaves_not_bar m1 k b1 hk c). }
    destruct (leaves_witness m i b l) as [k [p hk]].
    destruct (leaves_witness m' i b' l') as [k' [p' hk']].
    destruct (nat_trichotomy m m') as [[lt | eq] | gt].
    - destruct (later m m' b l (k'; p') lt).
    - destruct eq. split; [reflexivity |].
      destruct (stage_idx_inj X sep m k k' (p @ p'^)).
      destruct b, b'; try reflexivity.
      + pose proof (s_eq_of_supp m k hk) as q. unfold s_plus in hk'. rewrite q in hk'.
        destruct (false_ne_true hk').
      + pose proof (s_eq_of_supp m k hk') as q. unfold s_plus in hk. rewrite q in hk.
        destruct (false_ne_true hk).
    - destruct (later m' m b' l' (k; p) gt).
  Qed.

End Margins.

(** * 5. Examples *)

Section Examples.

  Context `{Funext} `{HasTrChoice 0 nat} {d N : nat}
    (X : Fin N -> fvec (R := R) d) (sep : IsSeparable X).

  (** Stage [0] lists every point, by the identity. *)
  Example alive_zero_index `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : Fin N) : (alive_zero X sep i).1 = i := idpath.

  Example leaves_supp `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (i : Fin N)
    : Leaves X sep m i true = (stage_supp X sep m i = true) := idpath.

  Example leaves_plus `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) (i : Fin N)
    : Leaves X sep m i false = (stage_plus X sep m i = true) := idpath.

End Examples.
