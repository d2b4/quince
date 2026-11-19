(** The dual solutions of the hard-margin problem, and the
    alternative for one support point. For points [xₙ] and their
    maximum-margin separator [ŵ] ([MaxMargin]), the dual solutions
    ([IsDualSol]) are the [α ≥ 0], zero off the support set
    [{i : ⟨xᵢ, ŵ⟩ = 1}], with [ŵ = Σ αᵢ xᵢ]; [MaxMarginKKT] gives one
    ([dual_sol0]). For a direction [u] with [⟨xᵢ, u⟩ ≥ 0] on the
    support set ([NonnegSupp]), [⟨ŵ, u⟩ = Σ αᵢ ⟨xᵢ, u⟩] is a sum of
    nonnegative terms, each [0] once [⟨ŵ, u⟩ ≤ 0] ([dual_term_zero]).

    For a support point [n], Farkas's lemma in conic form
    (Optimization/ConeFarkas) for the other support points and [-ŵ]
    ([alt_gen]), with target [-xₙ], gives either [β, s ≥ 0] with
    [xₙ + Σ βᵢ xᵢ = s ŵ], so that [(α⁰ + eₙ + β) / (1 + s)] is a dual
    solution with [αₙ > 0] ([PosDual]), or a direction [u] with
    [⟨xᵢ, u⟩ ≥ 0] on the support set, [⟨xₙ, u⟩ > 0] and [⟨ŵ, u⟩ = 0]
    ([ZeroDir]), by the first-order condition
    ([max_margin_first_order]) ([dual_pos_alternative]). The two
    exclude each other ([pos_dual_not_zero_dir]). So the alternative
    decides eq. 60's [S_m] without excluded middle
    (DeepLearning/MaxMarginStage).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.1, eq. 60 (p. 26), whose
    [S_m] quantifies over these dual solutions.

    Contents:
    1. The dual solutions
    2. The alternative for one support point
    3. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule FreeModuleRec.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Optimization Require Import ConeFarkas.
From Quince.DeepLearning Require Import MaxMargin MaxMarginKKT ExpSystem.

Local Open Scope hierarchy_scope.

Section Dual.

  #[local] Existing Instance R_decpaths.

  (** * 1. The dual solutions *)

  Definition IsDualSol
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d) (alpha : Fin N -> R) : Type
    := (forall i, 0 ≤ alpha i) * (forall i, ~ (dot (X i) wh = 1) -> alpha i = 0)
       * (wh = fvec_rec N X alpha).

  Definition dual_sol0 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh)
      : {alpha : Fin N -> R & (IsDualSol X wh) alpha} := max_margin_kkt X wh hwh.

  (** [⟨ŵ, u⟩ = Σ αᵢ ⟨xᵢ, u⟩]. *)
  Lemma dot_wh_dual `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (alpha : Fin N -> R) (ha : IsDualSol X wh alpha) (u : fvec (R := R) d)
    : dot wh u = sum_fin N (fun i => alpha i * dot (X i) u).
  Proof.
    rewrite (snd ha). exact (dot_fvec_rec_l N X alpha u).
  Qed.

  (** A direction nonnegative on the support set. *)
  Definition NonnegSupp
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d) (u : fvec (R := R) d) : Type
    := forall i, dot (X i) wh = 1 -> 0 ≤ dot (X i) u.

  Lemma dual_term_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (alpha : Fin N -> R) (ha : IsDualSol X wh alpha) (u : fvec (R := R) d)
    (hu : NonnegSupp X wh u) (i : Fin N)
    : 0 ≤ alpha i * dot (X i) u.
  Proof.
    destruct (dec (dot (X i) wh = 1)) as [e | n].
    - exact (Rmult_le_pos _ _ (fst (fst ha) i) (hu i e)).
    - rewrite (snd (fst ha) i n). assert (z : 0 * dot (X i) u = 0) by cring_paths.
      rewrite z. exact (Rle_refl 0).
  Qed.

  (** If moreover [⟨ŵ, u⟩ ≤ 0], every term of [Σ αᵢ ⟨xᵢ, u⟩] is [0]. *)
  Lemma dual_term_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (alpha : Fin N -> R) (ha : IsDualSol X wh alpha) (u : fvec (R := R) d)
    (hu : NonnegSupp X wh u) (h0 : dot wh u ≤ 0) (i : Fin N)
    : alpha i * dot (X i) u = 0.
  Proof.
    pose proof (sum_fin_nonneg N _ (dual_term_nonneg X wh alpha ha u hu)) as s.
    rewrite <- (dot_wh_dual X wh alpha ha u) in s.
    apply (sum_fin_nonneg_zero N _ (dual_term_nonneg X wh alpha ha u hu)).
    rewrite <- (dot_wh_dual X wh alpha ha u). exact (Rle_antisym _ _ h0 s).
  Qed.

  (** * 2. The alternative for one support point *)

  (** A dual solution weighting [n]. *)
  Definition PosDual
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d) (n : Fin N) : Type
    := {alpha : Fin N -> R & (IsDualSol X wh) alpha * (0 < alpha n)}%type.

  (** A direction that separates [n] from the other support points
      along the face [⟨ŵ, u⟩ = 0]. *)
  Definition ZeroDir
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d) (n : Fin N) : Type
    := {u : fvec (R := R) d & (NonnegSupp X wh) u * (0 < dot (X n) u) * (dot wh u = 0)}%type.

  Lemma pos_dual_not_zero_dir `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (n : Fin N) (p : PosDual X wh n) (z : ZeroDir X wh n) : Empty.
  Proof.
    destruct p as [alpha [ha pn]], z as [u [[hu un] e]].
    pose proof (dual_term_zero X wh alpha ha u hu ltac:(rewrite e; exact (Rle_refl 0)) n) as t.
    pose proof (Rmult_lt_0_compat _ _ pn un). linarith.
  Qed.

  (** The support points other than [n], the others replaced by [0]. *)
  Definition supp_others `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (n i : Fin N) : fvec (R := R) d
    := match dec (dot (X i) wh = 1), dec (i = n) with
       | inl _, inr _ => X i
       | _, _ => 0
       end.

  (** Those, and [-ŵ]. *)
  Definition alt_gen `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (n : Fin N) (l : Fin N.+1) : fvec (R := R) d
    := match l with
       | inl i => (supp_others X wh) n i
       | inr _ => - wh
       end.

  Theorem dual_pos_alternative `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh)
      (n : Fin N) (en : dot (X n) wh = 1) : PosDual X wh n + (ZeroDir X wh) n.
  Proof.
    destruct (cone_alternative (alt_gen X wh n) (- X n)) as [[beta [hb e]] | [v [hv k]]].
    2: { right. pose proof (hv (inr tt)) as hw. cbn in hw. rewrite dot_neg_l in hw, k.
         assert (hu : NonnegSupp X wh v).
         { intros i ei. destruct (dec (i = n)) as [p | p].
           - destruct p. linarith.
           - pose proof (hv (inl i)) as q. cbn in q. unfold supp_others in q.
             destruct (dec (dot (X i) wh = 1)) as [_ | c]; [| destruct (c ei)].
             destruct (dec (i = n)) as [p' | _]; [destruct (p p') | exact q]. }
         pose proof (max_margin_first_order X wh hwh v hu).
         assert (p1 : 0 < dot (X n) v) by linarith.
         assert (p2 : dot wh v = 0) by (apply Rle_antisym; linarith).
         exact (v; ((hu, p1), p2)). }
    left. destruct (dual_sol0 X wh hwh) as [a0 ha0].
    (* [xₙ + Σ b'ᵢ xᵢ = s ŵ], that is [Σ gᵢ xᵢ = s ŵ] *)
    set (s := beta (inr tt)).
    set (b' := fun i => match dec (dot (X i) wh = 1), dec (i = n) with
                        | inl _, inr _ => beta (inl i)
                        | _, _ => 0
                        end).
    set (g := fun i => (if dec (i = n) then 1 else 0) + b' i).
    assert (hg : forall j, fvec_rec N X g j = s * wh j).
    { intro j. pose proof (e j) as ej.
      change (sum_fin N (fun k => beta (inl k) * (supp_others X wh) n k j) + s * (- wh j) = - X n j) in ej.
      assert (e1 : sum_fin N (fun k => beta (inl k) * (supp_others X wh) n k j)
                   = sum_fin N (fun k => b' k * X k j)).
      { apply sum_fin_ext. intro k. unfold b', supp_others.
        destruct (dec (dot (X k) wh = 1)) as [c1 | c1]; destruct (dec (k = n)) as [c2 | c2].
        all: cbn.
        all: first [reflexivity | (change (beta (inl k) * 0 = 0 * X k j); cring_paths)]. }
      assert (e2 : sum_fin N (fun k => (if dec (k = n) then 1 else 0) * X k j) = X n j).
      { rewrite (sum_fin_single N _ n).
        - destruct (dec (n = n)) as [_ | c]; [cring_paths | destruct (c idpath)].
        - intros k c. destruct (dec (k = n)) as [p | _]; [destruct (c p) | cring_paths]. }
      rewrite fvec_rec_coord. unfold g.
      rewrite (sum_fin_ext N _ (fun k => (if dec (k = n) then 1 else 0) * X k j + b' k * X k j)).
      2: { intro k. cring_paths. }
      rewrite sum_fin_plus, e2, <- e1. linarith. }
    assert (hs : 0 ≤ s) by exact (hb (inr tt)).
    assert (hb' : forall i, 0 ≤ b' i).
    { intro i. unfold b'. destruct (dec (dot (X i) wh = 1)); [destruct (dec (i = n)) |];
        first [exact (hb (inl i)) | exact (Rle_refl 0)]. }
    assert (hg0 : forall i, 0 ≤ g i).
    { intro i. unfold g. pose proof (hb' i). destruct (dec (i = n)); linarith. }
    assert (gn : 1 ≤ g n).
    { unfold g, b'. destruct (dec (n = n)) as [_ | c]; [| destruct (c idpath)].
      destruct (dec (dot (X n) wh = 1)); linarith. }
    assert (goff : forall i, ~ (dot (X i) wh = 1) -> g i = 0).
    { intros i c. unfold g, b'.
      destruct (dec (dot (X i) wh = 1)) as [p | _]; [destruct (c p) |].
      destruct (dec (i = n)) as [p | _]; [destruct p; destruct (c en) | cring_paths]. }
    (* [α = (α⁰ + g) / (1 + s)] *)
    assert (h1s : 0 < 1 + s) by linarith.
    pose proof (Rinv_pos _ h1s) as hi.
    refine (fun i => / (1 + s) * (a0 i + g i); (((fun i => _, fun i c => _), _), _)); cbn beta.
    - pose proof (fst (fst ha0) i). pose proof (hg0 i). apply Rmult_le_pos; linarith.
    - rewrite (snd (fst ha0) i c), (goff i c). cring_paths.
    - apply path_forall. intro j. rewrite fvec_rec_coord.
      rewrite (sum_fin_ext N _ (fun i => / (1 + s) * (a0 i * X i j + g i * X i j))).
      2: { intro i. cring_paths. }
      rewrite <- sum_fin_mult_l, sum_fin_plus, <- (fvec_rec_coord X a0 j),
        <- (fvec_rec_coord X g j).
      rewrite hg, <- (snd ha0). cfield_paths. repeat split; positivity.
    - pose proof (fst (fst ha0) n). apply Rmult_lt_0_compat; [exact hi | linarith].
  Qed.

End Dual.

(** * 3. Examples *)

Section Examples.

  #[local] Existing Instance R_decpaths.

  Example is_dual_sol_at
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d) (alpha : Fin N -> R)
    : IsDualSol X wh alpha
      = ((forall i, 0 ≤ alpha i) * (forall i, ~ (dot (X i) wh = 1) -> alpha i = 0)
         * (wh = fvec_rec N X alpha))%type
    := idpath.

  Example dual_sol0_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh) (i : Fin N) : 0 ≤ (dual_sol0 X wh hwh).1 i
    := fst (fst (dual_sol0 X wh hwh).2) i.

  Example nonneg_supp_zero `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d) : NonnegSupp X wh 0.
  Proof. intros i _. rewrite dot_zero_r. exact (Rle_refl 0). Qed.

  (** The generators for [n] leave [xₙ] out. *)
  Example supp_others_self `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (n : Fin N) : supp_others X wh n n = 0.
  Proof.
    unfold supp_others. destruct (dec (n = n)) as [_ | c]; [| destruct (c idpath)].
    destruct (dec (dot (X n) wh = 1)); reflexivity.
  Qed.

  Example alt_gen_last `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (n : Fin N) : alt_gen X wh n (inr tt) = - wh := idpath.

End Examples.
