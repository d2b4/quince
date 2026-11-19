(** The dual multipliers of the hard-margin problem. For the
    maximum-margin separator [ŵ] of points [xᵢ] ([MaxMargin]), there
    are [αᵢ ≥ 0], zero off the support set [{i : ⟨xᵢ, ŵ⟩ = 1}], with
    [ŵ = Σ αᵢ xᵢ] ([max_margin_kkt]): the KKT conditions of eq. 4, and
    the dual solutions over which eq. 60 defines [S_m].

    First the first-order condition ([max_margin_first_order]): if
    [⟨xᵢ, v⟩ ≥ 0] for every support point then [⟨ŵ, v⟩ ≥ 0]. Were
    [⟨ŵ, v⟩ = G < 0], the step [ŵ + s v] would stay in the margin set
    for [s] small against the slack of every other point
    ([step_feasible], with [slack_step]), and
    [‖ŵ + s v‖² = ‖ŵ‖² + 2 s G + s² ‖v‖²] would fall below [‖ŵ‖²] once
    [s ‖v‖² ≤ -G]; one [s = 1 / (1 + Σ slack + ‖v‖²/(-G))] does both
    ([inv_sum_le]). Then Farkas's lemma in conic form
    (Optimization/ConeFarkas), for the support points with the others
    replaced by [0] ([support_points]), puts [ŵ] in their cone, since
    its other branch would give a [v] that breaks the first-order
    condition.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: eqs. 4 and 6 (p. 4), eq. 6 being the
    KKT conditions of eq. 4, which the paper reaches in a proof sketch
    and uses without proof, and Appendix C.1, eqs. 59-60 (p. 26), the
    dual solutions of the hard-margin problem.

    Contents:
    1. The first-order condition
    2. The multipliers
    3. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule FreeModuleRec.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Optimization Require Import ConeFarkas.
From Quince.DeepLearning Require Import MaxMargin ExpSystem.

Local Open Scope hierarchy_scope.

(** [s = 1 / (1 + A + B)] has [s A ≤ 1] and [s B ≤ 1]. *)
Lemma inv_sum_le `{lem : ExcludedMiddle} `{ua : Univalence} (A B : R) (hA : 0 ≤ A) (hB : 0 ≤ B)
  : prod (0 < / (1 + A + B)) (prod (/ (1 + A + B) * A ≤ 1) (/ (1 + A + B) * B ≤ 1)).
Proof.
  assert (hD : 0 < 1 + A + B) by (pose proof Rlt_0_1; linarith).
  assert (hs : 0 < / (1 + A + B)) by exact (Rinv_pos _ hD).
  assert (e : / (1 + A + B) * (1 + A + B) = 1) by (cfield_paths; repeat split; positivity).
  refine (hs, (_, _)).
  - pose proof (Rmult_le_compat_l (/ (1 + A + B)) A (1 + A + B) (Rlt_le_incl _ _ hs)
                  ltac:(pose proof Rlt_0_1; linarith)).
    linarith.
  - pose proof (Rmult_le_compat_l (/ (1 + A + B)) B (1 + A + B) (Rlt_le_incl _ _ hs)
                  ltac:(pose proof Rlt_0_1; linarith)).
    linarith.
Qed.

Section KKT.

  (** * 1. The first-order condition *)

  (** How far point [i] lets a step along [v] go, as [1/s]: [0] if
      [⟨xᵢ, v⟩ ≥ 0], else [-⟨xᵢ, v⟩ / (⟨xᵢ, ŵ⟩ - 1)]. *)
  Definition slack_step `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (v : fvec (R := R) d) (i : Fin N) : R
    := match Rle_lt_dec 0 (dot (X i) v) with
       | inl _ => 0
       | inr _ => - dot (X i) v * / (dot (X i) wh - 1)
       end.

  (** A point with [⟨xᵢ, v⟩ < 0] is off the support set. *)
  Lemma inactive_gap `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh) (v : fvec (R := R) d)
    (hv : forall i, dot (X i) wh = 1 -> 0 ≤ dot (X i) v)
    (i : Fin N) (k : dot (X i) v < 0)
    : 0 < dot (X i) wh - 1.
  Proof.
    pose proof (fst hwh i : 1 ≤ dot (X i) wh) as h1.
    destruct (Rle_lt_dec (dot (X i) wh) 1) as [k1 | k1].
    - assert (e : dot (X i) wh = 1) by exact (Rle_antisym _ _ k1 h1).
      pose proof (hv i e). linarith.
    - linarith.
  Qed.

  Lemma slack_step_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh) (v : fvec (R := R) d)
    (hv : forall i, dot (X i) wh = 1 -> 0 ≤ dot (X i) v) (i : Fin N)
    : 0 ≤ (slack_step X wh) v i.
  Proof.
    unfold slack_step. destruct (Rle_lt_dec 0 (dot (X i) v)) as [k | k].
    - exact (Rle_refl 0).
    - pose proof (Rinv_pos _ (inactive_gap X wh hwh v hv i k)) as g.
      apply Rlt_le_incl. apply Rmult_lt_0_compat; [linarith | exact g].
  Qed.

  Lemma step_feasible `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh) (v : fvec (R := R) d)
    (hv : forall i, dot (X i) wh = 1 -> 0 ≤ dot (X i) v)
    (s : R) (hs : 0 ≤ s) (hk : forall i, s * (slack_step X wh) v i ≤ 1)
    : margin_set X (wh + scalar s v).
  Proof.
    intro i. cbn. rewrite dot_plus_r, dot_scalar_r.
    pose proof (fst hwh i : 1 ≤ dot (X i) wh) as h1.
    pose proof (hk i) as k. unfold slack_step in k.
    destruct (Rle_lt_dec 0 (dot (X i) v)) as [c | c].
    - pose proof (Rmult_le_pos _ _ hs c). linarith.
    - pose proof (inactive_gap X wh hwh v hv i c) as g.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ g) k) as k2.
      assert (e : (dot (X i) wh - 1) * (s * (- dot (X i) v * / (dot (X i) wh - 1)))
                  = - (s * dot (X i) v))
        by (cfield_paths; repeat split; positivity).
      rewrite e in k2. linarith.
  Qed.

  Theorem max_margin_first_order `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh) (v : fvec (R := R) d)
    (hv : forall i, dot (X i) wh = 1 -> 0 ≤ dot (X i) v)
    : 0 ≤ dot wh v.
  Proof.
    destruct (Rle_lt_dec 0 (dot wh v)) as [k | g]; [exact k |].
    set (G := dot wh v) in *.
    set (A := sum_fin N (slack_step X wh v)).
    set (B := dot v v * / (- G)).
    assert (hA : 0 ≤ A) by exact (sum_fin_nonneg N _ (slack_step_nonneg X wh hwh v hv)).
    assert (gi : 0 < / (- G)) by (apply Rinv_pos; linarith).
    assert (hB : 0 ≤ B) by exact (Rmult_le_pos _ _ (dot_self_nonneg v) (Rlt_le_incl _ _ gi)).
    destruct (inv_sum_le A B hA hB) as [hs [sA sB]].
    set (s := / (1 + A + B)) in *.
    assert (hk : forall i, s * (slack_step X wh) v i ≤ 1).
    { intro i. pose proof (sum_fin_term_le N _ (slack_step_nonneg X wh hwh v hv) i) as t.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hs) t). unfold A in sA. linarith. }
    pose proof (snd hwh _ (step_feasible X wh hwh v hv s (Rlt_le_incl _ _ hs) hk)) as ho.
    rewrite !dot_plus_l, !dot_plus_r, !dot_scalar_l, !dot_scalar_r, (dot_comm v wh) in ho.
    change (dot wh v) with G in ho.
    assert (sq : s * dot v v ≤ - G).
    { pose proof (Rmult_le_compat_l (- G) _ _ ltac:(linarith) sB) as k.
      assert (e : - G * (s * B) = s * dot v v)
        by (unfold B; cfield_paths; exact (Rlt_neq_neg _ g)).
      rewrite e in k. linarith. }
    assert (o2 : 0 ≤ s * (2 * G + s * dot v v)).
    { assert (e : s * (2 * G + s * dot v v) = s * G + s * G + s * (s * dot v v)) by cring_paths.
      rewrite e. linarith. }
    pose proof (Rmult_le_compat_l s (2 * G + s * dot v v) G (Rlt_le_incl _ _ hs)
                  ltac:(linarith)) as o3.
    pose proof (Rmult_lt_0_compat s (- G) hs ltac:(linarith)) as o4.
    assert (e : s * (- G) = - (s * G)) by cring_paths. rewrite e in o4.
    assert (z : Empty) by linarith. destruct z.
  Qed.

  (** * 2. The multipliers *)

  #[local] Existing Instance R_decpaths.

  (** The support points, the others replaced by [0]. *)
  Definition support_points `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (i : Fin N) : fvec (R := R) d
    := match dec (dot (X i) wh = 1) with
       | inl _ => X i
       | inr _ => 0
       end.

  (** The KKT conditions of the hard-margin problem. *)
  Theorem max_margin_kkt `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (hwh : IsMaxMargin X wh)
    : {alpha : Fin N -> R
       & (forall i, 0 ≤ alpha i)
         * (forall i, ~ (dot (X i) wh = 1) -> alpha i = 0)
         * (wh = fvec_rec N X alpha)}%type.
  Proof.
    destruct (cone_alternative (support_points X wh) wh) as [[a [ha e]] | [v [hv k]]].
    - set (alpha := fun i => match dec (dot (X i) wh = 1) with
                             | inl _ => a i
                             | inr _ => 0
                             end).
      refine (alpha; ((fun i => _, fun i n => _), _)).
      + unfold alpha. destruct (dec (dot (X i) wh = 1)); [exact (ha i) | exact (Rle_refl 0)].
      + unfold alpha. destruct (dec (dot (X i) wh = 1)) as [p | _]; [destruct (n p) |].
        reflexivity.
      + apply path_forall; intro j. refine ((e j)^ @ _). rewrite fvec_rec_coord.
        apply sum_fin_ext. intro i. unfold alpha, support_points.
        destruct (dec (dot (X i) wh = 1)); [reflexivity |].
        change (a i * 0 = 0 * X i j). cring_paths.
    - assert (h : forall i, dot (X i) wh = 1 -> 0 ≤ dot (X i) v).
      { intros i p. pose proof (hv i) as q. unfold support_points in q.
        destruct (dec (dot (X i) wh = 1)) as [_ | n]; [exact q | destruct (n p)]. }
      pose proof (max_margin_first_order X wh hwh v h). assert (z : Empty) by linarith. destruct z.
  Qed.

End KKT.

(** * 3. Examples *)

Section Examples.

  #[local] Existing Instance R_decpaths.

  (** A point with [⟨xᵢ, v⟩ ≥ 0] does not limit the step. *)
  Example slack_step_free `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (v : fvec (R := R) d) (i : Fin N) (k : 0 ≤ dot (X i) v)
    : slack_step X wh v i = 0.
  Proof. unfold slack_step. destruct (Rle_lt_dec 0 (dot (X i) v)); [reflexivity |]. linarith. Qed.

  Example support_points_on `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (wh : fvec (R := R) d)
      (i : Fin N) (p : dot (X i) wh = 1)
    : support_points X wh i = X i.
  Proof. unfold support_points. destruct (dec (dot (X i) wh = 1)) as [_ | n]; [reflexivity |].
    destruct (n p). Qed.

End Examples.
