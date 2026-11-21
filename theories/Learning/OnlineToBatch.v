(** The online-to-batch conversion. Feed an online learner the losses
    [α_t f(·, ξ_t)] of independent samples [ξ_0, ξ_1, …], so that its
    point [x_t] in round [t] depends on [ξ_0, …, ξ_{t-1}] only, and
    return the weighted average [x̄ = Σ_t α_t x_t / Σ_t α_t] of its
    points. When the mean of every round's loss is a convex risk,
    [E f(w, ξ_t) = F(w)], the average's expected risk is at most
    [F(u) + E Regret_T(u) / Σ_t α_t] for every [u]
    ([online_to_batch]); Orabona takes [u] in [V], which the proof
    does not use. Two steps: a round's loss has the risk's mean,
    [E f(x_t, ξ_t) = E F(x_t)], by the freezing lemma, since [ξ_t] is
    independent of the samples [x_t] depends on ([round_expectation]);
    and the finite Jensen inequality on [Rⁿ] ([convex_vec_average]),
    with the average in [C] ([convex_vec_average_mem]).

    The statements ask less than Orabona's theorem: [F] convex on [C]
    rather than [f] convex in its first argument (the first follows
    from the second), and the mean of each round's loss equal to [F]
    ([hF]) rather than identically distributed samples. The learner is
    deterministic: [x t] is a function of the first [t] samples,
    measurable for the σ-algebra they generate; a learner with its own
    randomness fits by adding that randomness to the sequence as further
    independent variables. Integrability is assumed term by term.

    Original, following Orabona, *Online Learning: A Modern
    Introduction Using Convex Optimization*, arXiv 1912.13213v10,
    Theorem 3.1 and its proof (pp. 24-25); printed pages.

    Contents:
    1. The finite Jensen inequality on [Rⁿ]
    2. A round's loss has the risk's mean
    3. The conversion

    Layer: Learning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing RangeSum
  HPropLattice Subsets Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Laws Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule Convex.
From Quince.Optimization Require Import ConvexVec.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap Borel ProductSigma
  Measure Integrable VecSigma.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence
  IndependentSelection Freezing VarianceSum.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

(** * 1. The finite Jensen inequality on [Rⁿ] *)

Section Average.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (C : fvec (R := R) n -> HProp)
    (cC : IsConvex R C)
    (F : fvec n -> R) (cF : IsConvexOnVec C F)
    (alpha : nat -> R) (ha : forall t, 0 < alpha t)
    (x : nat -> fvec n) (hx : forall t, C (x t)).

  (** The weighted average of the first [T] points. *)
  Definition vec_average (T : nat) : fvec n
    := scalar (/ sum_range alpha T) (sum_range (fun t => scalar (alpha t) (x t)) T).

  Example vec_average_at (T : nat)
    : vec_average T
      = scalar (/ sum_range alpha T) (sum_range (fun t => scalar (alpha t) (x t)) T)
    := idpath.

  (** For [T ≠ 0] the average lies in [C], and [F] there is at most the
      weighted average of the values. *)
  Lemma convex_vec_average_succ (m : nat)
    : C (vec_average m.+1)
      * (F (vec_average m.+1)
         ≤ sum_range (fun t => alpha t * F (x t)) m.+1 / sum_range alpha m.+1).
  Proof.
    induction m as [| m IH].
    - assert (e : vec_average 1 = x 0%nat).
      { unfold vec_average. rewrite !sum_range_succ. apply path_forall; intro i.
        change (/ (0 + alpha 0%nat) * (0 + alpha 0%nat * x 0%nat i) = x 0%nat i).
        cfield_paths. apply Rlt_neq. rewrite Rplus_0_l. apply ha. }
      rewrite e. split; [exact (hx 0%nat) |].
      apply Rle_of_eq. rewrite !sum_range_succ.
      change (F (x 0%nat) = (0 + alpha 0%nat * F (x 0%nat)) / (0 + alpha 0%nat)).
      rewrite !Rplus_0_l. cfield_paths. apply Rlt_neq, ha.
    - destruct IH as [cIH fIH].
      assert (hA : 0 < sum_range alpha m.+1).
      { rewrite sum_range_succ.
        pose proof (sum_range_nonneg alpha m (fun i _ => Rlt_le_incl _ _ (ha i))) as q.
        pose proof (ha m). clear - lem ua q X. linarith. }
      pose proof (ha m.+1) as ha1.
      set (A := sum_range alpha m.+1) in *.
      set (B := sum_range (fun t => alpha t * F (x t)) m.+1) in *.
      set (a := alpha m.+1) in *.
      assert (hAa : 0 < A + a) by (clear - lem ua hA ha1; linarith).
      (* The new average is a convex combination of the old one and the new point. *)
      set (lam := A / (A + a)).
      assert (e : vec_average m.+2 = scalar lam (vec_average m.+1) + scalar (1 - lam) (x m.+1)).
      { unfold vec_average.
        rewrite (sum_range_succ alpha m.+1),
          (sum_range_succ (fun t => scalar (alpha t) (x t)) m.+1).
        fold A a. set (S := sum_range (fun t => scalar (alpha t) (x t)) m.+1).
        apply path_forall; intro i.
        change (/ (A + a) * (S i + a * x m.+1 i) = lam * (/ A * S i) + (1 - lam) * x m.+1 i).
        unfold lam. cfield_paths. exact (Rlt_neq _ hAa, Rlt_neq _ hA). }
      rewrite e.
      assert (e1 : 1 - lam = a / (A + a)).
      { unfold lam. cfield_paths. exact (Rlt_neq _ hAa). }
      assert (h0 : 0 ≤ lam) by exact (Rlt_le_incl _ _ (Rdiv_pos _ _ hA hAa)).
      assert (h1 : lam ≤ 1).
      { pose proof (Rdiv_pos _ _ ha1 hAa) as q. rewrite <- e1 in q. clear - lem ua q. linarith. }
      split; [exact (cC _ _ lam cIH (hx m.+1) h0 h1) |].
      pose proof (cF _ _ lam cIH (hx m.+1) h0 h1) as q.
      pose proof (Rmult_le_compat_l _ _ _ h0 fIH) as q2.
      rewrite (sum_range_succ alpha m.+1), (sum_range_succ (fun t => alpha t * F (x t)) m.+1).
      fold A a B.
      assert (e2 : lam * (B / A) + (1 - lam) * F (x m.+1) = (B + a * F (x m.+1)) / (A + a)).
      { rewrite e1. unfold lam. cfield_paths. exact (Rlt_neq _ hAa, Rlt_neq _ hA). }
      clear - lem ua q q2 e2. pose proof (Rle_of_eq _ _ e2). linarith.
  Qed.

  Lemma convex_vec_average_mem (T : nat) (hT : T <> 0%nat) : C (vec_average T).
  Proof.
    destruct T as [| m]; [contradiction (hT idpath) | exact (fst (convex_vec_average_succ m))].
  Qed.

  (** The finite Jensen inequality. *)
  Lemma convex_vec_average (T : nat) (hT : T <> 0%nat)
    : F (vec_average T) ≤ sum_range (fun t => alpha t * F (x t)) T / sum_range alpha T.
  Proof.
    destruct T as [| m]; [contradiction (hT idpath) | exact (snd (convex_vec_average_succ m))].
  Qed.

End Average.

(** * 2. A round's loss has the risk's mean *)

Section OnlineToBatch.

  Context `{HasTrChoice 0 nat} `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    {Z : Type} `{IsSigmaAlgebra Z}
    (xi : nat -> X -> Z) (hm : forall k, IsMeasurableMap (xi k)) (hi : IndependentSeq P xi)
    {n : nat} (C : fvec (R := R) n -> HProp) (cC : IsConvex R C)
    (f : fvec n -> Z -> R) (mf : IsMeasurableMap (fun p : fvec n * Z => f (fst p) (snd p)))
    (F : fvec n -> R) (hF : forall t w, expectation P (fun s => f w (xi t s)) = F w)
    (cF : IsConvexOnVec C F)
    (x : nat -> X -> fvec n) (hC : forall t s, C (x t s))
    (mx : forall t, @IsMeasurableMap X (fvec n)
                      (measurable_generated (select_event xi (fun _ => true) t)) _ (x t)).

  (** The learner's point [x t] depends on the first [t] samples, and
      [ξ_t] is independent of them. *)
  Lemma round_expectation (t : nat)
    (it : IsIntegrable (pmeasure P) (fun s => f (x t s) (xi t s)))
    : expectation P (fun s => f (x t s) (xi t s)) = expectation P (fun s => F (x t s)).
  Proof.
    refine (freeze_expectation P xi hm hi (fun _ => true) t t
              (leaves_out_ge _ t t (Nat.Core.leq_refl t)) (x t) (mx t)
              (fun p : fvec n * Z => f (fst p) (snd p)) mf it @ _).
    apply ap. apply path_forall; intro s. exact (hF t (x t s)).
  Qed.

  (** * 3. The conversion *)

  (** Orabona, Theorem 3.1, for a deterministic learner. The
      comparator [u] need not lie in [C]: the proof uses only
      [E f(u, ξ_t) = F(u)]. *)
  Theorem online_to_batch (alpha : nat -> R) (ha : forall t, 0 < alpha t) (T : nat)
    (hT : T <> 0%nat) (u : fvec n)
    (it : forall t, IsIntegrable (pmeasure P) (fun s => f (x t s) (xi t s)))
    (iF : forall t, IsIntegrable (pmeasure P) (fun s => F (x t s)))
    (iu : forall t, IsIntegrable (pmeasure P) (fun s => f u (xi t s)))
    (ia : IsIntegrable (pmeasure P) (fun s => F (vec_average alpha (fun t => x t s) T)))
    : expectation P (fun s => F (vec_average alpha (fun t => x t s) T))
      ≤ F u + expectation P (fun s => sum_range (fun t => alpha t * (f (x t s) (xi t s)
                                                                  - f u (xi t s))) T)
              / sum_range alpha T.
  Proof.
    assert (hA : 0 < sum_range alpha T).
    { destruct T as [| m]; [contradiction (hT idpath) |]. rewrite sum_range_succ.
      pose proof (sum_range_nonneg alpha m (fun i _ => Rlt_le_incl _ _ (ha i))) as q.
      pose proof (ha m) as q2. clear - lem ua q q2. linarith. }
    set (A := sum_range alpha T) in *.
    set (E := fun t => expectation P (fun s => f (x t s) (xi t s))).
    (* Jensen at each sample, then the mean: [E F(x̄) ≤ Σ_t α_t E f(x_t, ξ_t) / A]. *)
    assert (iaF : forall t, IsIntegrable (pmeasure P) (fun s => alpha t * F (x t s)))
      by (intro t; exact (integrable_scal _ (alpha t) _ (IsIntegrable0 := iF t))).
    assert (iS : IsIntegrable (pmeasure P) (fun s => sum_range (fun t => alpha t * F (x t s)) T))
      by exact (integrable_sum_range P _ iaF T).
    assert (h1 : expectation P (fun s => F (vec_average alpha (fun t => x t s) T))
                 ≤ expectation P (fun s => / A * sum_range (fun t => alpha t * F (x t s)) T)).
    { apply (expectation_mono P); [exact ia | exact (integrable_scal _ (/ A) _) |].
      intro s.
      pose proof (convex_vec_average C cC F cF alpha ha (fun t => x t s) (fun t => hC t s) T hT)
        as q.
      refine (Rle_rewrite_r _ q). fold A. cring_paths. }
    pose proof (integrable_measurable _ (IsIntegrable := iS)) as mS.
    rewrite (expectation_scal P (/ A) _), (expectation_sum_range P _ iaF T) in h1.
    assert (e1 : forall t, expectation P (fun s => alpha t * F (x t s)) = alpha t * E t).
    { intro t. pose proof (integrable_measurable _ (IsIntegrable := iF t)) as mF.
      rewrite (expectation_scal P (alpha t) _). unfold E.
      rewrite (round_expectation t (it t)). reflexivity. }
    rewrite (sum_range_ext _ _ T (fun t _ => e1 t)) in h1.
    (* The regret's mean: [Σ_t α_t E f(x_t, ξ_t) - A F(u)]. *)
    set (k := fun t s => alpha t * f (x t s) (xi t s) + - alpha t * f u (xi t s)).
    assert (ef : (fun s => sum_range (fun t => alpha t * (f (x t s) (xi t s) - f u (xi t s))) T)
                 = (fun s => sum_range (fun t => k t s) T)).
    { apply path_forall; intro s. apply sum_range_ext; intros t _. unfold k. cring_paths. }
    assert (ik : forall t, IsIntegrable (pmeasure P) (k t)).
    { intro t.
      exact (integrable_plus _ _ _
               (IsIntegrable0 := integrable_scal _ (alpha t) _ (IsIntegrable0 := it t))
               (IsIntegrable1 := integrable_scal _ (- alpha t) _ (IsIntegrable0 := iu t))). }
    assert (ek : forall t, expectation P (k t) = alpha t * E t + - alpha t * F u).
    { intro t. unfold k.
      pose proof (integrable_scal _ (alpha t) _ (IsIntegrable0 := it t)) as j1.
      pose proof (integrable_scal _ (- alpha t) _ (IsIntegrable0 := iu t)) as j2.
      cbn beta in j1, j2.
      rewrite (expectation_plus P (fun s => alpha t * f (x t s) (xi t s))
                 (fun s => - alpha t * f u (xi t s))).
      pose proof (integrable_measurable _ (IsIntegrable := it t)) as m1.
      pose proof (integrable_measurable _ (IsIntegrable := iu t)) as m2.
      rewrite (expectation_scal P (alpha t) _), (expectation_scal P (- alpha t) _), (hF t u).
      reflexivity. }
    rewrite ef, (expectation_sum_range P k ik T), (sum_range_ext _ _ T (fun t _ => ek t)),
      sum_range_plus.
    assert (es : forall m, sum_range (fun t => - alpha t * F u) m = - (sum_range alpha m * F u)).
    { intro m; induction m as [| m IHm]; [change (0 = - (0 * F u)); cring_paths |].
      rewrite !sum_range_succ, IHm. cring_paths. }
    rewrite es. fold A.
    assert (e3 : F u + (sum_range (fun t => alpha t * E t) T + - (A * F u)) / A
                 = / A * sum_range (fun t => alpha t * E t) T).
    { cfield_paths. exact (Rlt_neq _ hA). }
    rewrite e3. exact h1.
  Qed.

End OnlineToBatch.
