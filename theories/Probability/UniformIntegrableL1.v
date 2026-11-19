(** Uniform integrability and convergence in [L¹]. On a finite
    measure, a uniformly integrable sequence converging almost everywhere
    to a measurable [f] has [f] integrable ([integrable_unif_limit]) and
    converges to it in [L¹] ([unif_integrable_l1_cv]): Durrett's Theorem
    4.6.3, (i) ⇒ (ii), for convergence almost everywhere in place of
    convergence in probability. The proof is Durrett's: [|u n - f|] is at
    most the distance between [u n] and [f] clamped to [[-M, M]], which
    tends to [0] by dominated convergence, plus the tails of [u n] and [f]
    beyond [M]; Fatou's lemma makes [f] integrable.

    For martingales: a uniformly integrable submartingale converges
    almost everywhere and in [L¹] (Durrett's Theorem 4.6.4, (i) ⇒ (ii),
    [unif_submartingale_cv]); a martingale converging in [L¹] to [L] has
    [Y n = E(L | F n)], its integrals over the sets of [F n] those of [L]
    (Lemma 4.6.6, [martingale_l1_limit_sets]); so a uniformly integrable
    martingale is closed by its limit ([unif_martingale_closed], Theorem
    4.6.7 (i) ⇒ (ii), (iv)), and a martingale closed by an integrable [L]
    is uniformly integrable ([isuniformlyintegrable_martingale_closed],
    (iv) ⇒ (i)). The [L¹] bound that uniform integrability gives only
    merely ([unif_integrable_l1_bound]) is an argument of the theorems
    whose conclusions are not propositions, and Theorem 4.6.4 as Durrett
    states it is [unif_submartingale_cv_merely].

    Original, following Durrett, *Probability: Theory and Examples*, 5th
    edition (version of January 11, 2019), section 4.6, pp. 245-247
    (Theorems 4.6.3, 4.6.4 and 4.6.7, Lemma 4.6.6).

    Contents:
    1. Clamping
    2. The limit is integrable
    3. Convergence in L¹
    4. Martingales
    5. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Orders Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle MinMax
  Dist Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSup
  ExtendedSupSet ExtendedSeries Measure MeasurableReal MeasurableExtended IntegralAdditive Integrable
  IntegralLinear IntegralAE AlmostEverywhere ExtendedLimits IndicatorReal DominatedConvergence
  IntegrableSets.
From Quince.Probability Require Import Filtration Martingale MartingaleConvergence
  UniformIntegrable.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

Section UniformL1.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (hfin : mu ⊤ <> infty).

  (** * 1. Clamping *)

  (** [|y - φ_M(y)| ≤ |y| 1_{|y| > M}], [φ_M] the clamp to [[-M, M]]. *)
  Lemma abs_sub_clamp_le (f : X -> R) (M : R) (hM : 0 ≤ M) (x : X)
    : Rabs (f x - clamp (- M) M (f x)) ≤ tail_fun f M x.
  Proof.
    unfold tail_fun. destruct (Rle_lt_dec (Rabs (f x)) M) as [l | a].
    - rewrite (rind_out (tail_set f M) x (fun a => Rlt_not_le _ _ a l)).
      destruct (Rabs_le_bounds _ _ l) as [l1 l2]. rewrite (clamp_id _ _ _ l1 l2).
      assert (e : f x - f x = 0) by cring_paths. rewrite e, Rabs_R0. apply Rle_of_eq. cring_paths.
    - rewrite (rind_in (tail_set f M) x a). change (M < Rabs (f x)) in a.
      destruct (Rle_lt_dec 0 (f x)) as [p | n].
      + rewrite (Rabs_pos_eq (f x) p) in *.
        rewrite (clamp_above (- M) M (f x) ltac:(linarith) ltac:(linarith)).
        rewrite (Rabs_pos_eq (f x - M) ltac:(linarith)). linarith.
      + rewrite (Rabs_left (f x) n) in *. rewrite (clamp_below (- M) M (f x) ltac:(linarith)).
        rewrite (Rabs_left (f x - - M) ltac:(linarith)). linarith.
  Qed.

  Lemma abs_sub_le_clamp (u f : X -> R) (M : R) (hM : 0 ≤ M) (x : X)
    : Rabs (u x - f x)
      ≤ Rabs (clamp (- M) M (u x) - clamp (- M) M (f x)) + tail_fun u M x + tail_fun f M x.
  Proof.
    set (a := u x). set (b := f x). set (ca := clamp (- M) M a). set (cb := clamp (- M) M b).
    pose proof (abs_sub_clamp_le u M hM x) as hu. pose proof (abs_sub_clamp_le f M hM x) as hf.
    rewrite Rabs_minus_sym in hf.
    change (Rabs (a - ca) ≤ tail_fun u M x) in hu. change (Rabs (cb - b) ≤ tail_fun f M x) in hf.
    pose proof (Rabs_triang (a - ca) ((ca - cb) + (cb - b))) as t1.
    pose proof (Rabs_triang (ca - cb) (cb - b)) as t2.
    assert (e : a - ca + (ca - cb + (cb - b)) = a - b) by cring_paths. rewrite e in t1. linarith.
  Qed.

  (** * 2. The limit is integrable *)

  Section Limit.

    Context (u : nat -> X -> R) `{!IsUniformlyIntegrable mu u} (f : X -> R) `{!IsMeasurableMap f}
      (c : ae mu (fun x => Un_cv (fun n => u n x) (f x))).

    Theorem integrable_unif_limit : IsIntegrable mu f.
    Proof.
      pose proof (unif_integrable_l1_bound mu hfin u) as t. strip_truncations. destruct t as [K hK].
      split; [exact _ |]. refine (finite_le _ _ _ (of_real_ne_infty K)).
      refine (transitivity (lintegral_ae_le mu _ (fun x => liminf_e (fun n => of_real (Rabs (u n x)))) _) _).
      - refine (ae_mono mu _ _ _ c). intros x cx. exact (of_real_le_liminf_cv _ _ (cv_cvabs _ _ cx)).
      - refine (transitivity (fatou mu (fun n x => of_real (Rabs (u n x))) (fun n => _)) _).
        unfold liminf_e. apply sup_seq_le. intros N. refine (transitivity (inf_e_le _ O) _).
        rewrite (lintegral_integral mu _ (fun x => Rabs_pos _)). exact (of_real_le _ _ (hK _)).
    Qed.

    #[local] Existing Instance integrable_unif_limit.

    (** * 3. Convergence in [L¹] *)

    (** The distance between [u n] and [f] clamped to [[-M, M]]. *)
    Definition clamp_gap (M : R) (n : nat) (x : X) : R
      := Rabs (clamp (- M) M (u n x) - clamp (- M) M (f x)).

    Example clamp_gap_at (M : R) (n : nat) (x : X)
      : clamp_gap M n x = Rabs (clamp (- M) M (u n x) - clamp (- M) M (f x)) := idpath.

    Global Instance measurable_clamp_gap (M : R) (n : nat) : IsMeasurableMap (clamp_gap M n).
    Proof. unfold clamp_gap, clamp. exact _. Qed.

    Lemma clamp_gap_bound (M : R) (hM : 0 ≤ M) (n : nat) (x : X)
      : Rabs (clamp_gap M n x) ≤ M + M.
    Proof.
      unfold clamp_gap. rewrite Rabs_Rabsolu.
      pose proof (Rabs_triang (clamp (- M) M (u n x)) (- clamp (- M) M (f x))) as t.
      rewrite Rabs_Ropp in t. pose proof (clamp_abs M (u n x) hM).
      pose proof (clamp_abs M (f x) hM). linarith.
    Qed.

    Global Instance integrable_clamp_gap (M : R) (hM : 0 ≤ M) (n : nat)
      : IsIntegrable mu (clamp_gap M n)
      := integrable_bounded_finite mu hfin _ (M + M) (clamp_gap_bound M hM n).

    Lemma integral_clamp_gap_cv (M : R) (hM : 0 ≤ M)
      : Un_cv (fun n => integral mu (clamp_gap M n)) 0.
    Proof.
      set (N := ae_null c).
      pose proof (measurable_rind (complement N) (measurable_compl _ (ae_measurable c))) as mr.
      set (v n x := rind (complement N) x * clamp_gap M n x).
      assert (cv : forall x, Un_cv (fun n => v n x) 0).
      { intros x. unfold v. destruct (LEM (N x) _) as [w | w].
        - rewrite (rind_out (complement N) x (fun h => h w)).
          refine (Un_cv_ext (fun _ => 0) _ _ (fun n => _) (Un_cv_const 0)). cring_paths.
        - rewrite (rind_in (complement N) x w). intros eps he.
          pose proof (ae_holds c x w eps he) as t. strip_truncations. destruct t as [K t].
          refine (tr (K; fun n hn => _)). pose proof (t n hn) as d.
          pose proof (clamp_dist (- M) M (u n x) (f x)) as d'. unfold Rdist, clamp_gap in *.
          assert (e : 1 * Rabs (clamp (- M) M (u n x) - clamp (- M) M (f x)) - 0
                      = Rabs (clamp (- M) M (u n x) - clamp (- M) M (f x))) by cring_paths.
          rewrite e, Rabs_Rabsolu. exact (Rle_lt_trans _ _ _ d' d). }
      assert (hb : forall n x, Rabs (v n x) ≤ M + M).
      { intros n x. unfold v. rewrite Rabs_mult, (Rabs_pos_eq _ (rind_nonneg _ x)).
        pose proof (clamp_gap_bound M hM n x).
        pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos (clamp_gap M n x)) (rind_le_one (complement N) x)).
        linarith. }
      assert (hM2 : 0 ≤ M + M) by linarith.
      pose proof (integrable_bounded_finite mu hfin (fun _ => M + M) (M + M)
                    (fun _ => Rle_of_eq _ _ (Rabs_pos_eq (M + M) hM2))) as ig.
      pose proof (dominated_convergence mu v (fun n => _) (fun _ => 0) cv (fun _ => M + M)
                    (fun n x => hb n x)) as d.
      rewrite (integral_zero mu) in d. refine (Un_cv_ext _ _ _ (fun n => _) d).
      refine (integral_ae_eq mu _ _ (Build_ae mu N (ae_measurable c) (ae_zero c) (fun x w => _))).
      unfold v. rewrite (rind_in (complement N) x w). cring_paths.
    Qed.

    (** Durrett's Theorem 4.6.3, (i) ⇒ (ii). *)
    Theorem unif_integrable_l1_cv : Un_cv (fun n => integral mu (fun x => Rabs (u n x - f x))) 0.
    Proof.
      intros eps he. assert (e3 : 0 < eps / 3) by linarith.
      pose proof (unif_tail_nonneg mu u (eps / 3) e3) as t1. strip_truncations.
      destruct t1 as [M1 [h1 t1]].
      pose proof (tail_int_single mu f (eps / 3) e3) as t2. strip_truncations.
      destruct t2 as [M2 [h2 t2]].
      set (M := Rmax M1 M2). assert (hM : 0 ≤ M) by exact (Rle_trans _ _ _ h1 (Rmax_l _ _)).
      pose proof (integral_clamp_gap_cv M hM (eps / 3) e3) as t. strip_truncations.
      destruct t as [N t]. refine (tr (N; fun n hn => _)). pose proof (t n hn) as d.
      unfold Rdist in *.
      pose proof (tail_int_mono mu (u n) M1 M (Rmax_l _ _)).
      pose proof (tail_int_mono mu f M2 M (Rmax_r _ _)). pose proof (t1 n).
      pose proof (integral_nonneg mu _ (fun x => Rabs_pos (u n x - f x))) as p.
      pose proof (integral_nonneg mu (clamp_gap M n) (fun x => Rabs_pos _)) as p'.
      assert (e : forall y : R, y - 0 = y) by (intros y; cring_paths).
      rewrite e in *. rewrite (Rabs_pos_eq _ p). rewrite (Rabs_pos_eq _ p') in d.
      pose proof (integrable_clamp_gap M hM n).
      pose proof (integral_mono mu (fun x => Rabs (u n x - f x))
                    (fun x => (clamp_gap M n x + tail_fun (u n) M x) + tail_fun f M x)
                    (abs_sub_le_clamp (u n) f M hM)) as m.
      rewrite (integral_plus mu _ _), (integral_plus mu _ _) in m.
      unfold tail_int in *. linarith.
    Qed.

  End Limit.

End UniformL1.

(** * 4. Martingales *)

Section Martingales.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (hfin : forall U, mu U <> infty)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.

  (** Durrett's Theorem 4.6.4, (i) ⇒ (ii): a uniformly integrable
      submartingale converges almost everywhere and in [L¹], here with
      the [L¹] bound [K] given. *)
  Theorem unif_submartingale_cv (Y : nat -> X -> R) `{!IsSubMartingale mu F Y}
    `{!IsUniformlyIntegrable mu Y} (K : R) (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K)
    : {L : X -> R & (IsIntegrable mu L * ae mu (fun x => Un_cv (fun n => Y n x) (L x))
                     * Un_cv (fun n => integral mu (fun x => Rabs (Y n x - L x))) 0)%type}.
  Proof.
    destruct (martingale_convergence mu hfin F Y K hK) as [L [iL c]].
    exact (L; (iL, c, unif_integrable_l1_cv mu (hfin ⊤) Y L c)).
  Qed.

  (** Theorem 4.6.4 as Durrett states it, the limit had merely. *)
  Corollary unif_submartingale_cv_merely (Y : nat -> X -> R) `{!IsSubMartingale mu F Y}
    `{!IsUniformlyIntegrable mu Y}
    : merely {L : X -> R & (IsIntegrable mu L * ae mu (fun x => Un_cv (fun n => Y n x) (L x))
                            * Un_cv (fun n => integral mu (fun x => Rabs (Y n x - L x))) 0)%type}.
  Proof.
    pose proof (unif_integrable_l1_bound mu (hfin ⊤) Y) as t. strip_truncations.
    destruct t as [K hK]. exact (tr (unif_submartingale_cv Y K hK)).
  Qed.

  (** Durrett's Lemma 4.6.6: a martingale converging in [L¹] to [L] has
      the integrals of [L] over the sets of [F n], so [Y n = E(L | F n)]. *)
  Theorem martingale_l1_limit_sets (Y : nat -> X -> R) `{!IsMartingale mu F Y}
    (L : X -> R) `{!IsIntegrable mu L}
    (c : Un_cv (fun n => integral mu (fun x => Rabs (Y n x - L x))) 0)
    (n : nat) (A : X -> HProp) (a : F n A)
    : sint mu A (Y n) = sint mu A L.
  Proof.
    pose proof (set_integral_cv mu Y L c A (filtration_sub n A a)) as s.
    refine (UL_sequence _ _ _ _ s). intros eps he. refine (tr (n; fun m hm => _)). unfold Rdist.
    change (integral mu (fun x => Y m x * rind A x)) with (sint mu A (Y m)).
    rewrite (martingale_eq mu F Y n m hm A a).
    assert (e : sint mu A (Y n) - sint mu A (Y n) = 0) by cring_paths. rewrite e, Rabs_R0. exact he.
  Qed.

  (** Durrett's Theorem 4.6.7, (i) ⇒ (ii) and (iv): a uniformly
      integrable martingale converges almost everywhere and in [L¹] to an
      [L] with [Y n = E(L | F n)]. *)
  Theorem unif_martingale_closed (Y : nat -> X -> R) `{!IsMartingale mu F Y}
    `{!IsUniformlyIntegrable mu Y} (K : R) (hK : forall n, integral mu (fun x => Rabs (Y n x)) ≤ K)
    : {L : X -> R & (IsIntegrable mu L * ae mu (fun x => Un_cv (fun n => Y n x) (L x))
                     * Un_cv (fun n => integral mu (fun x => Rabs (Y n x - L x))) 0
                     * forall n A, F n A -> sint mu A (Y n) = sint mu A L)%type}.
  Proof.
    destruct (unif_submartingale_cv Y K hK) as [L [[iL c] l]].
    exact (L; (iL, c, l, martingale_l1_limit_sets Y L l)).
  Qed.

  (** Theorem 4.6.7, (iv) ⇒ (i), by Theorem 4.6.1: a process with
      [Y n = E(L | F n)] for an integrable [L] is uniformly integrable. *)
  Theorem isuniformlyintegrable_martingale_closed (Y : nat -> X -> R) `{!IsProcess mu F Y}
    (L : X -> R) `{!IsIntegrable mu L} (h : forall n A, F n A -> sint mu A (Y n) = sint mu A L)
    : IsUniformlyIntegrable mu Y.
  Proof.
    exact (isuniformlyintegrable_cond_exp mu L F (filtration_sigma (F := F)) Y
             (process_adapted mu F) (process_integrable mu F) h).
  Qed.

End Martingales.

(** * 5. Examples *)

Section Examples.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (hfin : mu ⊤ <> infty).

  (** A constant sequence converges in [L¹] to its value. *)
  Example l1_cv_const (f : X -> R) `{!IsIntegrable mu f}
    : Un_cv (fun n => integral mu (fun x => Rabs (f x - f x))) 0
    := unif_integrable_l1_cv mu hfin (fun _ => f) f (ae_of_all mu _ (fun x => Un_cv_const (f x))).

  (** The functions [f / (n + 1)] converge to [0] in [L¹]. *)
  Example l1_cv_shrink (f : X -> R) `{!IsIntegrable mu f}
    : Un_cv (fun n => integral mu (fun x => Rabs (/ INR (S n) * f x - 0))) 0.
  Proof.
    assert (hc : forall n, Rabs (/ INR (S n)) ≤ 1).
    { intros n. pose proof (INR_S_pos n) as p.
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rinv_pos _ p))).
      assert (q : 1 ≤ INR (S n)) by (pose proof (INR_nonneg n); cbn; linarith).
      pose proof (Rinv_le_contravar 1 (INR (S n)) Rlt_0_1 q) as r.
      assert (e : / (1 : R) = 1) by (pose proof Rlt_0_1; cfield_lra). rewrite e in r. exact r. }
    pose proof (isuniformlyintegrable_scaled mu f (fun n => / INR (S n)) hc).
    refine (unif_integrable_l1_cv mu hfin _ (fun _ => 0) (ae_of_all mu _ (fun x => _))).
    pose proof (CV_scal (f x) _ _ Un_cv_inv_INR) as c.
    refine (Un_cv_ext _ _ _ (fun n => _) (transport (Un_cv _) _ c)); cring_paths.
  Qed.

End Examples.

End Classical.
