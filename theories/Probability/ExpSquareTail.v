(** A squared-exponential moment from a Gaussian tail: if [Y] takes
    values in [[0, 1]] and [P(Y ≥ ε) ≤ e^{-2 m ε²}] for every [ε ≥ 0],
    then [E e^{2 (m - 1) Y²} ≤ m]. More generally, for [Z] in [[0, 1]]
    with [P(Z ≥ u) ≤ e^{-(a + 2) u}] and [a ≥ 0], [E e^{a Z} ≤ 1 + a/2].

    Original. The statement is Shalev-Shwartz and Ben-David,
    *Understanding Machine Learning* (2014), authors' online copy,
    Exercise 31.1 (section 31.3, Exercise 1), p. 417, with [Y ≥ 0] and
    [Y ≤ 1] added: the exercise as stated fails for variables with large
    negative values (see the PAC-Bayes hint), and for [Y ≥ 0] the bound
    holds without [Y ≤ 1], the map's row (b2). The exercise gives no
    route; the usual one is the layer-cake
    formula [E φ(Y) = φ(0) + ∫₀¹ φ'(t) P(Y > t) dt]. This file uses a
    discrete layer cake instead, which needs no product measure: on the
    grid [u_k = k / K], [e^{a Z} ≤ 1 + Σ_{k<K} (e^{a u_{k+1}} - e^{a u_k}) 1{Z ≥ u_k}]
    pointwise ([layer_grid]); the tail turns the expected sum into the
    geometric sum [(e^{a/K} - 1) Σ_{k<K} e^{-2k/K}], which is at most
    [a/2] once [K ≥ 16 (a + 2)], by [1 + x ≤ e^x] alone.

    Contents:
    1. The geometric sum
    2. The discrete layer cake
    3. The moment bounds

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Sqrt AbelSummation.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation MarkovIntegral
  SubGaussian VarianceSum.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** [2 ≠ 0], the side condition [cfield_paths] leaves for halves. *)
Local Ltac two_nonzero := apply Rlt_neq; exact (Rplus_lt_0_compat _ _ Rlt_0_1 Rlt_0_1).

(** * 1. The geometric sum *)

(** [(1 - e^{-y}) Σ_{k<K} e^{-k y} = 1 - e^{-K y}]. *)
Lemma exp_geometric `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) (K : nat)
  : (1 - exp (- y)) * sum_range (fun k => exp (- (INR k * y))) K = 1 - exp (- (INR K * y)).
Proof.
  rewrite sum_range_mult_l.
  transitivity (sum_range (fun k => exp (- (INR k * y)) + - exp (- (INR (S k) * y))) K).
  - apply fold_range_ext. intros k _.
    assert (e : - (INR (S k) * y) = - (INR k * y) + - y)
      by (change (INR (S k)) with (1 + INR k); cring_paths).
    rewrite e, exp_plus. cring_paths.
  - rewrite (sum_range_telescope (fun k => exp (- (INR k * y))) K).
    assert (e : - (INR 0 * y) = 0) by (change (INR 0) with 0; cring_paths).
    rewrite e, exp_0. reflexivity.
Qed.

(** [e^2 ≤ 16], from [e^{1/2} ≤ 2], which is [1 - 1/2 ≤ e^{-1/2}]. *)
Lemma exp_two_le `{lem : ExcludedMiddle} `{ua : Univalence} : exp 2 ≤ 16.
Proof.
  assert (h2 : exp (/ 2) ≤ 2).
  { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (/ 2)))
                  (exp_ineq1_le (- (/ 2)))) as h.
    rewrite (exp_mult_opp (/ 2)) in h.
    assert (e : exp (/ 2) * (1 + - (/ 2)) = exp (/ 2) / 2) by (cfield_paths; two_nonzero).
    rewrite e in h. linarith. }
  assert (h0 : 0 ≤ exp (/ 2)) by exact (Rlt_le_incl _ _ (exp_pos _)).
  assert (h1 : exp 1 ≤ 4).
  { assert (e : 1 = / 2 + / 2) by (cfield_paths; two_nonzero).
    rewrite e, exp_plus.
    refine (Rle_trans _ (2 * 2) _ (mult_le_both _ _ _ _ h0 h0 h2 h2) _). linarith. }
  rewrite exp_plus.
  assert (h4 : 0 ≤ exp 1) by exact (Rlt_le_incl _ _ (exp_pos _)).
  refine (Rle_trans _ (4 * 4) _ (mult_le_both _ _ _ _ h4 h4 h1 h1) _). linarith.
Qed.

(** The grid's geometric sum is at most [a/2]: for [d = 1/K] with
    [(a + 2) d ≤ 1/16],
    [(e^{a d} - 1) (1 - e^{-2}) ≤ (a/2) (1 - e^{-2d})]. *)
Lemma grid_ratio `{lem : ExcludedMiddle} `{ua : Univalence}
    (a d : R) (ha : 0 ≤ a) (hd : 0 < d) (hs : (a + 2) * d ≤ / 16)
  : (exp (a * d) - 1) * (1 - exp (- 2)) ≤ a / 2 * (1 - exp (- (2 * d))).
Proof.
  set (x := a * d). set (E := exp x). set (D := exp (- (2 * d))).
  assert (hx : 0 ≤ x) by exact (Rmult_le_pos _ _ ha (Rlt_le_incl _ _ hd)).
  assert (hE1 : 1 ≤ E) by (pose proof (exp_ineq1_le x); unfold E; linarith).
  (* [e^x (1 - x) ≤ 1], [e^{-2d} (1 + 2d) ≤ 1] and [1 - e^{-2} ≤ 15/16]. *)
  assert (F1 : E * (1 - x) ≤ 1).
  { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos x)) (exp_ineq1_le (- x))) as h.
    rewrite (exp_mult_opp x) in h. exact h. }
  assert (F2 : D * (1 + 2 * d) ≤ 1).
  { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (- (2 * d))))
                  (exp_ineq1_le (2 * d))) as h.
    assert (e : exp (- (2 * d)) * exp (2 * d) = 1)
      by (transitivity (exp (2 * d) * exp (- (2 * d))); [cring_paths | exact (exp_mult_opp _)]).
    rewrite e in h. exact h. }
  assert (F3 : 1 - exp (- 2) ≤ 15 / 16).
  { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (- 2))) exp_two_le) as h.
    assert (e : exp (- 2) * exp 2 = 1)
      by (transitivity (exp 2 * exp (- 2)); [cring_paths | exact (exp_mult_opp _)]).
    rewrite e in h. linarith. }
  assert (hd2 : 0 < 1 + 2 * d) by linarith.
  assert (A : (E - 1) * (1 - exp (- 2)) ≤ (E - 1) * (15 / 16))
    by (apply Rmult_le_compat_l; linarith).
  (* Times [1 + 2d]: [(e^x - 1) (15/16) (1 + 2d) ≤ (e^x - 1)(1 - x) ≤ x
     ≤ (a/2) (1 - e^{-2d}) (1 + 2d)]. *)
  assert (B1 : (E - 1) * (15 / 16 * (1 + 2 * d)) ≤ (E - 1) * (1 - x)).
  { apply Rmult_le_compat_l; [linarith |].
    assert (e : (a + 2) * d = x + 2 * d) by (unfold x; cring_paths). rewrite e in hs. linarith. }
  assert (B2 : (E - 1) * (1 - x) ≤ x).
  { assert (e : (E - 1) * (1 - x) = E * (1 - x) - 1 + x) by cring_paths.
    rewrite e. clear - F1. linarith. }
  assert (B3 : a / 2 * (2 * d) ≤ a / 2 * ((1 - D) * (1 + 2 * d))).
  { apply Rmult_le_compat_l; [linarith |].
    assert (e : (1 - D) * (1 + 2 * d) = 1 + 2 * d - D * (1 + 2 * d)) by cring_paths.
    rewrite e. clear - F2. linarith. }
  assert (e3 : a / 2 * (2 * d) = x) by (unfold x; cfield_paths; two_nonzero).
  refine (Rle_trans _ _ _ A _). apply (Rmult_le_reg_r _ _ _ hd2).
  assert (e4 : (E - 1) * (15 / 16) * (1 + 2 * d) = (E - 1) * (15 / 16 * (1 + 2 * d)))
    by cring_paths.
  assert (e5 : a / 2 * (1 - D) * (1 + 2 * d) = a / 2 * ((1 - D) * (1 + 2 * d))) by cring_paths.
  rewrite e4, e5. rewrite e3 in B3. clear - B1 B2 B3. linarith.
Qed.

Section ExpTail.

  (** * 2. The discrete layer cake *)

  (** [Σ_{k<K} (e^{a (k+1) d} - e^{a k d}) 1{Z ≥ k d}]. *)
  Definition layer_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (a d : R) (Z : X -> R) (K : nat) (x : X) : R
    := sum_range (fun k => (exp (a * (INR (S k) * d)) - exp (a * (INR k * d)))
                           * rind (ge_event Z (INR k * d)) x) K.

  Example layer_sum_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (a d : R) (Z : X -> R) (x : X) : layer_sum a d Z 0 x = 0
    := idpath.

  Example layer_sum_one `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (a d : R) (Z : X -> R) (x : X)
    : layer_sum a d Z 1 x
      = 0 + (exp (a * (INR 1 * d)) - exp (a * (INR 0 * d))) * rind (ge_event Z (INR 0 * d)) x
    := idpath.

  (** Pointwise, [e^{a min(Z, K d)} ≤ 1 + layer_sum], in two halves. *)
  Lemma layer_grid `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (a d : R) (ha : 0 ≤ a) (hd : 0 ≤ d) (Z : X -> R) (K : nat) (x : X)
    : (Z x ≤ INR K * d -> exp (a * Z x) ≤ 1 + layer_sum a d Z K x)
      * (INR K * d ≤ Z x -> exp (a * (INR K * d)) ≤ 1 + layer_sum a d Z K x).
  Proof.
    induction K as [| K [IH1 IH2]].
    - change (INR 0) with 0. change (layer_sum a d Z 0 x) with 0.
      assert (e : 0 * d = 0) by cring_paths. rewrite e. split.
      + intros h. assert (e1 : 1 + 0 = exp 0) by (rewrite exp_0; cring_paths). rewrite e1.
        apply exp_le. assert (h2 : a * Z x ≤ a * 0) by exact (Rmult_le_compat_l _ _ _ ha h).
        assert (e2 : a * 0 = 0) by cring_paths. rewrite e2 in h2. exact h2.
      + intros _. assert (e1 : a * 0 = 0) by cring_paths. rewrite e1, exp_0. linarith.
    - change (layer_sum a d Z (S K) x)
        with (layer_sum a d Z K x + (exp (a * (INR (S K) * d)) - exp (a * (INR K * d)))
                                    * rind (ge_event Z (INR K * d)) x).
      assert (hK : INR K * d ≤ INR (S K) * d).
      { change (INR (S K)) with (1 + INR K).
        assert (e : (1 + INR K) * d = d + INR K * d) by cring_paths. rewrite e. linarith. }
      assert (hc : 0 ≤ exp (a * (INR (S K) * d)) - exp (a * (INR K * d))).
      { pose proof (exp_le _ _ (Rmult_le_compat_l _ _ _ ha hK)). linarith. }
      set (c := exp (a * (INR (S K) * d)) - exp (a * (INR K * d))) in *.
      set (S0 := layer_sum a d Z K x) in *.
      destruct (Rle_lt_dec (INR K * d) (Z x)) as [l | l].
      + (* Past the [K]-th point the new term is [c], and the sum telescopes. *)
        rewrite (rind_in (ge_event Z (INR K * d)) x l).
        assert (h := IH2 l). split.
        * intros h1. pose proof (exp_le _ _ (Rmult_le_compat_l _ _ _ ha h1)).
          unfold c in *. linarith.
        * intros _. unfold c in *. linarith.
      + assert (hn : ~ ge_event Z (INR K * d) x) by (intros q; exact (Rlt_not_le _ _ l q)).
        rewrite (rind_out _ x hn).
        assert (h := IH1 (Rlt_le_incl _ _ l)). split.
        * intros _. linarith.
        * intros h1. destruct (Rlt_not_le _ _ l (Rle_trans _ _ _ hK h1)).
  Qed.

  (** * 3. The moment bounds *)

  (** For [Z] in [[0, 1]] with [P(Z ≥ u) ≤ e^{-(a + 2) u}] and [a ≥ 0]:
      [E e^{a Z} ≤ 1 + a/2]. *)
  Theorem exp_tail_mgf `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (Z : X -> R) `{!IsMeasurableMap Z} (hZ : forall x, 0 ≤ Z x)
    (hZ1 : forall x, Z x ≤ 1) (a : R) (ha : 0 ≤ a)
    (ht : forall u, 0 ≤ u -> P (ge_event Z u) ≤ exp (- ((a + 2) * u)))
    : expectation P (fun x => exp (a * Z x)) ≤ 1 + a / 2.
  Proof.
    (* A grid of [K] steps of width [d = 1/K] with [(a + 2) d ≤ 1/16]. *)
    assert (ha2 : 0 < a + 2) by (pose proof Rlt_0_1; linarith).
    assert (he : 0 < / (16 * (a + 2))) by (apply Rinv_pos; linarith).
    pose proof (archimedes_inv _ he) as w. strip_truncations. destruct w as [N hN].
    set (K := S N). set (d := / INR K).
    assert (hK : 0 < INR K) by exact (INR_S_pos N).
    assert (hd : 0 < d) by exact (Rinv_pos _ hK).
    assert (hKd : INR K * d = 1) by (unfold d; cfield_paths; exact (Rlt_neq _ hK)).
    assert (hs : (a + 2) * d ≤ / 16).
    { pose proof (Rmult_lt_compat_l _ _ _ ha2 hN) as h.
      assert (e : (a + 2) * / (16 * (a + 2)) = / 16).
      { cfield_paths. pose proof (Rlt_neq _ ha2).
        repeat split; try assumption; apply Rlt_neq;
          repeat first [apply Rmult_lt_0_compat | apply Rplus_lt_0_compat];
          first [exact Rlt_0_1 | assumption]. }
      rewrite e in h. exact (Rlt_le_incl _ _ h). }
    pose proof (grid_ratio a d ha hd hs) as hr.
    set (c := fun k => exp (a * (INR (S k) * d)) - exp (a * (INR k * d))).
    assert (hc : forall k, 0 ≤ c k).
    { intros k. unfold c. assert (hk : INR k * d ≤ INR (S k) * d).
      { change (INR (S k)) with (1 + INR k).
        assert (e : (1 + INR k) * d = d + INR k * d) by cring_paths. rewrite e. linarith. }
      pose proof (exp_le _ _ (Rmult_le_compat_l _ _ _ ha hk)). linarith. }
    pose (h := fun k x => c k * rind (ge_event Z (INR k * d)) x).
    assert (ih : forall k, IsIntegrable (pmeasure P) (h k)).
    { intros k. pose proof (integrable_prind P _ (measurable_ge_event Z (INR k * d))).
      exact (integrable_scal (pmeasure P) (c k) (rind (ge_event Z (INR k * d)))). }
    assert (iL : IsIntegrable (pmeasure P) (fun x => layer_sum a d Z K x))
      by exact (integrable_sum_range P h ih K).
    assert (iF : IsIntegrable (pmeasure P) (fun x => exp (a * Z x))).
    { refine (integrable_bounded P _ (exp a) _). intros x.
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (exp_pos _))). apply exp_le.
      pose proof (Rmult_le_compat_l _ _ _ ha (hZ1 x)) as q.
      assert (e : a * 1 = a) by cring_paths. rewrite e in q. exact q. }
    assert (iG : IsIntegrable (pmeasure P) (fun x => 1 + layer_sum a d Z K x)) by exact _.
    (* The discrete layer cake, then its expectation. *)
    assert (hp : forall x, exp (a * Z x) ≤ 1 + layer_sum a d Z K x).
    { intros x. refine (fst (layer_grid a d ha (Rlt_le_incl _ _ hd) Z K x) _).
      rewrite hKd. exact (hZ1 x). }
    refine (Rle_trans _ _ _ (expectation_mono P _ _ hp) _).
    rewrite (expectation_plus P (fun _ => 1) (fun x => layer_sum a d Z K x)), expectation_const.
    2: exact _.
    assert (eL : expectation P (fun x => layer_sum a d Z K x)
                 = sum_range (fun k => c k * P (ge_event Z (INR k * d))) K).
    { change (expectation P (fun x => sum_range (fun k => h k x) K)
              = sum_range (fun k => c k * P (ge_event Z (INR k * d))) K).
      rewrite (expectation_sum_range P h ih K). apply fold_range_ext. intros k _.
      pose proof (measurable_rind _ (measurable_ge_event Z (INR k * d))).
      unfold h. rewrite (expectation_scal P (c k) (rind (ge_event Z (INR k * d)))).
      rewrite (expectation_rind P _ (measurable_ge_event Z (INR k * d))). reflexivity. }
    rewrite eL.
    (* The tail makes each term [(e^{a d} - 1) e^{-2 k d}]. *)
    set (g := fun k => exp (- (INR k * (2 * d)))).
    assert (hle : sum_range (fun k => c k * P (ge_event Z (INR k * d))) K
                  ≤ (exp (a * d) - 1) * sum_range g K).
    { rewrite sum_range_mult_l. apply sum_range_le. intros k _.
      assert (hk0 : 0 ≤ INR k * d) by exact (Rmult_le_pos _ _ (INR_nonneg k) (Rlt_le_incl _ _ hd)).
      refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (hc k) (ht _ hk0))
                (Rle_rewrite_r _ (Rle_refl _))).
      unfold c, g.
      assert (e1 : exp (a * (INR (S k) * d)) = exp (a * (INR k * d)) * exp (a * d)).
      { rewrite <- exp_plus. apply ap. change (INR (S k)) with (1 + INR k). cring_paths. }
      assert (e2 : exp (a * (INR k * d)) * exp (- ((a + 2) * (INR k * d)))
                   = exp (- (INR k * (2 * d)))).
      { rewrite <- exp_plus. apply ap. cring_paths. }
      rewrite e1, <- e2. cring_paths. }
    (* The geometric sum, and [grid_ratio]. *)
    assert (hD : exp (- (2 * d)) < 1).
    { assert (q : exp (- (2 * d)) < exp 0) by (apply exp_increasing; linarith).
      rewrite exp_0 in q. exact q. }
    pose proof (exp_geometric (2 * d) K) as hg.
    assert (e3 : - (INR K * (2 * d)) = - 2)
      by (transitivity (- (2 * (INR K * d))); [cring_paths | rewrite hKd; cring_paths]).
    rewrite e3 in hg.
    change (sum_range (fun k => exp (- (INR k * (2 * d)))) K) with (sum_range g K) in hg.
    rewrite <- hg in hr.
    assert (hq : (exp (a * d) - 1) * sum_range g K ≤ a / 2).
    { assert (hD0 : 0 < 1 - exp (- (2 * d))) by linarith. apply (Rmult_le_reg_r _ _ _ hD0).
      assert (e : (exp (a * d) - 1) * sum_range g K * (1 - exp (- (2 * d)))
                  = (exp (a * d) - 1) * ((1 - exp (- (2 * d))) * sum_range g K)) by cring_paths.
      rewrite e. exact hr. }
    clear - hle hq. linarith.
  Qed.

  (** Exercise 31.1 of Shalev-Shwartz and Ben-David, for [Y] in
      [[0, 1]]: a tail [P(Y ≥ ε) ≤ e^{-2 m ε²}] gives
      [E e^{2 (m - 1) Y²} ≤ m]. *)
  Theorem exp_square_tail `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (Y : X -> R) `{!IsMeasurableMap Y} (hY : forall x, 0 ≤ Y x)
    (hY1 : forall x, Y x ≤ 1) (m : nat) (hm : (1 < m)%nat)
    (ht : forall e, 0 ≤ e -> P (ge_event Y e) ≤ exp (- (2 * (INR m * (e * e)))))
    : expectation P (fun x => exp (2 * (INR m - 1) * (Y x * Y x))) ≤ INR m.
  Proof.
    set (Z := fun x => Y x * Y x).
    assert (mZ : IsMeasurableMap Z) by (unfold Z; exact _).
    assert (hZ : forall x, 0 ≤ Z x) by (intros x; exact (Rmult_le_pos _ _ (hY x) (hY x))).
    assert (hZ1 : forall x, Z x ≤ 1).
    { intros x.
      refine (Rle_trans _ (1 * 1) _ (mult_le_both _ _ _ _ (hY x) (hY x) (hY1 x) (hY1 x)) _).
      linarith. }
    assert (hm1 : 1 ≤ INR m)
      by (pose proof (INR_lt 1 m hm) as q; change (INR 1) with (1 + 0) in q; linarith).
    set (a := 2 * (INR m - 1)).
    assert (ha : 0 ≤ a) by (unfold a; linarith).
    (* [Y² ≥ u] implies [Y ≥ √u], whose tail is [e^{-2 m u}]. *)
    assert (ht' : forall u, 0 ≤ u -> P (ge_event Z u) ≤ exp (- ((a + 2) * u))).
    { intros u hu.
      assert (hsub : P (ge_event Z u) ≤ P (ge_event Y (sqrt u))).
      { rewrite <- (expectation_rind P _ (measurable_ge_event Z u)),
          <- (expectation_rind P _ (measurable_ge_event Y (sqrt u))).
        pose proof (integrable_prind P _ (measurable_ge_event Z u)).
        pose proof (integrable_prind P _ (measurable_ge_event Y (sqrt u))).
        refine (expectation_mono P _ _ _). intros x. apply rind_mono. intros q.
        change (sqrt u ≤ Y x). rewrite <- (sqrt_square (Y x) (hY x)).
        exact (sqrt_le_mono _ _ hu q). }
      refine (Rle_trans _ _ _ hsub
                (Rle_trans _ _ _ (ht _ (sqrt_pos u)) (Rle_rewrite_r _ (Rle_refl _)))).
      rewrite (sqrt_sqrt u hu). apply ap. unfold a. cring_paths. }
    refine (Rle_trans _ _ _ (exp_tail_mgf P Z hZ hZ1 a ha ht') (Rle_rewrite_l _ (Rle_refl _))).
    unfold a. cfield_paths. two_nonzero.
  Qed.

End ExpTail.
