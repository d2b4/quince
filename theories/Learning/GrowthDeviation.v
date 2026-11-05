(** Uniform convergence through the growth function, the end of the
    proof of Theorem 6.11 of Shalev-Shwartz and Ben-David. For a fixed
    sample, the signed gap [sup_i |Σ_k σ_k (ℓ_i(z (m + k)) - ℓ_i(z k))| / m]
    depends on [h_i] only through its labelling of the [2m] points, so
    the supremum over the countable class is a maximum over the realised
    labellings. When these number at most [T], Massart's inequality
    ([sign_max_abs]) bounds its average over the signs by
    [√(2 ln (2T) / m)] ([signed_growth]). With symmetrisation and the
    random signs of GhostSigns,
    [E sup_i |L_S(h_i) - L_D(h_i)| ≤ √(2 ln (2T) / m)]
    ([expected_dev_growth]), and Markov's inequality gives
    [P(sup_i |L_S(h_i) - L_D(h_i)| ≥ ε) ≤ √(2 ln (2T) / m) / ε]
    ([uc_growth]). Lemma 6.10 turns VC dimension [d] into
    [T = (2em/d)^d] ([uc_vcdim]). Outside the event
    [sup_i |L_S(h_i) - L_D(h_i)| ≥ ε/2], every empirical risk minimiser
    has risk within [ε] of every hypothesis ([erm_vcdim]): agnostic PAC
    learnability by ERM (Theorem 6.7, uniform convergence to 2).

    The constant is Massart's, not the book's: the book bounds the sign
    average by Hoeffding's inequality, the union bound and Lemma A.4,
    and gets [(4 + √(log τ_H(2m))) / √(2m)] (6.4). The class is indexed
    by [nat], as in Symmetrisation.

    Original; Shalev-Shwartz and Ben-David, *Understanding Machine
    Learning* (2014), authors' online copy, Theorem 6.11 (p. 75) and its
    proof (pp. 76-77), and Theorem 6.7 (pp. 72-73), for the statements.

    Contents:
    1. Labellings of the [2m] points
    2. The sign average for one sample
    3. The expected deviation and Markov's inequality
    4. Finite VC dimension and ERM

    Layer: Learning.
    Dependencies: GhostSigns, SymmetrisationGhost, SymmetrisationBlock,
    Symmetrisation, SignMassart, SignAverage, VcDimension, SauerPolynomial,
    FiniteAgnostic; Probability
    MarkovIntegral, FiniteLebesgue, Independence, IndependentSample, Expectation,
    FiniteSpace, LebesgueExpectation, ProbabilityMeasure; Analysis Exp,
    Ln, Sqrt, FiniteMax; Combinatorics PatternCount, FiniteTypes,
    FiniteClosure, FiniteSum, FiniteSumTypes, FiniteSumRing, ListSum;
    Measure SequenceSigma, MeasurableExtended, IntegrableFinite,
    ExtendedSup, ExtendedSeries, IntegralScaling, IndicatorReal,
    Integrable, MeasurableReal, Measure, MeasurableMap, Borel,
    SigmaGenerated, SigmaAlgebra; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, AbsTriangle, Archimedean, Pow; Numbers Linarith;
    Hierarchy Operations, Notations, HPropLattice, Subsets, RangeSum,
    FinSets, FinNat, Projective; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets RangeSum FinSets FinNat
  Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Archimedean Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteTypes FiniteClosure FiniteSum FiniteSumTypes
  FiniteSumRing PatternCount.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap Borel Measure
  MeasurableReal Integrable IndicatorReal ExtendedSeries IntegralScaling IntegrableFinite ExtendedSup
  MeasurableExtended SequenceSigma.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteSpace Expectation
  Independence IndependentSample FiniteLebesgue MarkovIntegral.
From Quince.Analysis Require Import Exp Ln Sqrt FiniteMax.
From Quince.Learning Require Import FiniteAgnostic SignAverage SignMassart Symmetrisation SymmetrisationGhost
  GhostSigns VcDimension SauerPolynomial.

Local Open Scope hierarchy_scope.

(** * 1. Labellings of the [2m] points *)

Section Labellings.

  Context `{Univalence} `{ExcludedMiddle} {Z : Type} (err : nat -> Z -> HProp).

  (** [h_i] as a map to [Bool]: [true] on its error set. *)
  Definition err_bool (i : nat) (w : Z) : Bool
    := match LEM (err i w) _ with inl _ => true | inr _ => false end.

  (** A label as a real number. *)
  Definition bval (b : Bool) : R := if b then 1 else 0.

  Example bval_true : bval true = 1 := idpath.

  Lemma loss01_bval (i : nat) (w : Z) : loss01 err i w = bval (err_bool i w).
  Proof. unfold loss01, rind, err_bool. destruct (LEM (err i w) _); reflexivity. Qed.

  (** The first [2m] points of the sample [y]. *)
  Definition points (m : nat) (y : nat -> Z) : Fin (m + m) -> Z := fun j => y (fin_to_nat j).

  (** The labelling of those points by [h_i]. *)
  Definition labelling (m : nat) (y : nat -> Z) (i : nat) : Fin (m + m) -> Bool
    := fun j => err_bool i (points m y j).

  (** The labellings the class realises on them, decided. *)
  Definition realised_on (m : nat) (y : nat -> Z) (u : Fin (m + m) -> Bool) : Bool
    := match LEM (realised err_bool (points m y) u) _ with inl _ => true | inr _ => false end.

  (** The vector [ℓ(z k) - ℓ(z (m + k))], [k < m], of a labelling. *)
  Definition gap_vec (m : nat) (u : Fin (m + m) -> Bool) (j : Fin m) : R
    := bval (sign_seq u (fin_to_nat j)) - bval (sign_seq u (m + fin_to_nat j)%nat).

  (** Every realised set of labellings of [n] points has at most [T]
      members: the growth function bounded by a real number. *)
  Definition GrowthBound (n : nat) (T : R) : Type
    := forall (c : Fin n -> Z) (A : (Fin n -> Bool) -> Bool),
       (forall u, A u = true -> realised err_bool c u) -> INR (npatterns n A) ≤ T.

  Example points_def (m : nat) (y : nat -> Z) (j : Fin (m + m)) : points m y j = y (fin_to_nat j)
    := idpath.

  Example labelling_def (m : nat) (y : nat -> Z) (i : nat) (j : Fin (m + m))
    : labelling m y i j = err_bool i (y (fin_to_nat j))
    := idpath.

  (** With every point labelled [true], the gap vector is [1 - 1]. *)
  Example gap_vec_true : gap_vec 1 (fun _ => true) (inr tt) = 1 - 1 := idpath.

  (** Any bound at least [2^n] bounds the growth on [n] points. *)
  Example growth_bound_all `{Funext} (n : nat) (T : R) (hT : INR (npatterns n (fun _ => true)) ≤ T)
    : GrowthBound n T.
  Proof.
    intros c A hA. refine (Rle_trans _ _ _ (INR_le _ _ _) hT).
    exact (npatterns_le n A _ (fun u _ => idpath)).
  Qed.

  (** A sign vector read at a natural number below its length. *)
  Lemma sign_seq_lt {n : nat} (u : Fin n -> Bool) (k : nat) (l : (k < n)%nat)
    : sign_seq u k = u (finnat_to_fin (k; l)).
  Proof.
    unfold sign_seq. destruct (dec (k < n)%nat) as [l' | nl]; [| elim (nl l)].
    apply ap, ap. apply path_sigma_hprop. reflexivity.
  Qed.

  Lemma fin_to_nat_finnat {n : nat} (u : FinNat n) : fin_to_nat (finnat_to_fin u) = u.1.
  Proof. exact (ap pr1 (path_finnat_to_fin_to_finnat u)). Qed.

  Lemma labelling_at (m : nat) (y : nat -> Z) (i k : nat) (l : (k < m + m)%nat)
    : sign_seq (labelling m y i) k = err_bool i (y k).
  Proof. rewrite (sign_seq_lt _ k l). unfold labelling, points. rewrite fin_to_nat_finnat. reflexivity. Qed.

  (** The gap vector of [h_i]'s labelling is that of its losses. *)
  Lemma gap_vec_labelling (m : nat) (y : nat -> Z) (i : nat) (j : Fin m)
    : gap_vec m (labelling m y i) j
      = loss01 err i (y (fin_to_nat j)) - loss01 err i (y (m + fin_to_nat j)%nat).
  Proof.
    pose proof (is_bounded_fin_to_nat j) as hj. unfold gap_vec.
    rewrite (labelling_at m y i (fin_to_nat j)), (labelling_at m y i (m + fin_to_nat j)%nat), !loss01_bval;
      [reflexivity | exact _ | exact _].
  Qed.

  Lemma bval_unit (b : Bool) : (0 ≤ bval b) * (bval b ≤ 1).
  Proof.
    destruct b; cbn; split; first [exact Rlt_0_1 | exact (Rle_refl _) | exact (Rlt_le_incl _ _ Rlt_0_1)].
  Qed.

  Lemma gap_vec_unit (m : nat) (u : Fin (m + m) -> Bool) (j : Fin m) : Rabs (gap_vec m u j) ≤ 1.
  Proof.
    unfold gap_vec. destruct (bval_unit (sign_seq u (fin_to_nat j))) as [a0 a1].
    destruct (bval_unit (sign_seq u (m + fin_to_nat j)%nat)) as [b0 b1]. apply Rabs_le; linarith.
  Qed.

  Lemma labelling_realised (m : nat) (y : nat -> Z) (i : nat) : realised_on m y (labelling m y i) = true.
  Proof. unfold realised_on. destruct (LEM _ _) as [_ | n]; [reflexivity |]. elim (n (tr (i; fun j => idpath))). Qed.

  Lemma realised_on_true (m : nat) (y : nat -> Z) (u : Fin (m + m) -> Bool) (h : realised_on m y u = true)
    : realised err_bool (points m y) u.
  Proof. unfold realised_on in h. destruct (LEM _ _) as [r | _]; [exact r | elim (false_ne_true h)]. Qed.

End Labellings.

(** An inhabited finite type has positive cardinality. *)
Lemma fcard_pos_of {I : Type} `{Finite I} (x : I) : (0 < fcard I)%nat.
Proof.
  pose proof (merely_equiv_fin I) as en. strip_truncations. revert en. generalize (fcard I).
  intros n en. destruct n as [| n]; [elim (en x) | exact _].
Qed.

(** * 2. The sign average for one sample *)

Lemma sqrt_over (a L : R) (ha : 0 < a) (hL : 0 ≤ L) : / a * sqrt (2 * a * L) = sqrt (2 * L / a).
Proof.
  assert (hq : 0 ≤ 2 * L / a)
    by exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) hL) (Rlt_le_incl _ _ (Rinv_pos _ ha))).
  set (q := sqrt (2 * L / a)).
  assert (e : sqrt (2 * a * L) = a * q).
  { apply sqrt_unique; [exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ ha) (sqrt_pos _)) |].
    transitivity (a * a * (q * q)); [ring_paths |]. unfold q. rewrite (sqrt_sqrt _ hq).
    field_paths. exact (Rlt_Req_neq' _ ha). }
  rewrite e. field_paths. exact (Rlt_Req_neq' _ ha).
Qed.

Section Sample.

  Context `{Univalence} `{ExcludedMiddle} {Z : Type} (err : nat -> Z -> HProp).

  (** For one sample [y], the signed gap averaged over the signs is at
      most [√(2 ln (2T) / m)] when the class realises at most [T]
      labellings of [y 0, ..., y (2m - 1)]: the signed vectors are the
      [gap_vec] of those labellings, and Massart's inequality bounds
      their maximum. *)
  Theorem signed_growth (m : nat) (hm : (0 < m)%nat) (y : nat -> Z) (T : R)
    (hT : GrowthBound err (m + m) T)
    : expect (sign_space m) (fun t => seq_signed (loss01 err) Rabs m t y) ≤ sqrt (2 * ln (2 * T) / INR m).
  Proof.
    set (A := realised_on err m y).
    set (I := {u : Fin (m + m) -> Bool & A u = true}).
    set (a := fun u : I => gap_vec m u.1).
    set (M := fun t : Fin m -> Bool => fmax (fun u : I => Rabs (signed_sum t (a u)))).
    assert (hI : (0 < fcard I)%nat)
      by exact (fcard_pos_of (labelling err m y 0; labelling_realised err m y 0)).
    assert (hm' : 0 < INR m) by (destruct m; [elim (not_lt_zero_r _ hm) | exact (INR_S_pos _)]).
    pose proof (Rlt_le_incl _ _ (Rinv_pos _ hm')) as hinv.
    (* The supremum over the class is at most the maximum over the labellings. *)
    assert (h1 : forall t, seq_signed (loss01 err) Rabs m t y ≤ / INR m * M t).
    { intros t. unfold seq_signed. refine (to_real_sup_le _ _ (Rmult_le_pos _ _ hinv (fmax_nonneg _)) _).
      intros i.
      assert (e : (fun j => loss01 err i (y (fin_to_nat j)) - loss01 err i (y (m + fin_to_nat j)%nat))
                  = a (labelling err m y i; labelling_realised err m y i)).
      { apply path_forall. intros j. exact (gap_vec_labelling err m y i j)^. }
      rewrite e, Rabs_mult, (Rabs_pos_eq (/ INR m) hinv), (Rmult_comm (/ INR m)).
      exact (Rmult_le_compat_r _ _ _ hinv (fmax_ge (fun u : I => Rabs (signed_sum t (a u))) _)). }
    refine (Rle_trans _ _ _ (expect_le (sign_space m) _ (fun t => / INR m * M t) h1) _).
    rewrite (expect_scal (sign_space m) (/ INR m) (M : random_variable (sign_space m))).
    pose proof (sign_max_abs m a 1 hI (fun u j => gap_vec_unit m u.1 j)) as hM.
    (* The two instances of [Finite I] give one cardinality. *)
    assert (hc : INR (fcard I) ≤ T).
    { pose proof (hT (points m y) A (realised_on_true err m y)) as h.
      exact (transport (fun n => INR n ≤ T) (npatterns_fcard (m + m) A @ fcard_equiv' equiv_idmap) h). }
    assert (hc0 : 0 < 2 * INR (fcard I)).
    { refine (Rmult_lt_0_compat _ _ Rlt_0_2 _). revert hI. generalize (fcard I). intros n hn.
      destruct n; [elim (not_lt_zero_r _ hn) | exact (INR_S_pos _)]. }
    assert (hL0 : 0 ≤ ln (2 * INR (fcard I))).
    { rewrite <- ln_1. apply ln_le; [exact Rlt_0_1 |]. pose proof (INR_le 1 _ hI) as h. cbn in h. linarith. }
    assert (hL : ln (2 * INR (fcard I)) ≤ ln (2 * T)) by (apply ln_le; [exact hc0 | linarith]).
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ hinv hM) _).
    rewrite Rmult_1_l, (sqrt_over (INR m) _ hm' hL0).
    apply sqrt_le_mono.
    - exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) hL0) hinv).
    - refine (Rmult_le_compat_r _ _ _ hinv _). exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ Rlt_0_2) hL).
  Qed.

  (** Lemma 6.10 as a real bound: VC dimension [0 < d <= n] bounds the
      growth on [n] points by [(en/d)^d]. *)
  Lemma growth_bound_of_vcdim (d : nat) (hv : VCdimLe (err_bool err) d) (n : nat) (hd : (0 < d)%nat)
    (hdn : (d <= n)%nat)
    : GrowthBound err n (pow (exp 1 * INR n / INR d) d).
  Proof. intros c A hA. exact (growth_of_vcdim_pow (err_bool err) d hv n hd hdn c A hA). Qed.

  (** A bound on the growth function in [nat] is a real one. *)
  Lemma growth_bound_of_le (n t : nat) (hg : GrowthLe (err_bool err) n t) : GrowthBound err n (INR t).
  Proof. intros c A hA. exact (INR_le _ _ (hg c A hA)). Qed.

End Sample.

(** * 3. The expected deviation and Markov's inequality *)

Section Deviation.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X Z : Type} `{IsSigmaAlgebra X}
    `{IsSigmaAlgebra Z} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (z : nat -> X -> Z) (mz : forall k, IsMeasurableMap (z k))
    (hi : IndependentSeq P z) (hl : IdenticalLaws P z)
    (err : nat -> Z -> HProp) (merr : forall i, is_measurable (err i)).

  Local Notation mu := (pmeasure P).
  #[local] Instance ismeasure_dev : IsMeasure mu := @ismeasure_pmeasure X _ _ P _.

  Local Notation risk01 := (risk P z (loss01 err)).
  Local Notation emp01 := (emp_risk z (loss01 err)).

  (** The ghost gap of Theorem 6.11 reads the gaps through [|·|]. *)
  Let mabs : @IsMeasurableMap R R measurable_R measurable_R Rabs
    := @measurable_real_abs _ _ R measurable_R issigmaalgebra_R idmap _.

  Let abs_unit (a : R) (h : Rabs a ≤ 1) : (0 ≤ Rabs a) * (Rabs a ≤ 1) := (Rabs_pos a, h).

  Section Size.

    Context (m : nat) (hm : (0 < m)%nat).

    Lemma unif_term_le (i : nat) (x : X) : Rabs (emp01 i m x - risk01 i) ≤ unif_dev P z (loss01 err) m x.
    Proof.
      refine (to_real_sup_ub (fun i => Rabs (emp01 i m x - risk01 i)) 1 (fun i => Rabs_pos _) _ i).
      intros k. destruct (emp_unit z (loss01 err) (loss01_unit err) m hm k x) as [a0 a1].
      destruct (risk_unit P z mz (loss01 err) (measurable_loss01 err merr) (loss01_unit err) k) as [b0 b1]. apply Rabs_le; linarith.
    Qed.

    Lemma unif_dev_unit (x : X) : (0 ≤ unif_dev P z (loss01 err) m x) * (unif_dev P z (loss01 err) m x ≤ 1).
    Proof.
      split; [exact (to_real_nonneg _) |]. refine (to_real_sup_le _ 1 (Rlt_le_incl _ _ Rlt_0_1) _).
      intros k. destruct (emp_unit z (loss01 err) (loss01_unit err) m hm k x) as [a0 a1].
      destruct (risk_unit P z mz (loss01 err) (measurable_loss01 err merr) (loss01_unit err) k) as [b0 b1]. apply Rabs_le; linarith.
    Qed.

    #[local] Instance integrable_unif_dev : IsIntegrable mu (unif_dev P z (loss01 err) m).
    Proof.
      refine (integrable_bounded P _ 1 _).
      2: { intros x. destruct (unif_dev_unit x) as [a0 a1]. rewrite (Rabs_pos_eq _ a0). exact a1. }
      exact (measurable_unif_dev P z mz (loss01 err) (measurable_loss01 err merr) m).
    Qed.

    (** (6.4) with Massart's constant:
        [E sup_i |L_S(h_i) - L_D(h_i)| ≤ √(2 ln (2T) / m)]. *)
    Theorem expected_dev_growth (T : R) (hT : GrowthBound err (m + m) T)
      : expectation P (unif_dev P z (loss01 err) m) ≤ sqrt (2 * ln (2 * T) / INR m).
    Proof.
      refine (Rle_trans _ _ _ (symmetrisation_ghost P z mz hi hl (loss01 err) (measurable_loss01 err merr)
                                 (loss01_unit err) m hm) _).
      change (expectation P (fun x => seq_gap (loss01 err) Rabs m (fun k => z k x)) ≤ sqrt (2 * ln (2 * T) / INR m)).
      rewrite (ghost_signed P z mz hi hl (loss01 err) (measurable_loss01 err merr) (loss01_unit err) Rabs mabs
                 abs_unit m hm).
      assert (hf : forall t : Fin m -> Bool, IsIntegrable mu (fun x => signed_dev z (loss01 err) Rabs m t x * sign_mass m)).
      { intros t. pose proof (measurable_signed_dev z mz (loss01 err) (measurable_loss01 err merr) Rabs mabs m hm t).
        refine (integrable_bounded P _ (sign_mass m) _). intros x. rewrite Rabs_mult.
        destruct (signed_dev_unit z (loss01 err) (loss01_unit err) Rabs abs_unit m hm t x) as [a0 a1].
        rewrite (Rabs_pos_eq _ (sign_mass_nonneg m)), (Rabs_pos_eq _ a0).
        refine (Rle_trans _ (1 * sign_mass m) _ (Rmult_le_compat_r _ _ _ (sign_mass_nonneg m) a1) _).
        rewrite Rmult_1_l. exact (Rle_refl _). }
      pose proof (integrable_fsum mu (fun t x => signed_dev z (loss01 err) Rabs m t x * sign_mass m) hf).
      rewrite <- (expectation_const P (sqrt (2 * ln (2 * T) / INR m))).
      refine (expectation_mono P _ _ _). intros x. exact (signed_growth err m hm (fun k => z k x) T hT).
    Qed.

    (** Theorem 6.11 with Massart's constant, in Markov's form:
        [P(sup_i |L_S(h_i) - L_D(h_i)| ≥ ε) ≤ √(2 ln (2T) / m) / ε]. *)
    Theorem uc_growth (T : R) (hT : GrowthBound err (m + m) T) (eps : R) (he : 0 < eps)
      : P (ge_event (unif_dev P z (loss01 err) m) eps) ≤ sqrt (2 * ln (2 * T) / INR m) / eps.
    Proof.
      pose proof (measurable_unif_dev P z mz (loss01 err) (measurable_loss01 err merr) m).
      pose proof (markov P (unif_dev P z (loss01 err) m) (fun x => fst (unif_dev_unit x)) _
                    (measurable_ge_event (unif_dev P z (loss01 err) m) eps) eps (fun x h => h)) as hk.
      pose proof (Rle_trans _ _ _ hk (expected_dev_growth T hT)) as h.
      apply (Rmult_le_reg_l eps); [exact he |].
      refine (Rle_trans _ _ _ h (Rle_rewrite_r _ (Rle_refl _))). field_paths. exact (Rlt_Req_neq' _ he).
    Qed.

    (** * 4. Finite VC dimension and ERM *)

    (** Outside an event of probability at most [√(2 ln (2T) / m) / (ε/2)],
        every empirical risk minimiser [h_j] has risk within [ε] of every
        [h_i] (Lemma 4.2 on an [ε/2]-representative sample). *)
    Theorem erm_growth (T : R) (hT : GrowthBound err (m + m) T) (eps : R) (he : 0 < eps)
      : {B : X -> HProp & prod (is_measurable B)
          (prod (P B ≤ sqrt (2 * ln (2 * T) / INR m) / (eps / 2))
            (forall (x : X) (j : nat), ~ B x -> (forall i, emp01 j m x ≤ emp01 i m x)
             -> forall i, risk01 j ≤ risk01 i + eps))}.
    Proof.
      assert (he2 : 0 < eps / 2) by exact (Rdiv_pos _ _ he Rlt_0_2).
      pose proof (measurable_unif_dev P z mz (loss01 err) (measurable_loss01 err merr) m).
      exists (ge_event (unif_dev P z (loss01 err) m) (eps / 2)).
      refine (measurable_ge_event _ _, (uc_growth T hT _ he2, _)).
      intros x j nb hmin i.
      assert (hlt : unif_dev P z (loss01 err) m x < eps / 2).
      { destruct (Rle_lt_dec (eps / 2) (unif_dev P z (loss01 err) m x)) as [l | l]; [elim (nb l) | exact l]. }
      refine (erm_of_representative (i + j) (fun k => emp01 k m x) risk01 eps
                (fun k _ => Rle_lt_trans _ _ _ (unif_term_le k x) hlt) j _ (fun k _ => hmin k) i _);
        exact _.
    Qed.

    Section VCdim.

      Context (d : nat) (hv : VCdimLe (err_bool err) d) (hd : (0 < d)%nat) (hdm : (d <= m + m)%nat).

      (** Uniform convergence for a class of VC dimension at most [d]. *)
      Corollary uc_vcdim (eps : R) (he : 0 < eps)
        : P (ge_event (unif_dev P z (loss01 err) m) eps)
          ≤ sqrt (2 * ln (2 * pow (exp 1 * INR (m + m) / INR d) d) / INR m) / eps.
      Proof. exact (uc_growth _ (growth_bound_of_vcdim err d hv (m + m) hd hdm) eps he). Qed.

      (** Agnostic PAC learnability by ERM for a class of VC dimension at
          most [d] (Theorem 6.7, 3 ⇒ 2). *)
      Corollary erm_vcdim (eps : R) (he : 0 < eps)
        : {B : X -> HProp & prod (is_measurable B)
            (prod (P B ≤ sqrt (2 * ln (2 * pow (exp 1 * INR (m + m) / INR d) d) / INR m) / (eps / 2))
              (forall (x : X) (j : nat), ~ B x -> (forall i, emp01 j m x ≤ emp01 i m x)
               -> forall i, risk01 j ≤ risk01 i + eps))}.
      Proof. exact (erm_growth _ (growth_bound_of_vcdim err d hv (m + m) hd hdm) eps he). Qed.

    End VCdim.

  End Size.

End Deviation.
