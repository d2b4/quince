(** The exponential density of rate [λ > 0]: [λ exp (- λ x)] for
    [x ≥ 0] and [0] below. Under [ExcludedMiddle]: its total mass is
    [1], by the improper integral of [exp (- λ x)] over [[0, ∞)]; its
    distribution function is [1 - exp (- λ x)] for [x ≥ 0]. Its mean is
    [1 / λ], by the primitive [- (x + 1 / λ) exp (- λ x)] of
    [λ x exp (- λ x)], and its variance [1 / λ²], by the primitive
    [- (x² + 1 / λ²) exp (- λ x)] of [λ (x - 1 / λ)² exp (- λ x)];
    both primitives tend to [0], polynomials being beaten by the
    exponential.

    Original; textbook statements.

    Contents:
    1. The density
    2. The distribution function
    3. Mean and variance

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist Pow.
From Quince.Analysis Require Import Exp ExpPolyDecay ImproperExp Continuity Derivatives Integral
  IntegralLinear IntegralContinuous IntegralPiecewise Improper ImproperLine ImproperPiecewise.
From Quince.Probability Require Import Density.
Local Open Scope hierarchy_scope.

Section Exponential.

  Context (lam : R) (hl : 0 < lam).

  (** * 1. The density *)

  Definition expo `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : R := if Rle_lt_dec 0 x then lam * exp (- (lam * x)) else 0.

  Example expo_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
    : expo x = if Rle_lt_dec 0 x then lam * exp (- (lam * x)) else 0 := idpath.

  Lemma expo_below `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : x < 0 -> expo x = 0.
  Proof.
    intro h. unfold expo. destruct (Rle_lt_dec 0 x) as [h' | _].
    - exact (Empty_rec (Rlt_not_le _ _ h h')).
    - reflexivity.
  Qed.

  Lemma expo_above `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : 0 ≤ x -> expo x = lam * exp_decay lam x.
  Proof.
    intro h. unfold expo. destruct (Rle_lt_dec 0 x) as [_ | h'].
    - reflexivity.
    - exact (Empty_rec (Rlt_not_le _ _ h' h)).
  Qed.

  Lemma expo_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 ≤ expo x.
  Proof.
    unfold expo. destruct (Rle_lt_dec 0 x); [| exact (Rle_refl 0)].
    exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hl (exp_pos _))).
  Qed.

  Let agree `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (h : 0 < x) : expo x = lam * exp_decay lam x
    := expo_above x (Rlt_le_incl _ _ h).

  Lemma expo_total `{lem : ExcludedMiddle} `{ua : Univalence} : is_improper expo 1.
  Proof.
    pose proof (improper_from_scal lam _ 0 _ (improper_exp_decay lam hl)) as h.
    refine (transport (is_improper expo) _ (improper_of_halves expo 0 0 _
              (improper_to_zero expo 0 expo_below) (improper_from_agree _ _ 0 _ agree h))).
    cfield_paths. exact (Rlt_neq _ hl).
  Qed.

  Definition exponential `{lem : ExcludedMiddle} `{ua : Univalence}
      : Density := Build_Density expo expo_nonneg expo_total.

  Example exponential_dens `{lem : ExcludedMiddle} `{ua : Univalence}
      : dens exponential = expo := idpath.

  (** * 2. The distribution function *)

  Definition expo_cdf `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : R := if Rle_lt_dec x 0 then 0 else 1 - exp (- (lam * x)).

  Example expo_cdf_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
    : expo_cdf x = if Rle_lt_dec x 0 then 0 else 1 - exp (- (lam * x)) := idpath.

  Theorem exponential_cdf `{lem : ExcludedMiddle} `{ua : Univalence} : is_cdf exponential expo_cdf.
  Proof.
    intro x. unfold expo_cdf. destruct (Rle_lt_dec x 0) as [x0 | x0].
    - exact (improper_to_zero expo x (fun y hy => expo_below y (Rlt_le_trans _ _ _ hy x0))).
    - pose proof (Rlt_le_incl _ _ x0) as x0'.
      pose proof (exp_decay_integrable lam 0 x x0') as pe.
      pose proof (Riemann_integrable_scal lam _ 0 x pe) as ps.
      pose proof (Riemann_integrable_agree_open expo _ 0 x x0' (fun y h1 _ => agree y h1) ps) as pr.
      refine (transport (is_improper_to expo x) _
                (improper_to_shift expo 0 x 0 (improper_to_zero expo 0 expo_below) pr)).
      rewrite (RiemannInt_agree_open expo _ 0 x x0' (fun y h1 _ => agree y h1) pr ps).
      rewrite (RiemannInt_scal lam _ 0 x pe ps), (RiemannInt_exp_decay lam x hl pe).
      unfold exp_decay. cfield_paths. exact (Rlt_neq _ hl).
  Qed.

  (** * 3. Mean and variance *)

  Lemma derivable_expo_tail `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
    : derivable_pt_lim (fun y => lam * exp_decay lam y) x (lam * (exp_decay lam x * - (lam * 1))).
  Proof. exact (derivable_pt_lim_scal lam _ x _ (derivable_pt_lim_exp_decay lam x)). Qed.

  Lemma decay_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (q : R -> R) (k : nat) (c : R) (hc : 0 ≤ c) (hq : forall b, q b = pow b k + c)
    : forall eps, 0 < eps
      -> merely {B : R & forall b, B ≤ b -> Rdist (- (q b * exp_decay lam b)) 0 < eps}.
  Proof.
    intros eps he. destruct (poly_plus_exp_decay lam hl k c hc eps he) as [B [B0 hB]].
    apply tr. exists B. intros b hb. rewrite Rdist_0_r, Rabs_Ropp, hq, Rabs_pos_eq.
    - exact (hB b hb).
    - pose proof (pow_le b k (Rlt_le_incl _ _ (Rlt_le_trans _ _ _ B0 hb))) as pk.
      refine (Rmult_le_pos _ _ _ (Rlt_le_incl _ _ (exp_pos _))).
      exact (Rle_rewrite_l (Rplus_0_l 0) (Rplus_le_compat _ _ _ _ pk hc)).
  Qed.

  (** A continuous [g] with primitive [- q y exp (- λ y)], where
      [q y = y^k + c], has improper integral [q 0] over [[0, ∞)]. *)
  Lemma moment_from `{lem : ExcludedMiddle} `{ua : Univalence}
      (g q : R -> R) (k : nat) (c : R) (hc : 0 ≤ c) (hq : forall b, q b = pow b k + c)
    (dg : forall x, {l : R & derivable_pt_lim g x l})
    (hP : forall x, derivable_pt_lim (fun y => - (q y * exp_decay lam y)) x (g x))
    : is_improper_from g 0 (q 0).
  Proof.
    refine (transport (is_improper_from g 0) _ (improper_from_primitive g _ 0 0
              (fun b hb => continuity_implies_RiemannInt g 0 b hb
                             (fun x _ _ => derivable_continuous_pt g x _ (dg x).2))
              (fun x _ => hP x) (decay_lim q k c hc hq))).
    rewrite exp_decay_0. cring_paths.
  Qed.

  Theorem exponential_mean `{lem : ExcludedMiddle} `{ua : Univalence} : is_mean exponential (/ lam).
  Proof.
    pose proof (Rlt_le_incl _ _ (Rinv_pos _ hl)) as il.
    set (g := fun y => y * (lam * exp_decay lam y)).
    pose proof (fun x => derivable_pt_lim_mult _ _ x _ _ (derivable_pt_lim_id x) (derivable_expo_tail x))
      as dg.
    refine (transport (is_improper _) (Rplus_0_l _) (improper_of_halves _ 0 0 _
              (improper_to_zero _ 0 (fun x h => ap (fun z => x * z) (expo_below x h) @ _))
              (improper_from_agree _ g 0 _ (fun x h => ap (fun z => x * z) (agree x h))
                 (transport (is_improper_from g 0) (Rplus_0_l _)
                    (moment_from g (fun y => y + / lam) 1 (/ lam) il
                       (fun b => ap (fun z => z + / lam) (pow_1 b)^) (fun x => (_; dg x)) (fun x => _)))))).
    - cring_paths.
    - refine (transport (derivable_pt_lim _ x) _ (derivable_pt_lim_opp _ x _ (derivable_pt_lim_mult _ _ x _ _
                (derivable_pt_lim_plus _ _ x _ _ (derivable_pt_lim_id x) (derivable_pt_lim_const _ x))
                (derivable_pt_lim_exp_decay lam x)))).
      unfold g. cfield_paths. exact (Rlt_neq _ hl).
  Qed.

  Theorem exponential_variance `{lem : ExcludedMiddle} `{ua : Univalence}
      : is_variance exponential (/ lam) (/ (lam * lam)).
  Proof.
    refine (exponential_mean, _).
    pose proof (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ hl hl))) as il.
    set (m := / lam).
    set (g := fun y => (y - m) * (y - m) * (lam * exp_decay lam y)).
    assert (dl : forall x, derivable_pt_lim (fun y => y - m) x (1 - 0)).
    { intro x. exact (derivable_pt_lim_minus _ _ x _ _ (derivable_pt_lim_id x) (derivable_pt_lim_const m x)). }
    pose proof (fun x => derivable_pt_lim_mult _ _ x _ _
                  (derivable_pt_lim_mult _ _ x _ _ (dl x) (dl x)) (derivable_expo_tail x)) as dg.
    assert (hq : forall b, b * b + / (lam * lam) = pow b 2 + / (lam * lam)).
    { intro b. rewrite pow_S, pow_1. reflexivity. }
    refine (transport (is_improper _) (Rplus_0_l _) (improper_of_halves _ 0 0 _
              (improper_to_zero _ 0 (fun x h => ap (fun z => (x - m) * (x - m) * z) (expo_below x h) @ _))
              (improper_from_agree _ g 0 _ (fun x h => ap (fun z => (x - m) * (x - m) * z) (agree x h))
                 (transport (is_improper_from g 0) _
                    (moment_from g (fun y => y * y + / (lam * lam)) 2 _ il hq
                       (fun x => (_; dg x)) (fun x => _)))))).
    - cring_paths.
    - cring_paths.
    - refine (transport (derivable_pt_lim _ x) _ (derivable_pt_lim_opp _ x _ (derivable_pt_lim_mult _ _ x _ _
                (derivable_pt_lim_plus _ _ x _ _
                   (derivable_pt_lim_mult _ _ x _ _ (derivable_pt_lim_id x) (derivable_pt_lim_id x))
                   (derivable_pt_lim_const _ x))
                (derivable_pt_lim_exp_decay lam x)))).
      unfold g, m. cfield_paths. exact (Rlt_neq _ hl).
  Qed.

End Exponential.
