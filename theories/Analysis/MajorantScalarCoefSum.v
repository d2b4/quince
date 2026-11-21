(** The sums of the scalar majorant series for the constants of [ck_major_coef M r ρ m n']:
    with [a' = n' m ρ], [0 < M], [0 < ρ], [a' M < r], and [ω], [s] with
    [2 a' ω ≤ r − a' M] and [2 (M + ω) (1 / ρ + m ω) s ≤ ω (r − a' M)], the sums [v] of
    [ck_major_coef] and [w] of its derived series satisfy, for [|σ| < s] and
    [X = σ / ρ + m v (σ)], [(r − a' M) w = M X + X w + a' w²]
    ([ck_major_coef_identity]), [|X| + a' |w| < r] ([ck_major_coef_lt]),
    [w (r − X − a' w) = M (X + a' w)] ([ck_major_coef_solves]), and [v' = w]
    ([ck_major_coef_deriv]); the coefficients are non-negative and, with those of [w],
    bounded at [s] ([ck_major_coef_nonneg], [ck_major_coef_bounded],
    [ck_major_coef_deriv_bounded]). They are [MajorantScalarSum.v]'s results with
    [c_1 = M / (r − a' M)], [c_2 = 1 / (r − a' M)], [c_3 = a' / (r − a' M)], [x_1 = 1 / ρ].

    Original, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), proof of Theorem 18, (49)–(51), p. 10, by the route of
    docs/hints/28-pde.md, steps 6–7. Differences: the majorant is one geometric series in
    one linear form, not the product (46), so (49) becomes the polynomial identity above,
    and [ω], [s] are hypotheses rather than chosen.

    Contents:
    1. The constants of the majorant

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import PowerSeriesTerms.
From Quince.Analysis Require Import Radius.
From Quince.Analysis Require Import MajorantScalar.
From Quince.Analysis Require Import MajorantScalarBound.
From Quince.Analysis Require Import MajorantScalarSum.

Local Open Scope hierarchy_scope.

(** * 1. The constants of the majorant *)

(** The constants of [ck_major_coef M r ρ m n']: [a' = n' m ρ], [r − a' M > 0],
    [c_1 = M / (r − a' M)], [c_2 = 1 / (r − a' M)], [c_3 = a' / (r − a' M)],
    [x_1 = 1 / ρ]. The hypotheses on [ω] and [s] are those of [ck_major_bound] multiplied
    by [r − a' M]; [w] is given by the derived series of [v]. *)
Section Constants.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} (M r ρ : R) (m n' : nat)
    (hM : 0 < M) (hρ : 0 < ρ) (hr : INR n' * INR m * ρ * M < r)
    (ω s : R) (hω : 0 ≤ ω) (hs : 0 ≤ s)
    (hc3 : 2 * (INR n' * INR m * ρ * ω) ≤ r - INR n' * INR m * ρ * M)
    (hξ : 2 * ((M + ω) * (1 / ρ + INR m * ω) * s) ≤ ω * (r - INR n' * INR m * ρ * M))
    (w v : R -> R)
    (hwsum : forall σ, Rabs σ < s ->
       infinite_sum (fun k => ps_deriv (ck_major_coef M r ρ m n') k * pow σ k) (w σ))
    (hvsum : forall σ, Rabs σ < s ->
       infinite_sum (fun k => ck_major_coef M r ρ m n' k * pow σ k) (v σ)).

  Local Notation a' := (INR n' * INR m * ρ).
  Local Notation dr := (r - INR n' * INR m * ρ * M).
  Local Notation X σ := (σ / ρ + INR m * v σ).

  Let hd : 0 < dr.
  Proof. linarith. Qed.

  Let hd' : 0 ≤ / dr := Rlt_le_incl _ _ (Rinv_pos _ hd).

  Let hdn : dr <> 0.
  Proof. intros p. pose proof hd as q. rewrite p in q. linarith. Qed.

  Let ha' : 0 ≤ a'.
  Proof.
    exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (INR_nonneg n') (INR_nonneg m))
             (Rlt_le_incl _ _ hρ)).
  Qed.

  Let h1 : 0 ≤ M / dr := Rmult_le_pos _ _ (Rlt_le_incl _ _ hM) hd'.

  Let h2 : 0 ≤ 1 / dr.
  Proof. refine (Rmult_le_pos _ _ _ hd'). linarith. Qed.

  Let h3 : 0 ≤ a' / dr := Rmult_le_pos _ _ ha' hd'.

  Let hx : 0 ≤ 1 / ρ.
  Proof. refine (Rmult_le_pos _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hρ))). linarith. Qed.

  Let hm : 0 ≤ INR m := INR_nonneg m.

  Let hdd : dr * / dr = 1.
  Proof. cfield_paths. exact hdn. Qed.

  Let hc3' : 2 * (a' / dr * ω) ≤ 1.
  Proof.
    assert (e : 2 * (a' / dr * ω) = 2 * (a' * ω) * / dr) by cring_paths.
    rewrite e. exact (transport (fun y => _ ≤ y) hdd (Rmult_le_compat_r _ _ _ hd' hc3)).
  Qed.

  Let hξ' : 2 * ((M / dr + 1 / dr * ω) * (1 / ρ + INR m * ω) * s) ≤ ω.
  Proof.
    assert (e : 2 * ((M / dr + 1 / dr * ω) * (1 / ρ + INR m * ω) * s)
                = 2 * ((M + ω) * (1 / ρ + INR m * ω) * s) * / dr) by cring_paths.
    assert (e' : ω * dr * / dr = ω) by (cfield_paths; exact hdn).
    rewrite e. exact (transport (fun y => _ ≤ y) e' (Rmult_le_compat_r _ _ _ hd' hξ)).
  Qed.

  Let hwsum' (σ : R) (hσ : Rabs σ < s)
    : infinite_sum (fun k => ck_major_w (M / dr) (1 / dr) (a' / dr) (1 / ρ) (INR m) k
                             * pow σ k) (w σ).
  Proof.
    refine (infinite_sum_ext _ _ _ (fun k => _) (hwsum σ hσ)).
    exact (ap (fun z => z * pow σ k)
              (ck_major_v_succ (M / dr) (1 / dr) (a' / dr) (1 / ρ) (INR m) k)).
  Qed.

  Let E (σ : R) (hσ : Rabs σ < s)
    := ck_major_identity _ _ _ _ _ h1 h2 h3 hx hm ω s hω hs hc3' hξ' w v hwsum' hvsum σ hσ.

  Let eX (σ : R) : 1 / ρ * σ + INR m * v σ = X σ.
  Proof. cring_paths. Qed.

  (** Gantumur's (49) for one geometric majorant: [(r − a' M) w = M X + X w + a' w²]. *)
  Theorem ck_major_coef_identity (σ : R) (hσ : Rabs σ < s)
    : dr * w σ = M * X σ + X σ * w σ + a' * (w σ * w σ).
  Proof.
    refine (ap (fun y => dr * y) (E σ hσ) @ _). cfield_paths.
    refine (hdn, fun p => _). rewrite p in hρ. linarith.
  Qed.

  (** [|X| + a' |w| < r]: the point [X + a' w] lies in the disc of the majorant. *)
  Theorem ck_major_coef_lt (σ : R) (hσ : Rabs σ < s)
    : Rabs (X σ) + a' * Rabs (w σ) < r.
  Proof.
    destruct (ck_major_sum_abs _ _ _ _ _ h1 h2 h3 hx hm ω s hω hs hc3' hξ' w v hwsum' hvsum
                σ hσ) as [hw hX].
    rewrite (eX σ) in hX.
    set (K := s * (1 / ρ + INR m * ω)) in *.
    assert (hK : 2 * K < dr).
    { assert (hMd : 0 < M * dr) by exact (Rmult_lt_0_compat _ _ hM hd).
      assert (hMω : 0 < M + ω) by linarith.
      assert (e1 : (M + ω) * (2 * K) = 2 * ((M + ω) * (1 / ρ + INR m * ω) * s))
        by (unfold K; cring_paths).
      assert (e2 : (M + ω) * dr = ω * dr + M * dr) by cring_paths.
      refine (Rmult_lt_reg_l _ _ _ hMω _). rewrite e1, e2. linarith. }
    pose proof (Rmult_le_compat_l _ _ _ ha' hw).
    pose proof (Rmult_le_pos _ _ ha' (Rlt_le_incl _ _ hM)).
    linarith.
  Qed.

  (** Hence [w = M ℓ / (r − ℓ)] at [ℓ = X + a' w]: [w (r − X − a' w) = M (X + a' w)]. *)
  Theorem ck_major_coef_solves (σ : R) (hσ : Rabs σ < s)
    : w σ * (r - X σ - a' * w σ) = M * (X σ + a' * w σ).
  Proof.
    pose proof (ck_major_coef_identity σ hσ) as I.
    assert (e : w σ * (r - X σ - a' * w σ)
                = dr * w σ - (X σ * w σ + a' * (w σ * w σ)) + a' * M * w σ) by cring_paths.
    rewrite e, I. cring_paths.
  Qed.

  (** [v' = w]. *)
  Theorem ck_major_coef_deriv (σ : R) (hσ : Rabs σ < s) : derivable_pt_lim v σ (w σ).
  Proof.
    exact (ck_major_deriv _ _ _ _ _ h1 h2 h3 hx hm ω s hω hs hc3' hξ' w v hwsum' hvsum σ hσ).
  Qed.

  (** [v_k ≥ 0]. *)
  Lemma ck_major_coef_nonneg (k : nat) : 0 ≤ ck_major_coef M r ρ m n' k.
  Proof. exact (ck_major_v_nonneg _ _ _ _ _ h1 h2 h3 hx hm k). Qed.

  (** The coefficients of [v] and of [w] are bounded at [s], so their series converge
      for [|σ| < s] ([Radius.abel_cv]). *)
  Lemma ck_major_coef_bounded : ps_bounded (ck_major_coef M r ρ m n') s.
  Proof. exact (ck_major_v_bounded _ _ _ _ _ h1 h2 h3 hx hm ω s hω hs hc3' hξ'). Qed.

  Lemma ck_major_coef_deriv_bounded : ps_bounded (ps_deriv (ck_major_coef M r ρ m n')) s.
  Proof.
    refine (Trunc_functor (-1) (fun B => (B.1; fun k => _))
              (ck_major_w_bounded _ _ _ _ _ h1 h2 h3 hx hm ω s hω hs hc3' hξ')).
    exact (transport (fun z => Rabs z * pow s k ≤ B.1)
             (ck_major_v_succ (M / dr) (1 / dr) (a' / dr) (1 / ρ) (INR m) k)^ (B.2 k)).
  Qed.

End Constants.
