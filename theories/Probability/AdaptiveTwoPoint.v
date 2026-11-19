(** Le Cam's two-point bound for an adaptive algorithm. Two models
    [q₀] and [q₁] of the pairs' success probabilities, read by the same
    algorithm (Probability/AdaptiveHistory), give two laws [P] and [Q]
    on its records. A test deciding [q₁] on [A] and [q₀] off it errs
    with probability [P (not A) + Q A ≥ B² / 2], [B = Σ_w √(P w Q w)],
    for any two finite laws. The record's likelihood ratio is
    [Q w = P w exp (L w)], [L] the sum of the draws' log ratios, so
    [B = Σ_w P w exp (L w / 2) ≥ exp (E_P[L] / 2)] by Jensen's
    inequality; and each draw from a pair [z] lowers [E_P[L]] by at most
    the chi-square divergence [(q₁ - q₀)² / (q₁ (1 - q₁))] at [z], since
    [ln x ≥ 1 - 1/x]. So the error is at least [exp (-E_P[C]) / 2], [C]
    the chi-square cost of the draws, which counts only the draws from
    pairs where the models differ, at the rate those draws were
    expected under [P].

    Original; nothing copied. The two-point step of lemma 16 of Azar,
    Munos and Kappen (2013), "Minimax PAC bounds on the sample
    complexity of reinforcement learning with a generative model",
    authors' manuscript hal-00831875v1, pp. 21-23, for an algorithm that
    chooses the pair it samples from the samples so far (the paper's
    footnotes 6, p. 7, and 8, p. 23, make the counts random; the
    adaptive choice is this file's), with the expected number of draws
    from the pair in place of a fixed count; the paper bounds the
    likelihood ratio on a Chernoff event, where this file uses Jensen's
    inequality on the affinity. The two models are of the pairs'
    success probabilities; MDP/HardChainAdaptive puts in the chains'
    optimal Q-values.

    Contents:
    1. The affinity of two models' records
    2. The two-point bound for an adaptive algorithm
    3. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sqrt.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumTypes FiniteSumRing.
From Quince.Probability Require Import FiniteSpace BernoulliHistory TwoPointBound
  MassTwoPoint AdaptiveHistory.
Local Open Scope hierarchy_scope.

(** * 1. The affinity of two models' records *)

Lemma draw_mass_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (hp : 0 < p) (hp1 : p < 1) (b : Bool) : 0 < draw_mass p b.
Proof. destruct b; cbn; linarith. Qed.

Section AdaptiveAffinity.

  Context {Z : Type} `{Finite Z} (q0 q1 : Z -> R)
    (h00 : forall z, 0 < q0 z) (h01 : forall z, q0 z < 1)
    (h10 : forall z, 0 < q1 z) (h11 : forall z, q1 z < 1) (sel : sampler Z).

  Local Notation P := (adapt_mass q0 sel).
  Local Notation Q := (adapt_mass q1 sel).

  (** The log likelihood ratio of a record. *)
  Fixpoint log_ratio `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) : hist t -> R :=
    match t return hist t -> R with
    | O => fun _ => 0
    | S t => fun w => log_ratio t (fst w)
                      + ln (draw_mass (q1 (sel t (fst w))) (snd w)
                            / draw_mass (q0 (sel t (fst w))) (snd w))
    end.

  (** The chi-square cost of a record's draws. *)
  Fixpoint chi_cost `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) : hist t -> R :=
    match t return hist t -> R with
    | O => fun _ => 0
    | S t => fun w => chi_cost t (fst w) + chi2 (q0 (sel t (fst w))) (q1 (sel t (fst w)))
    end.

  Lemma mass_log_ratio `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) (w : hist t) : Q t w = P t w * exp (log_ratio t w).
  Proof.
    induction t as [| t IH]; cbn.
    - rewrite exp_0. cring_paths.
    - set (s := sel t (fst w)).
      pose proof (draw_mass_pos _ (h00 s) (h01 s) (snd w)) as d0.
      pose proof (draw_mass_pos _ (h10 s) (h11 s) (snd w)) as d1.
      rewrite IH, exp_plus, exp_ln by exact (Rmult_lt_0_compat _ _ d1 (Rinv_pos _ d0)).
      cfield_paths. exact (Rlt_neq _ d0).
  Qed.

  (** The expected log ratio is at least minus the expected cost. *)
  Lemma log_ratio_mean `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat)
    : - fsum (fun w => P t w * chi_cost t w) ≤ fsum (fun w => P t w * log_ratio t w).
  Proof.
    induction t as [| t IH].
    - rewrite !(fsum_contr (X := Unit)). cbn.
      assert (e : 1 * 0 = 0) by cring_paths. rewrite e. linarith.
    - rewrite !fsum_hist_succ.
      assert (eC : fsum (fun w : hist t => P (S t) (w, true) * chi_cost (S t) (w, true)
                                           + P (S t) (w, false) * chi_cost (S t) (w, false))
                   = fsum (fun w => P t w * chi_cost t w)
                     + fsum (fun w => P t w * chi2 (q0 (sel t w)) (q1 (sel t w)))).
      { rewrite <- fsum_plus. apply fsum_ext; intro w. cbn. cring_paths. }
      assert (eL : fsum (fun w : hist t => P (S t) (w, true) * log_ratio (S t) (w, true)
                                           + P (S t) (w, false) * log_ratio (S t) (w, false))
                   = fsum (fun w => P t w * log_ratio t w)
                     + fsum (fun w => P t w * (q0 (sel t w) * ln (q1 (sel t w) / q0 (sel t w))
                                               + (1 - q0 (sel t w))
                                                 * ln ((1 - q1 (sel t w)) / (1 - q0 (sel t w)))))).
      { rewrite <- fsum_plus. apply fsum_ext; intro w. cbn. cring_paths. }
      rewrite eC, eL.
      (** Each draw costs at most its chi-square divergence. *)
      assert (k : fsum (fun w => P t w * - chi2 (q0 (sel t w)) (q1 (sel t w)))
                  ≤ fsum (fun w => P t w * (q0 (sel t w) * ln (q1 (sel t w) / q0 (sel t w))
                                            + (1 - q0 (sel t w))
                                              * ln ((1 - q1 (sel t w)) / (1 - q0 (sel t w)))))).
      { apply fsum_le; intro w. apply Rmult_le_compat_l.
        - exact (adapt_mass_nonneg q0 (fun z => Rlt_le_incl _ _ (h00 z))
                   (fun z => Rlt_le_incl _ _ (h01 z)) sel t w).
        - exact (draw_log_ratio _ _ (h00 _) (h01 _) (h10 _) (h11 _)). }
      assert (e : fsum (fun w => P t w * - chi2 (q0 (sel t w)) (q1 (sel t w)))
                  = - fsum (fun w => P t w * chi2 (q0 (sel t w)) (q1 (sel t w)))).
      { assert (e1 : fsum (fun w => P t w * - chi2 (q0 (sel t w)) (q1 (sel t w)))
                     = fsum (fun w => -1 * (P t w * chi2 (q0 (sel t w)) (q1 (sel t w)))))
          by (apply fsum_ext; intro w; cring_paths).
        rewrite e1, <- fsum_mult_l.
        set (s := fsum (fun x : hist t => P t x * chi2 (q0 (sel t x)) (q1 (sel t x)))).
        cring_paths. }
      rewrite e in k. linarith.
  Qed.

  (** The affinity of the two laws of the records is at least
      [exp (-E_P[C] / 2)]. *)
  Theorem adapt_affinity `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat)
    : exp (- fsum (fun w => P t w * chi_cost t w) * / 2)
      ≤ fsum (fun w => sqrt (P t w * Q t w)).
  Proof.
    assert (hP0 : forall w, 0 ≤ P t w)
      by exact (adapt_mass_nonneg q0 (fun z => Rlt_le_incl _ _ (h00 z))
                  (fun z => Rlt_le_incl _ _ (h01 z)) sel t).
    assert (e : fsum (fun w => sqrt (P t w * Q t w))
                = fsum (fun w => P t w * exp (log_ratio t w * / 2))).
    { apply fsum_ext; intro w. rewrite mass_log_ratio, (exp_half (log_ratio t w)).
      set (E := exp (log_ratio t w * / (1 + 1))).
      assert (hE : 0 ≤ P t w * E) by exact (Rmult_le_pos _ _ (hP0 w) (Rlt_le_incl _ _ (exp_pos _))).
      assert (e2 : P t w * (P t w * (E * E)) = (P t w * E) * (P t w * E)) by cring_paths.
      rewrite e2, (sqrt_square _ hE). reflexivity. }
    rewrite e.
    refine (Rle_trans _ _ _ _ (exp_mean_le (P t) (fun w => log_ratio t w * / 2) hP0
                                 (adapt_mass_sum q0 sel t))).
    apply exp_le.
    assert (e3 : fsum (fun w => P t w * (log_ratio t w * / 2))
                 = fsum (fun w => P t w * log_ratio t w) * / 2).
    { rewrite fsum_mult_r. apply fsum_ext; intro w. cring_paths. }
    rewrite e3. apply Rmult_le_compat_r; [apply Rlt_le_incl, Rinv_pos; linarith |].
    exact (log_ratio_mean t).
  Qed.

  (** * 2. The two-point bound for an adaptive algorithm *)

  Local Notation P0 t := (adapt_space q0 (fun z => Rlt_le_incl _ _ (h00 z))
                            (fun z => Rlt_le_incl _ _ (h01 z)) sel t).
  Local Notation P1 t := (adapt_space q1 (fun z => Rlt_le_incl _ _ (h10 z))
                            (fun z => Rlt_le_incl _ _ (h11 z)) sel t).

  (** A test answering [q₁] on [A] and [q₀] off it errs with
      probability at least [exp (-E_P[C]) / 2]. *)
  Theorem adapt_two_point `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) (A : hist t -> Bool)
    : exp (- fsum (fun w => P t w * chi_cost t w))
      ≤ 2 * (prob (P0 t) (ev_not (P0 t) A) + prob (P1 t) A).
  Proof.
    set (x := fsum (fun w => P t w * chi_cost t w)).
    assert (hx : exp (- x) = exp (- x * / 2) * exp (- x * / 2)).
    { rewrite <- exp_plus. apply ap. cfield_paths. exact (Rlt_neq _ Rlt_0_2). }
    pose proof (adapt_affinity t) as a. fold x in a.
    pose proof (Rlt_le_incl _ _ (exp_pos (- x * / 2))) as e0.
    pose proof (mass_two_point (P t) (Q t)
                  (adapt_mass_nonneg q0 (fun z => Rlt_le_incl _ _ (h00 z))
                     (fun z => Rlt_le_incl _ _ (h01 z)) sel t)
                  (adapt_mass_nonneg q1 (fun z => Rlt_le_incl _ _ (h10 z))
                     (fun z => Rlt_le_incl _ _ (h11 z)) sel t)
                  (adapt_mass_sum q0 sel t) (adapt_mass_sum q1 sel t) A) as m.
    assert (e : fsum (fun w => if A w then Q t w else P t w)
                = prob (P0 t) (ev_not (P0 t) A) + prob (P1 t) A).
    { unfold prob. refine (_ @ fsum_plus _ _). apply fsum_ext; intro w.
      unfold ev_not; cbn. destruct (A w); cbn; cring_paths. }
    rewrite e in m. rewrite hx.
    exact (Rle_trans _ _ _ (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ e0 a)
                              (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ e0 a) a)) m).
  Qed.

  (** An estimator of the records misses [c₀] under [q₀] or [c₁] under
      [q₁] by more than [ε], when [c₀ + 2ε < c₁], with the two
      probabilities summing to at least [exp (-E_P[C]) / 2]. *)
  Theorem adapt_two_point_estimate `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) (f : hist t -> R) (c0 c1 ε : R)
    (gap : c0 + 2 * ε < c1)
    : exp (- fsum (fun w => P t w * chi_cost t w))
      ≤ 2 * (prob (P0 t) (miss f c0 ε : event (P0 t)) + prob (P1 t) (miss f c1 ε : event (P1 t))).
  Proof.
    refine (Rle_trans _ _ _ (adapt_two_point t (ev_not (P0 t) (miss f c0 ε))) _).
    apply Rmult_le_compat_l; [linarith |].
    apply Rplus_le_compat.
    - apply prob_mono; intros w; unfold ev_not. destruct (miss f c0 ε w); trivial.
    - apply prob_mono; intros w; unfold ev_not, miss.
      destruct (Rle_lt_dec (Rabs (c0 - f w)) ε) as [l0 | _];
        [intros _ | intro c; destruct (false_ne_true c)].
      destruct (Rle_lt_dec (Rabs (c1 - f w)) ε) as [l1 | _]; [| reflexivity].
      pose proof (Rle_abs (c1 - f w)). pose proof (Rle_abs (- (c0 - f w))).
      rewrite Rabs_Ropp in *. assert (Empty) by linarith. contradiction.
  Qed.

End AdaptiveAffinity.

(** * 3. Examples *)

Example chi_cost_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    {Z : Type} (q0 q1 : Z -> R) (sel : sampler Z)
  : chi_cost q0 q1 sel 0%nat tt = 0 := idpath.

Example log_ratio_one `{lem : ExcludedMiddle} `{ua : Univalence}
    {Z : Type} (q0 q1 : Z -> R) (sel : sampler Z)
  : log_ratio q0 q1 sel 1%nat (tt, true) = 0 + ln (q1 (sel 0%nat tt) / q0 (sel 0%nat tt)) := idpath.
