(** The master theorem's first case. For [a > 0], a natural [b ≥ 2],
    [g ≥ 0], [T 0 > 0] and [T (S n) = a T (S n / b) + g (S n)], a
    driving term [g = O(n^(log_b a - ε))] with [ε > 0] gives
    [T = Θ(n^(log_b a))]. The proof is the substitution method in
    digit form, with [L = digits b n]: if [g n ≤ C r^L] for all
    [n ≥ 1] and some [0 < r < a], a strong induction gives
    [T n ≤ K a^L - D r^L] for [n ≥ 1], with [D (a - r) = C r]; the
    term [- D r^L] is the geometric series [Σ (r / a)^j] summed in
    advance. Below, [T n ≥ a^L T 0] for [g ≥ 0]. So [T = Θ(a^L)], and
    [a^L = Θ(n^(log_b a))] by [pow_digits_theta]. For
    [r = exp (ln a - ε ln b)], [log_b r = log_b a - ε], so the same
    lemma at [r] turns [g = O(n^(log_b a - ε))] into [g = O(r^L)].

    Original, following Lehman, Leighton and Meyer, "Mathematics for
    Computer Science" (revised 2018-06-06), section 22.4.4, Theorem
    22.4.2 (the Master Theorem), case 1, page 1015, read in the
    rendered page. The book states the theorem for [T(n) = a T(n/b) +
    g(n)] and gives no proof. Here the floor of the kernel's division
    is used, as in Complexity/DivideConquer, and [g ≥ 0], [T 0 > 0] are
    stated as hypotheses: with [T 0 = 0] and [g = 0], [T = 0], the
    boundary case the book's page 1013 sets aside. Statements only;
    the proofs are written here.

    Contents:
    1. The digit form
    2. Case 1

    Layer: Complexity.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Combinatorics Require Import NatDivModLaws DigitCount.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Archimedean.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln RealPower.
From Quince.Complexity Require Import Asymptotic DivideConquer MasterTheorem.

Local Open Scope hierarchy_scope.

(** * 1. The digit form *)

(** With [a, g ≥ 0], [T n ≥ a^L T 0]. *)
Lemma master_lower `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (ha : 0 ≤ a) (b : nat) (hb : (2 <= b)%nat) (g T : nat -> R)
  (hg : forall n, 0 ≤ g n)
  (hT : forall n, T (S n) = a * T (S n / b)%nat + g (S n)) (n : nat)
  : pow a (digits b n) * T 0%nat ≤ T n.
Proof.
  revert n. refine (nat_ind_strong (fun n => _) _). intros n IH.
  destruct n as [| m].
  - change (pow a 0 * T 0%nat ≤ T 0%nat). cbn. rewrite Rmult_1_l. exact (Rle_refl _).
  - rewrite hT, (digits_div b hb m).
    pose proof (Rmult_le_compat_l _ _ _ ha (IH _ (nat_div_lt_self b (S m) hb _))) as h1.
    pose proof (hg (S m)) as h2.
    change (pow a (S (digits b (S m / b)%nat))) with (a * pow a (digits b (S m / b)%nat)).
    linarith.
Qed.

(** If [g n ≤ C r^L] for [n ≥ 1], with [0 < r < a], then [T n ≤ K a^L].
    The induction carries [T n ≤ K a^L - D r^L] for [n ≥ 1]. *)
Lemma master_digits_upper `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (ha : 0 < a) (b : nat) (hb : (2 <= b)%nat) (r : R)
  (hr : 0 < r) (hra : r < a) (C : R) (hC : 0 ≤ C) (g T : nat -> R)
  (hT : forall n, T (S n) = a * T (S n / b)%nat + g (S n))
  (hg : forall m, g (S m) ≤ C * pow r (digits b (S m)))
  : {K : R & forall n, T n ≤ K * pow a (digits b n)}.
Proof.
  assert (har : 0 < a - r) by linarith.
  set (D := C * r / (a - r)).
  assert (hD : 0 ≤ D).
  { unfold D.
    exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ hC (Rlt_le_incl _ _ hr)) (Rlt_le_incl _ _ (Rinv_pos _ har))). }
  assert (eD : D * (a - r) = C * r) by (unfold D; cfield_paths; repeat split; positivity).
  set (K := T 0%nat + (C + D) * r / a).
  assert (eK : K * a = a * T 0%nat + (C + D) * r) by (unfold K; cfield_paths; repeat split; positivity).
  assert (claim : forall m, T (S m) ≤ K * pow a (digits b (S m)) - D * pow r (digits b (S m))).
  { refine (nat_ind_strong (fun m => _) _). intros m IH.
    pose proof (hg m) as h1.
    rewrite hT. rewrite (digits_div b hb m) in h1 |- *.
    change (pow a (S (digits b (S m / b)%nat))) with (a * pow a (digits b (S m / b)%nat)).
    change (pow r (S (digits b (S m / b)%nat))) with (r * pow r (digits b (S m / b)%nat)).
    change (pow r (S (digits b (S m / b)%nat))) with (r * pow r (digits b (S m / b)%nat)) in h1.
    pose proof (nat_div_lt_self b (S m) hb _) as hlt.
    destruct (S m / b)%nat as [| k].
    - (* [S m < b]: one step from [T 0], and [K a] was chosen for it. *)
      change (digits b 0) with 0%nat. cbn.
      change (digits b 0) with 0%nat in h1. cbn in h1.
      linarith.
    - (* The step: [D a = D r + C r]. *)
      pose proof (IH k (leq_pred' hlt)) as h2.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha) h2) as h3.
      assert (e : D * a * pow r (digits b k.+1)
                  = D * r * pow r (digits b k.+1) + C * r * pow r (digits b k.+1))
        by (rewrite <- eD; cring_paths).
      linarith. }
  exists K. intros [| m].
  - change (pow a (digits b 0)) with (pow a 0). cbn.
    assert (hCD : 0 ≤ C + D) by linarith.
    pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ hCD (Rlt_le_incl _ _ hr))
                  (Rlt_le_incl _ _ (Rinv_pos _ ha))) as h.
    rewrite Rmult_1_r. unfold K. change ((C + D) * r / a) with ((C + D) * r * / a). linarith.
  - pose proof (claim m) as h.
    pose proof (Rmult_le_pos _ _ hD (pow_le r (digits b (S m)) (Rlt_le_incl _ _ hr))).
    linarith.
Qed.

(** Case 1 in digit form: [g = O(r^L)] for one [0 < r < a] gives
    [T = Θ(n^(log_b a))]. The [n] below the [O]'s threshold join [C]
    through the maximum of [g n / r^L] there. *)
Theorem master_case1_digits `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (ha : 0 < a) (b : nat) (hb : (2 <= b)%nat) (r : R)
  (hr : 0 < r) (hra : r < a) (g T : nat -> R) (hg : forall n, 0 ≤ g n) (hT0 : 0 < T 0%nat)
  (hT : forall n, T (S n) = a * T (S n / b)%nat + g (S n))
  (hO : big_o g (fun n => pow r (digits b n)))
  : big_theta T (fun n => power (INR n) (crit_exp a b)).
Proof.
  pose proof (Rlt_le_incl _ _ ha) as ha'. pose proof (Rlt_le_incl _ _ hT0) as hT0'.
  refine (big_theta_trans _ (fun n => pow a (digits b n)) _ _ (pow_digits_theta a ha b hb)).
  strip_truncations. destruct hO as [C e]. strip_truncations. destruct e as [N h].
  set (M0 := fold_range Rmax 0 (fun n => g n / pow r (digits b n)) N).
  assert (hg' : forall m, g (S m) ≤ (Rabs C + M0) * pow r (digits b (S m))).
  { intros m. pose proof (pow_lt r (digits b (S m)) hr) as hp.
    pose proof (Rmult_le_pos _ _ (fold_range_Rmax_nonneg (fun n => g n / pow r (digits b n)) N)
                  (Rlt_le_incl _ _ hp)) as hM.
    change (0 ≤ M0 * pow r (digits b (S m))) in hM.
    pose proof (Rmult_le_pos _ _ (Rabs_pos C) (Rlt_le_incl _ _ hp)) as hC.
    destruct (leq_dichotomy N (S m)) as [l | l].
    - pose proof (h _ l) as h1.
      rewrite (Rabs_pos_eq _ (hg _)), (Rabs_pos_eq _ (Rlt_le_incl _ _ hp)) in h1.
      change (g (S m) ≤ C * pow r (digits b (S m))) in h1.
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hp) (Rle_abs C)).
      linarith.
    - pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hp)
                    (fold_range_Rmax_le (fun n => g n / pow r (digits b n)) N _ l)) as h1.
      assert (e : g (S m) / pow r (digits b (S m)) * pow r (digits b (S m)) = g (S m))
        by (cfield_paths; repeat split; positivity).
      change (g (S m) / pow r (digits b (S m)) * pow r (digits b (S m))
              ≤ M0 * pow r (digits b (S m))) in h1.
      rewrite e in h1. linarith. }
  assert (hCM : 0 ≤ Rabs C + M0).
  { pose proof (Rabs_pos C) as h1.
    pose proof (fold_range_Rmax_nonneg (fun n => g n / pow r (digits b n)) N) as h2.
    change (0 ≤ M0) in h2. linarith. }
  destruct (master_digits_upper a ha b hb r hr hra (Rabs C + M0) hCM g T hT hg') as [K hK].
  split.
  - refine (big_o_intro _ _ K 0 (fun n _ => _)).
    rewrite (Rabs_pos_eq _ (master_nonneg a ha' b hb g T hg hT0' hT n)), (Rabs_pos_eq _ (pow_le _ _ ha')).
    exact (hK n).
  - refine (big_o_intro _ _ (/ T 0%nat) 0 (fun n _ => _)).
    rewrite (Rabs_pos_eq _ (master_nonneg a ha' b hb g T hg hT0' hT n)), (Rabs_pos_eq _ (pow_le _ _ ha')).
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hT0))
                  (master_lower a ha' b hb g T hg hT n)) as h1.
    assert (e : / T 0%nat * (pow a (digits b n) * T 0%nat) = pow a (digits b n))
      by (cfield_paths; repeat split; positivity).
    rewrite e in h1. exact h1.
Qed.

(** * 2. Case 1 *)

(** Theorem 22.4.2, case 1: [g = O(n^(log_b a - ε))] for one [ε > 0]
    gives [T = Θ(n^(log_b a))]. *)
Theorem master_case1 `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (ha : 0 < a) (b : nat) (hb : (2 <= b)%nat)
  (g T : nat -> R) (hg : forall n, 0 ≤ g n) (hT0 : 0 < T 0%nat)
  (hT : forall n, T (S n) = a * T (S n / b)%nat + g (S n))
  (eps : R) (heps : 0 < eps) (hO : big_o g (fun n => power (INR n) (crit_exp a b - eps)))
  : big_theta T (fun n => power (INR n) (crit_exp a b)).
Proof.
  assert (hb1 : 1 < INR b).
  { pose proof (INR_le _ _ hb) as h. assert (e2 : INR 2 = 1 + 1) by (cbn; cring_paths).
    rewrite e2 in h. linarith. }
  assert (hlb : 0 < ln (INR b)) by (rewrite <- ln_1; exact (ln_increasing _ _ Rlt_0_1 hb1)).
  set (r := exp (ln a - eps * ln (INR b))).
  assert (hra : r < a).
  { rewrite <- (exp_ln a ha). refine (exp_increasing _ _ _).
    pose proof (Rmult_lt_0_compat _ _ heps hlb). linarith. }
  assert (er : crit_exp r b = crit_exp a b - eps).
  { unfold crit_exp, r. rewrite ln_exp. cfield_paths. repeat split; positivity. }
  refine (master_case1_digits a ha b hb r (exp_pos _) hra g T hg hT0 hT _).
  refine (big_o_trans _ _ _ hO _).
  rewrite <- er. exact (snd (pow_digits_theta r (exp_pos _) b hb)).
Qed.
