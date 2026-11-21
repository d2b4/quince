(** The master theorem's second case, for a natural [k]. For [a > 0],
    a natural [b ≥ 2], [g ≥ 0], [T 0 ≥ 0] and [T (S n) = a T (S n / b)
    + g (S n)], [g = Θ(n^(log_b a) (ln n)^k)] gives [T = Θ(n^(log_b a)
    (ln n)^(k+1))]. With [L = digits b n], [ln n = Θ(L)], since
    [(L - 1) ln b ≤ ln n ≤ L ln b], and [n^(log_b a) = Θ(a^L)] by
    [pow_digits_theta], so both sides are read in digit form,
    [a^L L^k]. Above, a strong induction gives [T n ≤ K a^L L^(k+1)],
    as [L^(k+1) - (L - 1)^(k+1) ≥ L^k]. Below, past the [Θ]'s threshold
    [N] with [L0 = digits b N], it gives
    [a^L (L - L0)^(k+1) ≤ (k + 1) M T n], as
    [(x + 1)^(k+1) - x^(k+1) ≤ (k + 1) (x + 1)^k]; and [L - L0 ≥ L / 2]
    once [L ≥ 2 L0]. The book's [k] is a real [k ≥ 0]; here it is
    natural, and [(ln n)^k] is the [k]-th power.

    Original, following Lehman, Leighton and Meyer, "Mathematics for
    Computer Science" (revised 2018-06-06), section 22.4.4, Theorem
    22.4.2 (the Master Theorem), case 2, page 1015, read in the
    rendered page. The book states the theorem for [T(n) = a T(n/b) +
    g(n)] and gives no proof. Here the floor of the kernel's division
    is used, as in Complexity/DivideConquer, and [g ≥ 0], [T 0 ≥ 0] are
    stated as hypotheses. Statements only; the proofs are written here.

    Contents:
    1. The scale in digit form
    2. The digit form
    3. Case 2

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
From Quince.Analysis Require Import Ln RealPower.
From Quince.Complexity Require Import Asymptotic DivideConquer MasterTheorem.

Local Open Scope hierarchy_scope.

(** * 1. The scale in digit form *)

(** [n^e (ln n)^k = Θ(a^L L^k)]. *)
Lemma scale_theta `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (ha : 0 < a) (b : nat) (hb : (2 <= b)%nat) (k : nat)
  : big_theta (fun n => power (INR n) (crit_exp a b) * pow (ln (INR n)) k)
              (fun n => pow a (digits b n) * pow (INR (digits b n)) k).
Proof.
  destruct (pow_digits_theta a ha b hb) as [h1 h2].
  destruct (ln_digits_theta b hb) as [h3 h4].
  exact (big_o_mult _ _ _ _ h2 (big_o_pow _ _ k h3), big_o_mult _ _ _ _ h1 (big_o_pow _ _ k h4)).
Qed.

(** * 2. The digit form *)

(** If [g n ≤ C a^L L^k] for [n ≥ 1], then [T n ≤ K a^L L^(k+1)] for
    [n ≥ 1], with [K = T 0 + C]: in the step,
    [L^(k+1) - (L - 1)^(k+1) ≥ L^k]. *)
Lemma case2_digits_upper `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (ha : 0 < a) (b : nat) (hb : (2 <= b)%nat) (k : nat)
  (C : R) (hC : 0 ≤ C) (g T : nat -> R) (hT0 : 0 ≤ T 0%nat)
  (hT : forall n, T (S n) = a * T (S n / b)%nat + g (S n))
  (hg : forall m, g (S m) ≤ C * (pow a (digits b (S m)) * pow (INR (digits b (S m))) k))
  : {K : R & forall m,
       T (S m) ≤ K * (pow a (digits b (S m)) * pow (INR (digits b (S m))) (S k))}.
Proof.
  exists (T 0%nat + C).
  refine (nat_ind_strong (fun m => _) _). intros m IH.
  pose proof (hg m) as h1.
  rewrite hT. rewrite (digits_div b hb m) in h1 |- *.
  pose proof (nat_div_lt_self b (S m) hb _) as hlt.
  destruct (S m / b)%nat as [| j].
  - change (digits b 0) with 0%nat in h1 |- *. cbn in h1 |- *.
    rewrite Rplus_0_r, pow_1_l in h1 |- *. linarith.
  - pose proof (IH j (leq_pred' hlt)) as h2.
    set (L := digits b (S j)) in *.
    change (pow a (S L)) with (a * pow a L) in h1 |- *.
    change (INR (S L)) with (INR (1 + L)%nat) in h1 |- *.
    rewrite INR_add in h1 |- *.
    change (pow (INR 1 + INR L) (S k)) with ((INR 1 + INR L) * pow (INR 1 + INR L) k).
    change (pow (INR L) (S k)) with (INR L * pow (INR L) k) in h2.
    assert (e1 : INR 1 = 1) by (cbn; cring_paths). rewrite e1 in h1 |- *.
    pose proof (INR_le 0 L (leq_zero_l L)) as hx. change (INR 0) with 0 in hx.
    assert (hK : 0 ≤ T 0%nat + C) by linarith.
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ ha) (pow_le a L (Rlt_le_incl _ _ ha))) as hA.
    assert (hx1 : INR L ≤ 1 + INR L) by linarith.
    pose proof (pow_incr _ _ k hx hx1) as hQ.
    pose proof (pow_le (1 + INR L) k (Rle_trans _ _ _ hx hx1)) as hP.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha) h2) as h3.
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rmult_le_pos _ _ hK hA) hx) hQ) as h4.
    assert (hCK : C ≤ T 0%nat + C) by linarith.
    pose proof (Rmult_le_compat_r _ _ _ (Rmult_le_pos _ _ hA hP) hCK) as h5.
    linarith.
Qed.

(** [(x + 1)^(k+1) ≤ x^(k+1) + (k + 1) (x + 1)^k] for [x ≥ 0]. *)
Lemma pow_succ_step `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 ≤ x) (k : nat)
  : pow (x + 1) (S k) ≤ pow x (S k) + INR (S k) * pow (x + 1) k.
Proof.
  assert (e1 : INR 1 = 1) by (cbn; cring_paths).
  induction k as [| k IH].
  - cbn. linarith.
  - change (pow (x + 1) (S (S k))) with ((x + 1) * pow (x + 1) (S k)).
    change (pow x (S (S k))) with (x * pow x (S k)).
    change (INR (S (S k))) with (INR (1 + S k)%nat). rewrite INR_add, e1.
    assert (hx1 : 0 ≤ x + 1) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ hx1 IH) as h1.
    assert (hxx : x ≤ x + 1) by linarith.
    pose proof (pow_incr _ _ (S k) hx hxx) as h2.
    assert (e : INR (S k) * pow (x + 1) (S k) = INR (S k) * ((x + 1) * pow (x + 1) k))
      by reflexivity.
    linarith.
Qed.

(** If [a^L L^k ≤ M g n] from [N] on, then
    [a^L (L - L0)^(k+1) ≤ (k + 1) M T n] once [L ≥ L0 = digits b N]: an
    [n] with more digits than [N] is past [N], and [pow_succ_step]
    carries the step. *)
Lemma case2_digits_lower `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (ha : 0 < a) (b : nat) (hb : (2 <= b)%nat) (k : nat)
  (g T : nat -> R) (hg : forall n, 0 ≤ g n) (hT0 : 0 ≤ T 0%nat)
  (hT : forall n, T (S n) = a * T (S n / b)%nat + g (S n))
  (M : R) (hM : 0 ≤ M) (N : nat)
  (hlow : forall n, (N <= n)%nat -> pow a (digits b n) * pow (INR (digits b n)) k ≤ M * g n)
  (n : nat) (hn : (digits b N <= digits b n)%nat)
  : pow a (digits b n) * pow (INR (digits b n) - INR (digits b N)) (S k) ≤ INR (S k) * M * T n.
Proof.
  pose proof (Rlt_le_incl _ _ ha) as ha'.
  assert (e1 : INR 1 = 1) by (cbn; cring_paths).
  revert n hn. refine (nat_ind_strong (fun n => _) _). intros n IH hn.
  pose proof (INR_le 0 k (leq_zero_l k)) as hk. change (INR 0) with 0 in hk.
  assert (hk1 : 0 ≤ INR (S k)).
  { change (INR (S k)) with (INR (1 + k)%nat). rewrite INR_add, e1. linarith. }
  destruct (leq_dichotomy (S (digits b N)) (digits b n)) as [l | l].
  - destruct n as [| m]; [contradiction (not_lt_zero_r _ l) |].
    pose proof (hlow _ (leq_succ_l (digits_lt b hb N (S m) l))) as h1.
    rewrite (digits_div b hb m) in l, h1 |- *.
    pose proof (IH _ (nat_div_lt_self b (S m) hb _) (leq_pred' l)) as h2.
    rewrite hT.
    set (L := digits b (S m / b)%nat) in *.
    set (L0 := digits b N) in *.
    pose proof (INR_le _ _ (leq_pred' l)) as hLL.
    pose proof (INR_le 0 L0 (leq_zero_l L0)) as hL0. change (INR 0) with 0 in hL0.
    assert (hy : 0 ≤ INR L - INR L0) by linarith.
    assert (eS : INR (S L) = 1 + INR L).
    { change (INR (S L)) with (INR (1 + L)%nat). rewrite INR_add, e1. reflexivity. }
    assert (ey : INR (S L) - INR L0 = (INR L - INR L0) + 1) by (rewrite eS; cring_paths).
    rewrite ey.
    change (pow a (S L)) with (a * pow a L) in h1 |- *.
    pose proof (Rmult_le_pos _ _ ha' (pow_le a L ha')) as hA.
    pose proof (Rmult_le_compat_l _ _ _ hA (pow_succ_step _ hy k)) as h3.
    pose proof (Rmult_le_compat_l _ _ _ ha' h2) as h4.
    assert (hyS : INR L - INR L0 + 1 ≤ INR (S L)) by (rewrite eS; linarith).
    assert (hy1 : 0 ≤ INR L - INR L0 + 1) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hk1 hA) (pow_incr _ _ k hy1 hyS)) as h5.
    pose proof (Rmult_le_compat_l _ _ _ hk1 h1) as h6.
    linarith.
  - (* [L = L0]: the left side is [0]. *)
    assert (e : digits b n = digits b N) by exact (leq_antisym (leq_pred' l) hn).
    rewrite e.
    assert (e0 : INR (digits b N) - INR (digits b N) = 0) by cring_paths.
    rewrite e0. change (pow 0 (S k)) with (0 * pow 0 k).
    assert (ez : pow a (digits b N) * (0 * pow 0 k) = 0) by cring_paths.
    rewrite ez.
    exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ hk1 hM) (master_nonneg a ha' b hb g T hg hT0 hT n)).
Qed.

(** * 3. Case 2 *)

(** Case 2 in digit form: [g = Θ(a^L L^k)] gives [T = Θ(a^L L^(k+1))].
    Above, the [n] below the [O]'s threshold join [C] through the
    maximum of [g n / (a^L L^k)] there; below, [L ≥ 2 L0] gives
    [L ≤ 2 (L - L0)]. *)
Theorem master_case2_digits `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (ha : 0 < a) (b : nat) (hb : (2 <= b)%nat) (k : nat)
  (g T : nat -> R) (hg : forall n, 0 ≤ g n) (hT0 : 0 ≤ T 0%nat)
  (hT : forall n, T (S n) = a * T (S n / b)%nat + g (S n))
  (hTh : big_theta g (fun n => pow a (digits b n) * pow (INR (digits b n)) k))
  : big_theta T (fun n => pow a (digits b n) * pow (INR (digits b n)) (S k)).
Proof.
  pose proof (Rlt_le_incl _ _ ha) as ha'.
  assert (hI : forall n, 0 ≤ INR n) by (intros n; exact (INR_le 0 n (leq_zero_l n))).
  assert (hh : forall j n, 0 ≤ pow a (digits b n) * pow (INR (digits b n)) j)
    by (intros j n; exact (Rmult_le_pos _ _ (pow_le _ _ ha') (pow_le _ _ (hI _)))).
  assert (hpos : forall m, 0 < pow a (digits b (S m)) * pow (INR (digits b (S m))) k).
  { intros m. refine (Rmult_lt_0_compat _ _ (pow_lt _ _ ha) (pow_lt _ _ _)).
    rewrite (digits_div b hb m). exact (INR_S_pos _). }
  destruct hTh as [hO hOm].
  strip_truncations. destruct hO as [C e]. strip_truncations. destruct e as [N h].
  destruct hOm as [c e]. strip_truncations. destruct e as [N' h'].
  set (hk := fun n => pow a (digits b n) * pow (INR (digits b n)) k) in *.
  set (M0 := fold_range Rmax 0 (fun n => g n / hk n) N).
  assert (hM0 : 0 ≤ M0) by exact (fold_range_Rmax_nonneg _ _).
  assert (hg' : forall m, g (S m) ≤ (Rabs C + M0) * hk (S m)).
  { intros m. pose proof (hpos m) as hp. change (0 < hk (S m)) in hp.
    pose proof (Rmult_le_pos _ _ hM0 (Rlt_le_incl _ _ hp)) as hM.
    pose proof (Rmult_le_pos _ _ (Rabs_pos C) (Rlt_le_incl _ _ hp)) as hC.
    destruct (leq_dichotomy N (S m)) as [l | l].
    - pose proof (h _ l) as h1.
      rewrite (Rabs_pos_eq _ (hg _)), (Rabs_pos_eq _ (Rlt_le_incl _ _ hp)) in h1.
      change (g (S m) ≤ C * hk (S m)) in h1.
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hp) (Rle_abs C)).
      linarith.
    - pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hp)
                    (fold_range_Rmax_le (fun n => g n / hk n) N _ l)) as h1.
      assert (e : g (S m) / hk (S m) * hk (S m) = g (S m))
        by (cfield_paths; repeat split; positivity).
      change (g (S m) / hk (S m) * hk (S m) ≤ M0 * hk (S m)) in h1.
      rewrite e in h1. linarith. }
  assert (hCM : 0 ≤ Rabs C + M0) by (pose proof (Rabs_pos C); linarith).
  destruct (case2_digits_upper a ha b hb k (Rabs C + M0) hCM g T hT0 hT hg') as [K hK].
  assert (hlow : forall n, (N' <= n)%nat
                 -> pow a (digits b n) * pow (INR (digits b n)) k ≤ Rabs c * g n).
  { intros n hn. pose proof (h' n hn) as h1.
    rewrite (Rabs_pos_eq _ (hh k n)), (Rabs_pos_eq _ (hg n)) in h1.
    change (pow a (digits b n) * pow (INR (digits b n)) k ≤ c * g n) in h1.
    pose proof (Rmult_le_compat_r _ _ _ (hg n) (Rle_abs c)). linarith. }
  set (L0 := digits b N').
  split.
  - refine (big_o_intro _ _ K 1 (fun n hn => _)).
    destruct n as [| m]; [contradiction (not_lt_zero_r _ hn) |].
    rewrite (Rabs_pos_eq _ (master_nonneg a ha' b hb g T hg hT0 hT _)), (Rabs_pos_eq _ (hh _ _)).
    exact (hK m).
  - refine (big_o_intro _ _ (pow 2 (S k) * (INR (S k) * Rabs c)) (nat_pow b (L0 + L0))
              (fun n hn => _)).
    pose proof (digits_pow_lt b hb _ n hn) as hL.
    pose proof (case2_digits_lower a ha b hb k g T hg hT0 hT (Rabs c) (Rabs_pos c) N' hlow n
                  (leq_trans (leq_add_r L0 L0) (leq_succ_l hL))) as h1.
    rewrite (Rabs_pos_eq _ (master_nonneg a ha' b hb g T hg hT0 hT _)), (Rabs_pos_eq _ (hh _ _)).
    fold L0 in h1.
    pose proof (INR_le _ _ (leq_succ_l hL)) as h2. rewrite INR_add in h2.
    assert (h3 : INR (digits b n) ≤ 2 * (INR (digits b n) - INR L0)) by linarith.
    pose proof (pow_incr _ _ (S k) (hI _) h3) as h4. rewrite pow_mult_distrib in h4.
    assert (h0 : (0 : R) ≤ 2) by (pose proof Rlt_0_1; linarith).
    pose proof (Rmult_le_compat_l _ _ _ (pow_le a (digits b n) ha') h4) as h5.
    pose proof (Rmult_le_compat_l _ _ _ (pow_le 2 (S k) h0) h1) as h6.
    linarith.
Qed.

(** Theorem 22.4.2, case 2, for a natural [k]:
    [g = Θ(n^(log_b a) (ln n)^k)] gives
    [T = Θ(n^(log_b a) (ln n)^(k+1))]. *)
Theorem master_case2 `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) (ha : 0 < a) (b : nat) (hb : (2 <= b)%nat)
  (g T : nat -> R) (hg : forall n, 0 ≤ g n) (hT0 : 0 ≤ T 0%nat)
  (hT : forall n, T (S n) = a * T (S n / b)%nat + g (S n))
  (k : nat) (hTh : big_theta g (fun n => power (INR n) (crit_exp a b) * pow (ln (INR n)) k))
  : big_theta T (fun n => power (INR n) (crit_exp a b) * pow (ln (INR n)) (S k)).
Proof.
  refine (big_theta_trans _ _ _ (master_case2_digits a ha b hb k g T hg hT0 hT _)
            (big_theta_sym _ _ (scale_theta a ha b hb (S k)))).
  exact (big_theta_trans _ _ _ hTh (scale_theta a ha b hb k)).
Qed.
