(** A discrete Grönwall bound. If [h, z ≥ 0], the partial sums of [h]
    are at most [C] and [φ(t+1)² ≤ z(t) + h(t) φ(t) + φ(t)²], then
    [φ(T)² ≤ e^C (φ(0)² + C + Σ_{t<T} z(t))] ([discrete_gronwall]).
    As [φ ≤ 1 + φ²], the step gives [φ(t+1)² ≤ ψ(t) + (1 + h(t)) φ(t)²]
    with [ψ = z + h] ([gronwall_step]); as [1 + h ≤ e^h], induction
    gives [φ(T)² ≤ e^{Σ_{t<T} h(t)} (φ(0)² + Σ_{t<T} ψ(t))]
    ([gronwall_exp]), a closed form of the paper's iterated product
    [∏ (1 + h(t - m))].

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Lemma 15 (p. 29, proved in Appendix
    C.6, pp. 42-43); there with sums from [t = 1] and the constants
    [C₂ = (φ(1) + C) e^C], [C₃ = e^C], here from [t = 0] with
    [φ(0)²] in place of [φ(1)].

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.

Local Open Scope hierarchy_scope.

Section Gronwall.

  (** [φ(t+1)² ≤ (z(t) + h(t)) + (1 + h(t)) φ(t)²], as [φ ≤ 1 + φ²]. *)
  Lemma gronwall_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (phi h z : nat -> R) (hh : forall t, 0 ≤ h t)
      (hstep : forall t, phi (S t) * phi (S t) ≤ z t + h t * phi t + phi t * phi t) (t : nat)
    : phi (S t) * phi (S t) ≤ (z t + h t) + (1 + h t) * (phi t * phi t).
  Proof.
    pose proof (Rle_0_sqr (phi t - 1)) as q.
    assert (e : (phi t - 1) * (phi t - 1) = phi t * phi t - 2 * phi t + 1) by cring_paths.
    rewrite e in q.
    assert (k : phi t ≤ 1 + phi t * phi t) by (pose proof (Rle_0_sqr (phi t)); linarith).
    pose proof (Rmult_le_compat_l _ _ _ (hh t) k) as m.
    assert (e2 : h t * (1 + phi t * phi t) = h t + h t * (phi t * phi t)) by cring_paths.
    rewrite e2 in m.
    pose proof (hstep t).
    assert (e3 : (1 + h t) * (phi t * phi t) = phi t * phi t + h t * (phi t * phi t))
      by cring_paths.
    rewrite e3. linarith.
  Qed.

  (** [φ(T)² ≤ e^{Σ_{t<T} h(t)} (φ(0)² + Σ_{t<T} (z(t) + h(t)))]. *)
  Lemma gronwall_exp `{lem : ExcludedMiddle} `{ua : Univalence}
      (phi h z : nat -> R) (hh : forall t, 0 ≤ h t) (hz : forall t, 0 ≤ z t)
      (hstep : forall t, phi (S t) * phi (S t) ≤ z t + h t * phi t + phi t * phi t) (T : nat)
    : phi T * phi T
      ≤ exp (sum_range h T) * (phi 0%nat * phi 0%nat + sum_range (fun t => z t + h t) T).
  Proof.
    induction T as [|T IH].
    - change (phi 0%nat * phi 0%nat ≤ exp 0 * (phi 0%nat * phi 0%nat + 0)).
      rewrite exp_0.
      assert (e : 1 * (phi 0%nat * phi 0%nat + 0) = phi 0%nat * phi 0%nat) by cring_paths.
      rewrite e. apply Rle_refl.
    - rewrite !sum_range_succ.
      rewrite exp_plus.
      set (E := exp (sum_range h T)) in *.
      set (B := phi 0%nat * phi 0%nat + sum_range (fun t => z t + h t) T) in *.
      assert (B0 : 0 ≤ B).
      { pose proof (Rle_0_sqr (phi 0%nat)).
        pose proof (sum_range_nonneg (fun t => z t + h t) T
          (fun i _ => ltac:(pose proof (hz i); pose proof (hh i); linarith))).
        unfold B. linarith. }
      assert (E1 : 1 ≤ E).
      { pose proof (exp_ineq1_le (sum_range h T)).
        pose proof (sum_range_nonneg h T (fun i _ => hh i)). unfold E. linarith. }
      pose proof (exp_ineq1_le (h T)) as x1.
      set (F := exp (h T)) in *.
      pose proof (gronwall_step phi h z hh hstep T) as st.
      assert (p0 : 0 ≤ 1 + h T) by (pose proof (hh T); linarith).
      pose proof (Rmult_le_compat_l _ _ _ p0 IH) as m1.
      assert (EB : 0 ≤ E * B) by (apply Rmult_le_pos; [linarith | exact B0]).
      pose proof (Rmult_le_compat_r _ _ _ EB x1) as m2.
      assert (F1 : 1 ≤ F) by (pose proof (hh T); linarith).
      assert (q : 0 ≤ (E * F - 1) * (z T + h T)).
      { apply Rmult_le_pos.
        - assert (E0 : 0 ≤ E) by linarith.
          pose proof (Rmult_le_compat_l _ _ _ E0 F1).
          assert (E * 1 = E) by cring_paths. linarith.
        - pose proof (hz T); pose proof (hh T); linarith. }
      assert (e2 : E * F * (phi 0%nat * phi 0%nat
                             + (sum_range (fun t => z t + h t) T + (z T + h T)))
                   = F * (E * B) + (E * F - 1) * (z T + h T) + (z T + h T))
        by (unfold B; cring_paths).
      rewrite e2. linarith.
  Qed.

  (** Lemma 15: [φ(T)² ≤ e^C (φ(0)² + C + Σ_{t<T} z(t))]. *)
  Theorem discrete_gronwall `{lem : ExcludedMiddle} `{ua : Univalence}
      (phi h z : nat -> R) (hh : forall t, 0 ≤ h t) (hz : forall t, 0 ≤ z t)
      (hstep : forall t, phi (S t) * phi (S t) ≤ z t + h t * phi t + phi t * phi t)
      (C : R) (hC : forall T, sum_range h T ≤ C) (T : nat)
    : phi T * phi T ≤ exp C * (phi 0%nat * phi 0%nat + C + sum_range z T).
  Proof.
    pose proof (gronwall_exp phi h z hh hz hstep T) as g.
    assert (e : sum_range (fun t => z t + h t) T = sum_range z T + sum_range h T)
      by exact (fold_range_op z h T).
    rewrite e in g.
    pose proof (hC T) as c.
    pose proof (sum_range_nonneg h T (fun i _ => hh i)) as h0.
    pose proof (sum_range_nonneg z T (fun i _ => hz i)) as z0.
    pose proof (Rle_0_sqr (phi 0%nat)) as p0.
    pose proof (exp_le _ _ c) as x.
    assert (B0 : 0 ≤ phi 0%nat * phi 0%nat + (sum_range z T + sum_range h T)) by linarith.
    pose proof (Rmult_le_compat_r _ _ _ B0 x) as m1.
    assert (m2 : phi 0%nat * phi 0%nat + (sum_range z T + sum_range h T)
                 ≤ phi 0%nat * phi 0%nat + C + sum_range z T) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos C)) m2) as m3.
    linarith.
  Qed.

End Gronwall.

(** The constant sequence [φ = 1] with [h = z = 0] and [C = 0]: the
    bound reads [1 ≤ e⁰ (1 + 0 + 0)]. *)
Example discrete_gronwall_const `{lem : ExcludedMiddle} `{ua : Univalence} (T : nat)
  : (1 : R) * 1 ≤ exp 0 * (1 * 1 + 0 + sum_range (fun _ : nat => (0 : R)) T).
Proof.
  refine (discrete_gronwall (fun _ => 1) (fun _ => 0) (fun _ => 0)
            (fun _ => Rle_refl _) (fun _ => Rle_refl _) _ 0 _ T).
  - intro t. apply Rle_of_eq. cring_paths.
  - intro n. rewrite (sum_range_zeros _ n (fun _ _ => idpath)). apply Rle_refl.
Qed.
