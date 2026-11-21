(** The deterministic core of Tsitsiklis's theorem 3: the induction on
    the bounds [Dₖ] in its proof, with lemma 8 (Machine Learning 16,
    1994, pp. 195-196). Over a finite
    index set, let [x_{t+1}(i) = (1 - αₜ(i)) xₜ(i) + βₜ(i) (Fₜ(i) + wₜ(i))]
    with [|Fₜ(i)| ≤ ρ ‖xₜ‖], [0 < ρ < 1], [0 ≤ β ≤ α ≤ 1], [Σ αₜ(i)]
    divergent, and the runs of the noise from 0 tending to 0. If every
    [|xₜ(i)| ≤ D] from some time on, then by lemma 2
    ([MDP/TsitsiklisStarts]) the runs restarted late are below [ρεD],
    and the sandwich of [MDP/TsitsiklisSandwich], with the drift below
    [ρD], puts every [|xₜ(i)|] below [ρ (1 + 2ε) D] from a later time.
    With [ε = (1 - ρ)/(4ρ)] the factor is [(1 + ρ)/2 < 1], so bounded
    iterates tend to 0. Example: the comparison sequence after one step
    with [α = β = 1].

    Re-proved from FormalML QLearn/Tsitsiklis (the induction on the
    bounds [D k] inside [Tsitsiklis3_beta_pos] and
    [Tsitsiklis3_beta_pos_Jaakkola_alpha_beta]; lines 6255-6853 and
    6854-7463 read; the module names no author; IBM's FormalML project).
    Changes: one realization of the process, deterministic, in place of
    almost-sure statements with random times; the times merely exist,
    combined over the finitely many coordinates by finite choice; the
    margin [ε = (1 - ρ)/(4ρ)] rather than [(1/ρ - 1)/3]; the bound [D]
    the same at every point rather than a random [D0].

    Contents:
    1. The comparison sequence and the factor
    2. The bounds shrink by the factor
    3. Convergence to 0

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Tsitsiklis (the induction on the
    bounds `D k` inside `Tsitsiklis3_beta_pos` and
    `Tsitsiklis3_beta_pos_Jaakkola_alpha_beta`, lines 6255-7463 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 11973 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core
  Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes Counting.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist MinMax Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra PowLimit
  ProductDivergent HarmonicSeries.
From Quince.MDP Require Import TsitsiklisSandwich TsitsiklisStarts.

Local Open Scope hierarchy_scope.

(** * 1. The comparison sequence and the factor *)

(** [Y₀ = D], [Y_{t+1} = (1 - αₜ) Yₜ + βₜ b D]. *)
Fixpoint ts_cmp (alpha beta : nat -> R) (b D : R) (t : nat) : R
  := match t with
     | 0%nat => D
     | S t => (1 - alpha t) * ts_cmp alpha beta b D t + beta t * (b * D)
     end.

Example ts_cmp_one `{ua : Univalence} (b D : R) : ts_cmp (fun _ => 1) (fun _ => 1) b D 1 = b * D.
Proof. change ((1 - 1) * D + 1 * (b * D) = b * D). cring_paths. Qed.

(** The margin [ε = (1 - ρ)/(4ρ)], so that [ρ (1 + 2ε) = (1 + ρ)/2]. *)
Definition ts_margin `{lem : ExcludedMiddle} `{ua : Univalence}
    (rho : R) : R := (1 - rho) / (4 * rho).

Section Factor.
  Context (rho : R) (hr0 : 0 < rho) (hr1 : rho < 1).

  Lemma ts_margin_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < ts_margin rho.
  Proof.
    unfold ts_margin. apply Rmult_lt_0_compat; [linarith |].
    apply Rinv_pos. pose proof (Rmult_lt_0_compat 4 rho ltac:(linarith) hr0). exact X.
  Qed.

  Lemma ts_margin_factor `{lem : ExcludedMiddle} `{ua : Univalence}
      : rho * (1 + 2 * ts_margin rho) = (1 + rho) / 2.
  Proof.
    unfold ts_margin. cfield_paths.
    repeat split; apply Rlt_neq; first [assumption | linarith].
  Qed.
End Factor.

(** * 2. The bounds shrink by the factor *)

Section Contract.
  Context {I : Type} `{Finite I} (x alpha beta w Fx : nat -> I -> R) (W : I -> nat -> nat -> R)
    (nrm : nat -> R) (rho : R) (hr0 : 0 < rho) (hr1 : rho < 1) (ha0 : forall t i, 0 ≤ alpha t i)
    (ha1 : forall t i, alpha t i ≤ 1) (hb0 : forall t i, 0 ≤ beta t i)
    (hba : forall t i, beta t i ≤ alpha t i)
    (hdiv : forall i, cv_infty (sum_range (fun t => alpha t i)))
    (hW0 : forall i t0, W i 0%nat t0 = 0).

  Local Notation eps := (ts_margin rho).

  (** From a time after which every [|xₜ(i)| ≤ D], a later one after which every
      [|xₜ(i)| ≤ ρ (1 + 2ε) D]. *)
  Theorem bound_shrinks `{lem : ExcludedMiddle} `{ua : Univalence}
      (hx : forall t i, x (S t) i = (1 - alpha t i) * x t i + beta t i * (Fx t i + w t i))
      (hF : forall t i, Rabs (Fx t i) ≤ rho * nrm t)
      (hnrm : forall t c, 0 ≤ c -> (forall i, Rabs (x t i) ≤ c) -> nrm t ≤ c)
      (hW : forall i t0 t, W i (S t) t0 = (1 - alpha (t + t0)%nat i) * W i t t0
                                        + beta (t + t0)%nat i * w (t + t0)%nat i)
      (hc : forall i, Un_cv (fun n => W i n 0%nat) 0) (D : R) (hD : 0 < D)
    (hN : merely {N : nat & forall t i, (N <= t)%nat -> Rabs (x t i) ≤ D})
    : merely {N : nat & forall t i, (N <= t)%nat -> Rabs (x t i) ≤ rho * (1 + 2 * eps) * D}.
  Proof.
    pose proof (ts_margin_pos rho hr0 hr1) as he.
    assert (hpos : 0 < rho * eps * D) by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat |]; assumption).
    pose proof (tsitsiklis_lemma2_finite W alpha beta w hW0 hW ha0 ha1 hc _ hpos) as hT.
    strip_truncations. destruct hN as [N hN], hT as [T hT].
    set (tau := (N + T)%nat).
    assert (hF' : forall t i, (N <= t)%nat -> Rabs (Fx t i) ≤ rho * D).
    { intros t i ht. refine (Rle_trans _ _ _ (hF t i) _). apply Rmult_le_compat_l; [linarith |].
      exact (hnrm t D (Rlt_le_incl _ _ hD) (fun j => hN t j ht)). }
    assert (hi : forall i, merely {Ni : nat & forall t, (Ni <= t)%nat
                                     -> Rabs (x (t + tau)%nat i) ≤ rho * (1 + 2 * eps) * D}).
    { intros i.
      refine (sandwich_eventually (fun t => x (t + tau)%nat i)
                (ts_cmp (fun t => alpha (t + tau)%nat i) (fun t => beta (t + tau)%nat i) rho D)
                (fun t => W i t tau) (fun t => alpha (t + tau)%nat i) (fun t => beta (t + tau)%nat i)
                (fun t => w (t + tau)%nat i) rho D idpath (hW0 i tau) (fun t => ha1 _ i)
                (fun t => hW i tau t) (fun t => idpath) (hN tau i (leq_add_r N T))
                (fun t => ha0 _ i) (fun t => hba _ i) (cv_infty_shift_r _ tau (hdiv i)) _ _ hr0 hD eps he _).
      - intros t. change (x (S (t + tau)) i ≤ (1 - alpha (t + tau)%nat i) * x (t + tau)%nat i
                           + beta (t + tau)%nat i * (rho * D + w (t + tau)%nat i)).
        rewrite hx. pose proof (Rle_abs (Fx (t + tau)%nat i)).
        pose proof (hF' (t + tau)%nat i (leq_trans (leq_add_r N T) (leq_add_l (N + T) t))).
        pose proof (Rmult_le_compat_l _ _ _ (hb0 (t + tau)%nat i)
                      (ltac:(linarith) : Fx (t + tau)%nat i + w (t + tau)%nat i ≤ rho * D + w (t + tau)%nat i)).
        linarith.
      - intros t. change ((1 - alpha (t + tau)%nat i) * x (t + tau)%nat i
                           + beta (t + tau)%nat i * (- (rho * D) + w (t + tau)%nat i) ≤ x (S (t + tau)) i).
        rewrite hx. pose proof (Rle_abs (- Fx (t + tau)%nat i)). rewrite Rabs_Ropp in X.
        pose proof (hF' (t + tau)%nat i (leq_trans (leq_add_r N T) (leq_add_l (N + T) t))).
        pose proof (Rmult_le_compat_l _ _ _ (hb0 (t + tau)%nat i)
                      (ltac:(linarith) : - (rho * D) + w (t + tau)%nat i ≤ Fx (t + tau)%nat i + w (t + tau)%nat i)).
        linarith.
      - apply tr. exists 0%nat. intros t _. exact (hT i tau t (leq_add_l T N)). }
    pose proof (finite_choice _ (fun i => tt) hi) as hc'. strip_truncations.
    pose proof (finite_nat_bound (fun i => (hc' i).1)) as hb. strip_truncations. destruct hb as [K hK].
    apply tr. exists (K + tau)%nat. intros t i ht.
    pose proof ((hc' i).2 (t - tau)%nat (leq_trans (hK i) (leq_moveL_nV tau ht))) as h.
    rewrite (nat_add_sub_l_cancel (leq_trans (leq_add_l tau K) ht)) in h. exact h.
  Qed.

  (** * 3. Convergence to 0 *)

  (** Bounded iterates tend to 0 in every coordinate. *)
  Theorem contract_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (hx : forall t i, x (S t) i = (1 - alpha t i) * x t i + beta t i * (Fx t i + w t i))
      (hF : forall t i, Rabs (Fx t i) ≤ rho * nrm t)
      (hnrm : forall t c, 0 ≤ c -> (forall i, Rabs (x t i) ≤ c) -> nrm t ≤ c)
      (hW : forall i t0 t, W i (S t) t0 = (1 - alpha (t + t0)%nat i) * W i t t0
                                        + beta (t + t0)%nat i * w (t + t0)%nat i)
      (hc : forall i, Un_cv (fun n => W i n 0%nat) 0)
      (hbd : merely {c : R & forall t i, Rabs (x t i) ≤ c}) (i : I)
    : Un_cv (fun t => x t i) 0.
  Proof.
    intros r hr. strip_truncations. destruct hbd as [c hc0].
    set (c0 := Rmax c 1). set (q := rho * (1 + 2 * eps)).
    assert (hc1 : 0 < c0) by exact (Rlt_le_trans _ _ _ Rlt_0_1 (Rmax_r _ _)).
    assert (hq0 : 0 < q).
    { pose proof (ts_margin_pos rho hr0 hr1). apply Rmult_lt_0_compat; [exact hr0 | linarith]. }
    assert (hq1 : q < 1) by (unfold q; rewrite (ts_margin_factor rho hr0 hr1); linarith).
    assert (hk : forall k, merely {N : nat & forall t i, (N <= t)%nat -> Rabs (x t i) ≤ c0 * pow q k}).
    { intros k. induction k as [| k IH].
      - apply tr. exists 0%nat. intros t j _. change (Rabs (x t j) ≤ c0 * 1).
        assert (e : c0 * 1 = c0) by cring_paths. rewrite e. exact (Rle_trans _ _ _ (hc0 t j) (Rmax_l _ _)).
      - assert (p : 0 < c0 * pow q k) by exact (Rmult_lt_0_compat _ _ hc1 (pow_lt _ k hq0)).
        refine (Trunc_functor (-1) _ (bound_shrinks hx hF hnrm hW hc _ p IH)). intros [N hN]. exists N. intros t j ht.
        change (Rabs (x t j) ≤ c0 * (q * pow q k)).
        assert (e : c0 * (q * pow q k) = rho * (1 + 2 * eps) * (c0 * pow q k)) by (unfold q; cring_paths).
        rewrite e. exact (hN t j ht). }
    pose proof (CV_scal c0 _ _ (pow_lt_1_zero_pos q hq0 hq1) r hr) as hK. strip_truncations.
    destruct hK as [K hK]. pose proof (hK K (leq_refl K)) as hK'.
    assert (e0 : c0 * 0 = 0) by cring_paths. rewrite e0 in hK'. unfold Rdist in hK'.
    assert (e1 : c0 * pow q K - 0 = c0 * pow q K) by cring_paths. rewrite e1 in hK'.
    rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hc1 (pow_lt _ K hq0)))) in hK'.
    refine (Trunc_functor (-1) _ (hk K)). intros [N hN]. exists N. intros t ht. unfold Rdist.
    assert (e2 : x t i - 0 = x t i) by cring_paths. rewrite e2. exact (Rle_lt_trans _ _ _ (hN t i ht) hK').
  Qed.
End Contract.
