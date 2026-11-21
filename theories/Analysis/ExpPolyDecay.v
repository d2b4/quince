(** Polynomials are beaten by the exponential. From the functional
    equation, [exp (n x) = (exp x)^n]; with [1 + x ≤ exp x] at
    [y / (k + 1)] this gives [(y / (k + 1))^(k + 1) ≤ exp y] for
    [y ≥ 0]. Hence for [λ > 0] and [x > 0],
    [x^k exp (- λ x) ≤ 1 / (q^(k + 1) x)] with [q = λ / (k + 1)], so
    [x^k exp (- λ x)] tends to zero as [x] grows, with an explicit
    threshold; so does [(x^k + c) exp (- λ x)] for [c ≥ 0].

    Original; over the axioms of Analysis/Exp.

    Contents:
    1. Powers of the exponential
    2. The decay of [x^k exp (- λ x)]

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean Pow MinMax.
From Quince.Analysis Require Import Exp.
Local Open Scope hierarchy_scope.

(** * 1. Powers of the exponential *)

Lemma exp_nat_mult `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (x : R) : exp (INR n * x) = pow (exp x) n.
Proof.
  induction n as [| n IH].
  - rewrite pow_0. refine (ap exp _ @ exp_0). change (0 * x = 0 :> R). cring_paths.
  - rewrite pow_S, <- IH. refine (ap exp _ @ exp_plus _ _).
    change ((1 + INR n) * x = x + INR n * x). cring_paths.
Qed.

Lemma exp_ge_pow `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) (k : nat) (hy : 0 ≤ y) : pow (y / INR (S k)) (S k) ≤ exp y.
Proof.
  pose proof (INR_S_pos k) as p.
  pose proof (Rmult_le_pos _ _ hy (Rlt_le_incl _ _ (Rinv_pos _ p))) as q0.
  assert (e : exp y = pow (exp (y / INR (S k))) (S k)).
  { refine (ap exp _ @ exp_nat_mult (S k) _). cfield_paths. exact (Rlt_neq _ p). }
  rewrite e. refine (pow_incr _ _ _ q0 _).
  exact (Rle_trans _ _ _ (Rle_rewrite_r (Rplus_comm _ _) (Rle_plus_nonneg _ 1
           (Rlt_le_incl _ _ Rlt_0_1))) (exp_ineq1_le _)).
Qed.

(** * 2. The decay of [x^k exp (- λ x)] *)

Section Decay.

  Context (lam : R) (hl : 0 < lam) (k : nat).

  Definition decay_rate `{lem : ExcludedMiddle} `{ua : Univalence}
      : R := pow (lam / INR (S k)) (S k).

  Example decay_rate_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
      : decay_rate = pow (lam / INR (S k)) (S k) := idpath.

  Lemma decay_rate_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < decay_rate.
  Proof. exact (pow_lt _ _ (Rdiv_pos _ _ hl (INR_S_pos k))). Qed.

  Lemma poly_exp_bound `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 < x)
    : pow x k * exp (- (lam * x)) ≤ / (decay_rate * x).
  Proof.
    pose proof (INR_S_pos k) as p. pose proof decay_rate_pos as dp.
    pose proof (pow_lt x k hx) as pk.
    assert (e : pow ((lam * x) / INR (S k)) (S k) = decay_rate * x * pow x k).
    { assert (e0 : lam * x / INR (S k) = lam / INR (S k) * x).
      { cfield_paths. exact (Rlt_neq _ p). }
      rewrite e0, pow_mult_distrib, (pow_S x k). unfold decay_rate. cring_paths. }
    pose proof (exp_ge_pow (lam * x) k (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hl hx))) as g.
    rewrite e in g.
    pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ dp hx) pk) as dp'.
    rewrite exp_Ropp.
    refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pk)
              (Rinv_le_contravar _ _ dp' g))).
    cfield_paths; repeat split; apply Rlt_neq; assumption.
  Qed.

  Theorem poly_exp_decay `{lem : ExcludedMiddle} `{ua : Univalence} (eps : R) (he : 0 < eps)
    : {B : R & prod (0 < B) (forall x, B ≤ x -> pow x k * exp (- (lam * x)) < eps)}.
  Proof.
    pose proof decay_rate_pos as dp. pose proof (Rmult_lt_0_compat _ _ dp he) as de.
    pose proof (Rinv_pos _ de) as ide.
    exists (/ (decay_rate * eps) + 1).
    pose proof (Rlt_trans _ _ _ ide (Rlt_plus_pos _ 1 Rlt_0_1)) as B0.
    refine (B0, fun x hx => _).
    pose proof (Rlt_le_trans _ _ _ B0 hx) as x0.
    refine (Rle_lt_trans _ _ _ (poly_exp_bound x x0) _).
    pose proof (Rlt_le_trans _ _ _ (Rlt_plus_pos _ 1 Rlt_0_1) hx) as hx'.
    refine (Rlt_rewrite_r _ (Rinv_lt_contravar _ _ (Rmult_lt_0_compat _ _ dp ide)
                               (Rmult_lt_compat_l _ _ _ dp hx'))).
    pose proof Rlt_0_1 as one. cfield_paths; repeat split; apply Rlt_neq; assumption.
  Qed.

  Corollary poly_plus_exp_decay `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (hc : 0 ≤ c) (eps : R) (he : 0 < eps)
    : {B : R & prod (0 < B) (forall x, B ≤ x -> (pow x k + c) * exp (- (lam * x)) < eps)}.
  Proof.
    pose proof (Rle_lt_trans _ _ _ hc (Rlt_plus_pos c 1 Rlt_0_1)) as c0.
    pose proof (Rlt_rewrite_r (Rplus_comm _ _) c0 : 0 < 1 + c) as c1.
    destruct (poly_exp_decay (eps / (1 + c)) (Rdiv_pos _ _ he c1)) as [B0 [_ hB0]].
    exists (Rmax B0 1). refine (Rlt_le_trans _ _ _ Rlt_0_1 (Rmax_r _ _), fun x hx => _).
    pose proof (pow_R1_Rle x k (Rle_trans _ _ _ (Rmax_r _ _) hx)) as p1.
    pose proof (Rlt_le_incl _ _ (exp_pos (- (lam * x)))) as e0.
    refine (Rle_lt_trans _ ((1 + c) * (pow x k * exp (- (lam * x)))) _ _ _).
    - refine (Rle_rewrite_r (y := (pow x k + c * pow x k) * exp (- (lam * x))) _ _); [cring_paths |].
      refine (Rmult_le_compat_r _ _ _ e0 (Rplus_le_compat_l _ _ _ _)).
      exact (Rle_rewrite_l (Rmult_1_r c) (Rmult_le_compat_l _ _ _ hc p1)).
    - refine (Rlt_rewrite_r _ (Rmult_lt_compat_l _ _ _ c1 (hB0 x (Rle_trans _ _ _ (Rmax_l _ _) hx)))).
      cfield_paths. exact (Rlt_neq _ c1).
  Qed.

End Decay.
