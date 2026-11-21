(** Limits in [C] of products and of reciprocals of a map with a non-zero
    limit, with the local bound and the lower bound they rest on.

    Original, following Analysis/FunctionLimits. M. Beck, G. Marchesi,
    D. Pixton and L. Sabalka, A First Course in Complex Analysis, edition
    1.6 (August 2025), Proposition 2.1.6 (p. 24), read on the rendered
    page, with the domain every point other than [z0]: (b) as the book
    states it, and (c) only for [f = 1], the reciprocal; quotients are not
    stated. The proofs are written against Reals/.

    Contents:
    1. Local bounds and products
    2. Reciprocals

    Layer: Complex.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations Field CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra Complex ComplexModulus.
From Quince.Complex Require Import CLimit.
Local Open Scope hierarchy_scope.

(** * 1. Local bounds and products *)

Lemma C_limit_bounded `{lem : ExcludedMiddle} `{ua : Univalence} (f : C -> C) (z0 l : C)
  : C_limit f z0 l -> Cnear z0 (fun z => Cmod (f z) ≤ Cmod l + 1).
Proof.
  intro Hf. refine (Cnear_mono _ _ _ (fun z H => _) (Hf 1 Rlt_0_1)).
  cbn beta in H. pose proof (Cmod_triang_inv (f z) l). linarith.
Qed.

Lemma C_limit_mult `{lem : ExcludedMiddle} `{ua : Univalence} (f g : C -> C) (z0 l m : C)
  : C_limit f z0 l -> C_limit g z0 m -> C_limit (fun z => f z * g z) z0 (l * m).
Proof.
  intros Hf Hg eps Heps.
  pose proof (Cmod_plus_1_pos l) as HM.
  pose proof (Cmod_plus_1_pos m) as HN.
  pose proof (Rhalf_pos eps Heps) as H2. pose proof (Rhalf_sum eps) as S.
  refine (Cnear_mono _ _ _ (fun z H => _)
            (Cnear_and _ _ _ (C_limit_bounded g z0 m Hg)
               (Cnear_and _ _ _ (Hf (eps / 2 / (Cmod m + 1)) (Rdiv_pos _ _ H2 HN))
                  (Hg (eps / 2 / (Cmod l + 1)) (Rdiv_pos _ _ H2 HM))))).
  destruct H as [Hb [H1 H3]].
  assert (e : f z * g z - l * m = g z * (f z - l) + l * (g z - m)) by cring_paths.
  rewrite e.
  pose proof (Cmod_triangle (g z * (f z - l)) (l * (g z - m))).
  rewrite !Cmod_mult in *.
  pose proof (Rmult_bound_lt _ _ _ _ HN Hb (Cmod_nonneg _) H1) as A.
  assert (Hl : Cmod l ≤ Cmod l + 1) by (pose proof Rlt_0_1; linarith).
  pose proof (Rmult_bound_lt _ _ _ _ HM Hl (Cmod_nonneg _) H3) as B.
  linarith.
Qed.

Example C_limit_Ci `{lem : ExcludedMiddle} `{ua : Univalence}
  (z0 : C) : C_limit (fun z => Ci * z) z0 (Ci * z0).
Proof. exact (C_limit_mult _ _ _ _ _ (C_limit_const Ci z0) (C_limit_id z0)). Qed.

(** * 2. Reciprocals *)

(** Near a non-zero limit a map stays above half its modulus. *)
Lemma C_limit_away `{lem : ExcludedMiddle} `{ua : Univalence} (g : C -> C) (z0 m : C) (ne : m <> 0)
  : C_limit g z0 m -> Cnear z0 (fun z => Cmod m / 2 < Cmod (g z)).
Proof.
  intro Hg. pose proof (Rhalf_pos _ (Cmod_pos m ne)) as H2.
  refine (Cnear_mono _ _ _ (fun z H => _) (Hg _ H2)).
  pose proof (Rhalf_sum (Cmod m)) as S.
  assert (e : m = - (g z - m) + g z) by cring_paths.
  pose proof (Rle_rewrite_l (ap Cmod e^) (Cmod_triangle (- (g z - m)) (g z))) as T.
  cbn beta in H. rewrite Cmod_neg in T. linarith.
Qed.

Lemma Cinv_diff `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : C) (na : a <> 0) (nb : b <> 0) : / a - / b = - (a - b) * (/ a * / b).
Proof.
  pose proof (decfield_mult_inv a na) as ea. pose proof (decfield_mult_inv b nb) as eb.
  transitivity (/ a * (b * / b) - / b * (a * / a)).
  - rewrite ea, eb. cring_paths.
  - cring_paths.
Qed.

Lemma C_limit_inv `{lem : ExcludedMiddle} `{ua : Univalence} (g : C -> C) (z0 m : C) (ne : m <> 0)
  : C_limit g z0 m -> C_limit (fun z => / g z) z0 (/ m).
Proof.
  intros Hg eps Heps.
  pose proof (Cmod_pos m ne) as Pm.
  pose proof (Rhalf_pos _ Pm) as P2.
  pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ P2 Pm) Heps) as Pd.
  refine (Cnear_mono _ _ _ (fun z H => _) (Cnear_and _ _ _ (C_limit_away g z0 m ne Hg) (Hg _ Pd))).
  destruct H as [Ha Hb].
  assert (ng : g z <> 0).
  { intro p. rewrite p, Cmod_0 in Ha. exact (Rlt_asym _ _ P2 Ha). }
  rewrite (Cinv_diff _ _ ng ne), !Cmod_mult, Cmod_neg, (Cmod_inv _ ng), (Cmod_inv _ ne).
  pose proof (Cmod_pos _ ng) as Pg.
  assert (Pk : 0 < Cmod m / 2 * Cmod m) by exact (Rmult_lt_0_compat _ _ P2 Pm).
  assert (Pgm : 0 < Cmod (g z) * Cmod m) by exact (Rmult_lt_0_compat _ _ Pg Pm).
  assert (Hk : Cmod m / 2 * Cmod m < Cmod (g z) * Cmod m) by exact (Rmult_lt_compat_r _ _ _ Pm Ha).
  assert (e1 : Cmod (g z - m) * (/ Cmod (g z) * / Cmod m) = Cmod (g z - m) / (Cmod (g z) * Cmod m)).
  { cfield_lra. }
  rewrite e1.
  refine (Rle_lt_trans _ (Cmod (g z - m) / (Cmod m / 2 * Cmod m)) _ _ _).
  - apply Rmult_le_compat_l; [exact (Cmod_nonneg _) |].
    apply Rlt_le_incl. apply Rinv_lt_contravar; [exact Pk | exact Hk].
  - assert (e2 : forall k : R, 0 < k -> k * eps / k = eps) by (intros k pk; cfield_lra).
    exact (Rlt_rewrite_r (e2 _ Pk) (Rmult_lt_compat_r _ _ _ (Rinv_pos _ Pk) Hb)).
Qed.
