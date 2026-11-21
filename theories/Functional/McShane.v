(** The McShane extension: a linear functional on a subspace [W] of a
    real normed space, dominated there by [c · ‖·‖], extends to the whole
    space by

      [Φ v = sup_{w ∈ W} (φ w − c ‖w − v‖)],

    a supremum, so no approximating sequence is chosen. [Φ] agrees with
    [φ] on [W], is [c]-Lipschitz, is dominated by [c · ‖·‖], and is
    linear when [W] is dense, being linear on [W] and continuous.

    Written here, as a step to the Hahn–Banach theorem for separable
    spaces without the Axiom of Choice, which Axler, *Measure,
    Integration & Real Analysis* (2020), exercise 6D.17, p. 183, asks
    for; the formula is McShane's extension of a Lipschitz function,
    named from memory, and no work of McShane's was read.

    Contents:
    1. The extension
    2. Agreement, the Lipschitz bound and domination
    3. Linearity over a dense subspace
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Monoid Group CRingTactic.
From Quince.Reals Require Import Derived Inequalities Abs AbsTriangle Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module Subgroup Submodule ModuleHom.
From Quince.Functional Require Import Normed NormedInstances HahnBanachStep.

Local Open Scope hierarchy_scope.

Section McShane.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (nrm : V -> R) `{!IsNormed V nrm}
    (c : R) (hc : 0 ≤ c) (W : V -> Type) `{!IsSubmodule (R := R) W} (phi : V -> R)
    (lp : linear_on W phi) (dp : dominated_on nrm c W phi).

  (** * 1. The extension *)

  Lemma linear_on_zero_at : phi 0 = 0.
  Proof.
    refine (ap phi (scalar_zero_l 0)^ @ _).
    refine (linear_on_scalar W phi lp 0 0 (subgroup_unit W) @ _). cring_paths.
  Qed.

  (** [φ w − φ w' ≤ c ‖w − w'‖] on [W]. *)
  Lemma linear_on_lipschitz (w w' : V) (hw : W w) (hw' : W w')
    : phi w - phi w' ≤ c * nrm (w - w').
  Proof.
    rewrite <- (linear_on_minus W phi lp w w' hw hw').
    pose proof (Rle_abs (phi (w - w'))).
    pose proof (dp _ (subgroup_op W _ _ hw (subgroup_inv W _ hw'))). linarith.
  Qed.

  (** Any two of the values whose supremum is [Φ v] are below a bound
      read off a third. *)
  Lemma mcshane_gap (v w w' : V) (hw : W w) (hw' : W w')
    : phi w - c * nrm (w - v) ≤ phi w' + c * nrm (w' - v).
  Proof.
    pose proof (linear_on_lipschitz w w' hw hw') as b1.
    pose proof (normed_minus_split Rabs nrm w v w') as b2.
    rewrite (normed_minus_sym Rabs nrm v w') in b2.
    pose proof (Rmult_le_compat_l _ _ _ hc b2) as b3.
    linarith.
  Qed.

  Definition mcshane_set (v : V) (r : R) : HProp
    := Build_HProp (merely {w : V & prod (W w) (r = phi w - c * nrm (w - v))}).

  Lemma mcshane_bound (v : V) : bound (mcshane_set v).
  Proof.
    refine (tr (phi 0 + c * nrm (0 - v); _)). intros r. apply Trunc_rec.
    intros [w [hw e]]. rewrite e. exact (mcshane_gap v w 0 hw (subgroup_unit W)).
  Qed.

  Lemma mcshane_inhabited (v : V) : merely {r : R & mcshane_set v r}.
  Proof.
    exact (tr (_; tr (0; (subgroup_unit W, idpath)))).
  Qed.

  Definition mcshane (v : V) : R
    := (completeness (mcshane_set v) (mcshane_bound v) (mcshane_inhabited v)).1.

  (** [Φ v] is the least upper bound of the values [φ w − c ‖w − v‖]. *)
  Lemma mcshane_ge (v w : V) (hw : W w) : phi w - c * nrm (w - v) ≤ mcshane v.
  Proof.
    exact (fst (completeness (mcshane_set v) (mcshane_bound v) (mcshane_inhabited v)).2
             _ (tr (w; (hw, idpath)))).
  Qed.

  Lemma mcshane_le (v : V) (m : R) (hm : forall w, W w -> phi w - c * nrm (w - v) ≤ m)
    : mcshane v ≤ m.
  Proof.
    apply (snd (completeness (mcshane_set v) (mcshane_bound v) (mcshane_inhabited v)).2).
    intros r. apply Trunc_rec. intros [w [hw e]]. rewrite e. exact (hm w hw).
  Qed.

  (** * 2. Agreement, the Lipschitz bound and domination *)

  Theorem mcshane_on (w : V) (hw : W w) : mcshane w = phi w.
  Proof.
    apply Rle_antisym.
    - apply mcshane_le. intros w' hw'.
      pose proof (linear_on_lipschitz w' w hw' hw). linarith.
    - pose proof (mcshane_ge w w hw) as b.
      rewrite group_inv_r, (normed_norm_zero Rabs nrm) in b. linarith.
  Qed.

  Lemma mcshane_lipschitz_le (v v' : V) : mcshane v ≤ mcshane v' + c * nrm (v - v').
  Proof.
    apply mcshane_le. intros w hw.
    pose proof (mcshane_ge v' w hw) as b1.
    pose proof (normed_minus_split Rabs nrm w v v') as b2.
    pose proof (Rmult_le_compat_l _ _ _ hc b2) as b3.
    linarith.
  Qed.

  Theorem mcshane_lipschitz (v v' : V) : Rabs (mcshane v - mcshane v') ≤ c * nrm (v - v').
  Proof.
    pose proof (mcshane_lipschitz_le v v') as b1.
    pose proof (mcshane_lipschitz_le v' v) as b2.
    rewrite (normed_minus_sym Rabs nrm v' v) in b2.
    apply Rabs_le; linarith.
  Qed.

  Theorem mcshane_dominated (v : V) : Rabs (mcshane v) ≤ c * nrm v.
  Proof.
    pose proof (mcshane_lipschitz v 0) as b.
    rewrite (mcshane_on 0 (subgroup_unit W)), linear_on_zero_at in b.
    assert (e1 : mcshane v - 0 = mcshane v) by cring_paths.
    rewrite e1, (group_inv_unit (A := V) (op := plus) (unit := 0) (inv := neg)),
      (monoid_unit_r (op := plus) v) in b.
    exact b.
  Qed.

  (** * 3. Linearity over a dense subspace *)

  (** A real [x] with [|x| ≤ K δ] for every [δ > 0] is [0]. *)
  Lemma eq_zero_of_abs_le_mult (x K : R) (hK : 0 ≤ K)
    (hx : forall d, 0 < d -> Rabs x ≤ K * d) : x = 0.
  Proof.
    assert (hx' : forall e, 0 < e -> Rabs x ≤ e).
    { intros e he. assert (hK1 : 0 < K + 1) by linarith.
      assert (hd : 0 < e * inv (K + 1)) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ hK1)).
      pose proof (hx _ hd) as b.
      assert (q : (K + 1) * (e * inv (K + 1)) = e).
      { transitivity (e * ((K + 1) / (K + 1))); [cring_paths |].
        rewrite (Rinv_l _ (Order.Rlt_neq _ hK1)). cring_paths. }
      assert (b' : 0 ≤ e * inv (K + 1)) by linarith.
      linarith. }
    apply Rle_antisym; apply Rle_of_le_plus; intros e he;
      destruct (Rabs_le_bounds _ _ (hx' e he)); linarith.
  Qed.

  Lemma scalar_comb_minus (a b : R) (v v' w w' : V)
    : (scalar a v + scalar b v') - (scalar a w + scalar b w')
      = scalar a (v - w) + scalar b (v' - w').
  Proof.
    rewrite abgroup_minus_interchange, !scalar_plus_r, !scalar_neg_r. reflexivity.
  Qed.

  (** [W] is dense: every vector has vectors of [W] arbitrarily near. *)
  Context (dW : forall (v : V) (e : R), 0 < e -> merely {w : V & prod (W w) (nrm (v - w) < e)}).

  (** Within [δ] of [v] and [v'] lie [w] and [w'] of [W], where [Φ] is
      linear; the Lipschitz bound moves each side by at most
      [2 c (|a| + |b|) δ]. *)
  Theorem mcshane_linear (a b : R) (v v' : V)
    : mcshane (scalar a v + scalar b v') = a * mcshane v + b * mcshane v'.
  Proof.
    set (x := mcshane (scalar a v + scalar b v') - (a * mcshane v + b * mcshane v')).
    assert (hK : 0 ≤ 2 * c * (Rabs a + Rabs b)).
    { pose proof (Rabs_pos a). pose proof (Rabs_pos b).
      apply Rmult_le_pos; [linarith | linarith]. }
    assert (z : x = 0).
    { apply (eq_zero_of_abs_le_mult x _ hK). intros d hd.
      pose proof (dW v d hd) as p. pose proof (dW v' d hd) as p'. strip_truncations.
      destruct p as [w [hw n1]], p' as [w' [hw' n2]].
      assert (e : mcshane (scalar a w + scalar b w') = a * mcshane w + b * mcshane w').
      { rewrite (mcshane_on _ (subgroup_op W _ _ (submodule_scalar W a w hw)
                                 (submodule_scalar W b w' hw'))),
          (mcshane_on w hw), (mcshane_on w' hw').
        exact (lp a b w w' hw hw'). }
      pose proof (mcshane_lipschitz (scalar a v + scalar b v') (scalar a w + scalar b w')) as l0.
      rewrite scalar_comb_minus in l0.
      pose proof (normed_triangle (abs := Rabs) (scalar a (v - w)) (scalar b (v' - w'))) as t.
      rewrite !(normed_scalar (abs := Rabs)) in t.
      pose proof (mcshane_lipschitz v w) as l1. pose proof (mcshane_lipschitz v' w') as l2.
      assert (ex : x = (mcshane (scalar a v + scalar b v') - mcshane (scalar a w + scalar b w'))
                       - a * (mcshane v - mcshane w) - b * (mcshane v' - mcshane w')).
      { unfold x. rewrite e. cring_paths. }
      assert (m1 : Rabs (a * (mcshane v - mcshane w)) ≤ Rabs a * (c * nrm (v - w))).
      { rewrite Rabs_mult. exact (Rmult_le_compat_l _ _ _ (Rabs_pos a) l1). }
      assert (m2 : Rabs (b * (mcshane v' - mcshane w')) ≤ Rabs b * (c * nrm (v' - w'))).
      { rewrite Rabs_mult. exact (Rmult_le_compat_l _ _ _ (Rabs_pos b) l2). }
      pose proof (Rmult_le_compat_l _ _ _ hc t) as m0.
      assert (n1' : nrm (v - w) ≤ d) by linarith. assert (n2' : nrm (v' - w') ≤ d) by linarith.
      pose proof (Rmult_le_compat_l _ _ _ hc (Rmult_le_compat_l _ _ _ (Rabs_pos a) n1')) as k1.
      pose proof (Rmult_le_compat_l _ _ _ hc (Rmult_le_compat_l _ _ _ (Rabs_pos b) n2')) as k2.
      destruct (Rabs_le_bounds _ _ l0), (Rabs_le_bounds _ _ m1), (Rabs_le_bounds _ _ m2).
      rewrite ex. apply Rabs_le; linarith. }
    transitivity (x + (a * mcshane v + b * mcshane v')); [unfold x; cring_paths |].
    rewrite z. cring_paths.
  Qed.

  Theorem mcshane_modulehom : IsModuleHom (R := R) mcshane.
  Proof.
    snapply Build_IsModuleHom.
    - intros v v'. pose proof (mcshane_linear 1 1 v v') as e.
      rewrite !scalar_one in e. refine (e @ _). cring_paths.
    - intros r v. pose proof (mcshane_linear r 0 v 0) as e.
      rewrite scalar_zero_l, (monoid_unit_r (op := plus)) in e. refine (e @ _).
      change (r * mcshane v + 0 * mcshane 0 = r * mcshane v). cring_paths.
  Qed.

End McShane.

(** * 4. Examples *)

Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (nrm : V -> R) `{!IsNormed V nrm}
    (c : R) (W : V -> Type) `{!IsSubmodule (R := R) W} (phi : V -> R).

  (** The value read off [w = 0] is one of those whose supremum is
      [Φ v]. *)
  Example mcshane_set_zero (v : V) : mcshane_set nrm c W phi v (phi 0 - c * nrm (0 - v))
    := tr (0; (subgroup_unit W, idpath)).

  (** [Φ 0 = 0]: [Φ] agrees with [φ] at [0 ∈ W]. *)
  Example mcshane_at_zero (hc : 0 ≤ c) (lp : linear_on W phi) (dp : dominated_on nrm c W phi)
    : mcshane nrm c hc W phi lp dp 0 = 0
    := mcshane_on nrm c hc W phi lp dp 0 (subgroup_unit W) @ linear_on_zero_at nrm W phi lp.

End Examples.
