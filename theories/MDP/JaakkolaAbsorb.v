(** The deterministic core of the theorem of Jaakkola, Jordan and Singh,
    for one outcome. A sequence [dₜ] over [Fin n] with
    [|dₜ₊₁(i)| ≤ (1 - aₜ(i)) |dₜ(i)| + γ bₜ(i) (‖dₜ‖ + e)],
    [bₜ ≤ aₜ ≤ 1], [0 ≤ bₜ] and [γ (C + 1) ≤ C], once at most [C e] in
    the maximum norm stays there; while above [C e] it is dominated
    coordinatewise by lemma 3's recursion
    [y₀ = |d₀|], [yₜ₊₁ = (1 - aₜ) yₜ + γ (C + 1)/C ‖yₜ‖ bₜ], since then
    [‖dₜ‖ + e ≤ (C + 1)/C ‖dₜ‖]. So when that recursion tends to 0, [dₜ]
    is eventually at most [C e]. If this holds from every start where a
    noise run [rₜ] has fallen below [e], and [rₜ] tends to 0, then [dₜ]
    tends to 0. This is the step of the paper's proof of Theorem 1 with
    [γ (C + 1)/C < 1] (Neural Computation 6(6), 1994; p. 16 of the
    authors' copy).

    Re-proved from FormalML (QLearn/jaakkola_vector, the margin [C] with
    [γ (C + 1)/C < 1], the bound [‖|δ| + ε‖ ≤ (C + 1)/C ‖δ‖] and the
    case analysis inside [Jaakkola_alpha_beta_bounded], lines 3306-3355
    and 3681-3944 read; the module names no author; IBM's FormalML
    project). The margin [C = 2γ/(1 - γ)] gives
    [γ (C + 1)/C = (1 + γ)/2 < 1].
    Changes: pointwise, for one outcome, with the probability left to
    [MDP/JaakkolaBounded]; coordinates [Fin n]; one invariant (at most
    [C e], or dominated) carried by induction, with a case on the
    decidable order of the reals at each step, in place of a case on
    whether the drift run ever falls below [C e]; the noise run small
    from some point on for each [e], rather than with probability at
    least [1 - e].

    Contents:
    1. Lemma 3's recursion
    2. Absorption below [C e] and domination above it
    3. The margin
    4. The drift run tends to 0
    5. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/jaakkola_vector (the margin `C`,
    the bound `‖|δ| + ε‖ ≤ (C + 1)/C ‖δ‖` and the case analysis inside
    `Jaakkola_alpha_beta_bounded`, lines 3306-3355 and 3681-3944 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 7583 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.MDP Require Import TsitsiklisNorm.

Local Open Scope hierarchy_scope.

(** * 1. Lemma 3's recursion *)

(** [y₀ = v], [yₜ₊₁ = (1 - aₜ) yₜ + γ ‖yₜ‖ bₜ], the recursion of [MDP/JaakkolaLemma3Full]. *)
Fixpoint lemma3_run `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (g : R) (a b : nat -> Fin n -> R) (v : Fin n -> R) (t : nat) : Fin n -> R
  := match t with
     | 0%nat => v
     | S t => fun i => (1 - a t i) * lemma3_run n g a b v t i + g * vmax_abs n (lemma3_run n g a b v t) * b t i
     end.

(** * 2. Absorption below [C e] and domination above it *)

Section Absorb.
  Context (n : nat) (g C e : R) (hg : 0 ≤ g) (hC : 0 < C) (he : 0 < e) (hgC : g * (C + 1) ≤ C)
    (a b d : nat -> Fin n -> R) (ha1 : forall t i, a t i ≤ 1) (hb0 : forall t i, 0 ≤ b t i)
    (hba : forall t i, b t i ≤ a t i).

  Local Notation y := (lemma3_run n (g * ((C + 1) / C)) a b (fun i => Rabs (d 0%nat i))).

  Lemma absorb_stay `{lem : ExcludedMiddle} `{ua : Univalence}
      (hstep : forall t i, Rabs (d (S t) i) ≤ (1 - a t i) * Rabs (d t i) + g * b t i * (vmax_abs n (d t) + e))
      (t : nat) (h : vmax_abs n (d t) ≤ C * e) : vmax_abs n (d (S t)) ≤ C * e.
  Proof.
    pose proof (Rmult_lt_0_compat _ _ hC he) as hCe.
    refine (vmax_abs_le n _ (C * e) (Rlt_le_incl _ _ hCe) _). intros i.
    pose proof (hstep t i) as s. pose proof (ha1 t i) as h1. pose proof (hb0 t i) as h2.
    pose proof (hba t i) as h3. pose proof (vmax_abs_ge n (d t) i) as h4.
    pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ 1 - a t i) (Rle_trans _ _ _ h4 h)) as e1.
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hg h2) (ltac:(linarith) : vmax_abs n (d t) + e ≤ C * e + e))
      as e2.
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ h2 (Rlt_le_incl _ _ he)) hgC) as e3.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hCe) h3) as e4.
    assert (q1 : g * b t i * (C * e + e) = b t i * e * (g * (C + 1))) by cring_paths.
    assert (q2 : b t i * e * C = b t i * (C * e)) by cring_paths.
    assert (q3 : (1 - a t i) * (C * e) + a t i * (C * e) = C * e) by cring_paths.
    rewrite q1 in e2. rewrite q2 in e3. rewrite <- q3. linarith.
  Qed.

  Lemma absorb_compare `{lem : ExcludedMiddle} `{ua : Univalence}
      (hstep : forall t i, Rabs (d (S t) i) ≤ (1 - a t i) * Rabs (d t i) + g * b t i * (vmax_abs n (d t) + e))
      (t : nat) (hgt : C * e < vmax_abs n (d t)) (hle : forall i, Rabs (d t i) ≤ y t i) (i : Fin n)
    : Rabs (d (S t) i) ≤ y (S t) i.
  Proof.
    change (Rabs (d (S t) i) ≤ (1 - a t i) * y t i + g * ((C + 1) / C) * vmax_abs n (y t) * b t i).
    pose proof (hstep t i) as s. pose proof (ha1 t i) as h1. pose proof (hb0 t i) as h2.
    pose proof (vmax_abs_mono n (d t) (y t) hle) as hm.
    pose proof (Rinv_pos _ hC) as hC'.
    assert (hk : vmax_abs n (d t) + e ≤ (C + 1) / C * vmax_abs n (d t)).
    { pose proof (Rmult_lt_compat_l _ _ _ hC' hgt) as k.
      assert (q : / C * (C * e) = e) by (cfield_paths; repeat split; positivity). rewrite q in k.
      assert (q' : (C + 1) / C * vmax_abs n (d t) = vmax_abs n (d t) + / C * vmax_abs n (d t)) by
        (cfield_paths; repeat split; positivity).
      rewrite q'. linarith. }
    pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ 1 - a t i) (hle i)) as e1.
    assert (hk0 : 0 ≤ (C + 1) / C) by exact (Rlt_le_incl _ _ (Rdiv_pos (C + 1) C (ltac:(linarith)) hC)).
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hg h2) hk) as e2.
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rmult_le_pos _ _ hg h2) hk0) hm) as e3.
    assert (q1 : g * b t i * ((C + 1) / C * vmax_abs n (d t)) = g * b t i * ((C + 1) / C) * vmax_abs n (d t))
      by cring_paths.
    assert (q2 : g * b t i * ((C + 1) / C) * vmax_abs n (y t) = g * ((C + 1) / C) * vmax_abs n (y t) * b t i)
      by cring_paths.
    rewrite q1 in e2. rewrite q2 in e3. linarith.
  Qed.

  (** At every step [dₜ] is at most [C e] or dominated by [yₜ]. *)
  Lemma absorb_inv `{lem : ExcludedMiddle} `{ua : Univalence}
      (hstep : forall t i, Rabs (d (S t) i) ≤ (1 - a t i) * Rabs (d t i) + g * b t i * (vmax_abs n (d t) + e))
      (t : nat) : (vmax_abs n (d t) ≤ C * e) + (forall i, Rabs (d t i) ≤ y t i).
  Proof.
    induction t as [| t IH]; [right; intros i; exact (Rle_refl _) |].
    destruct (Rle_lt_dec (vmax_abs n (d t)) (C * e)) as [h | h]; [left; exact (absorb_stay hstep t h) |].
    destruct IH as [h' | h']; [left; exact (absorb_stay hstep t h') |].
    right. exact (absorb_compare hstep t h h').
  Qed.

  Lemma absorb_after `{lem : ExcludedMiddle} `{ua : Univalence}
      (hstep : forall t i, Rabs (d (S t) i) ≤ (1 - a t i) * Rabs (d t i) + g * b t i * (vmax_abs n (d t) + e))
      (T : nat) (h : vmax_abs n (d T) ≤ C * e) (m : nat) : vmax_abs n (d (m + T)%nat) ≤ C * e.
  Proof. induction m as [| m IH]; [exact h | exact (absorb_stay hstep _ IH)]. Qed.

  Theorem absorb `{lem : ExcludedMiddle} `{ua : Univalence}
      (hstep : forall t i, Rabs (d (S t) i) ≤ (1 - a t i) * Rabs (d t i) + g * b t i * (vmax_abs n (d t) + e))
      (hy : Un_cv (fun t => vmax_abs n (y t)) 0)
    : merely {T : nat & forall m, vmax_abs n (d (m + T)%nat) ≤ C * e}.
  Proof.
    refine (Trunc_functor _ _ (hy (C * e) (Rmult_lt_0_compat _ _ hC he))). intros [T hT].
    exists T. refine (absorb_after hstep T _).
    pose proof (hT T (leq_refl T)) as k. rewrite Rdist_0_r in k.
    pose proof (Rle_abs (vmax_abs n (y T))).
    destruct (absorb_inv hstep T) as [h | h]; [exact h |].
    pose proof (vmax_abs_mono n (d T) (y T) h). linarith.
  Qed.
End Absorb.

(** * 3. The margin *)

(** [C = 2γ/(1 - γ)], so that [γ (C + 1)/C = (1 + γ)/2 < 1]. *)
Definition jaakkola_margin `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : R) : R := 2 * g / (1 - g).

Example jaakkola_margin_half `{lem : ExcludedMiddle} `{ua : Univalence} : jaakkola_margin (/ 2) = 2.
Proof. unfold jaakkola_margin. cfield_paths. repeat split; first [positivity | apply Rlt_neq; assumption | apply Rlt_neq; linarith]. Qed.

Section Margin.
  Context (g : R) (hg0 : 0 < g) (hg1 : g < 1).

  Lemma margin_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < jaakkola_margin g.
  Proof. exact (Rdiv_pos (2 * g) (1 - g) (ltac:(linarith)) (ltac:(linarith))). Qed.

  Lemma margin_factor `{lem : ExcludedMiddle} `{ua : Univalence}
      : g * ((jaakkola_margin g + 1) / jaakkola_margin g) = (1 + g) / 2.
  Proof.
    unfold jaakkola_margin. cfield_paths.
    repeat split; first [positivity | apply Rlt_neq; assumption | apply Rlt_neq; linarith].
  Qed.

  Lemma margin_le `{lem : ExcludedMiddle} `{ua : Univalence}
      : g * (jaakkola_margin g + 1) ≤ jaakkola_margin g.
  Proof.
    pose proof margin_pos as hC.
    assert (q : g * (jaakkola_margin g + 1) = jaakkola_margin g * (g * ((jaakkola_margin g + 1) / jaakkola_margin g)))
      by (cfield_paths; repeat split; positivity).
    rewrite q, margin_factor.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hC) (ltac:(linarith) : (1 + g) / 2 ≤ 1)).
    rewrite Rmult_1_r in X. exact X.
  Qed.
End Margin.

(** * 4. The drift run tends to 0 *)

Section Pointwise.
  Context (n : nat) (g C : R) (hg : 0 ≤ g) (hC : 0 < C) (hgC : g * (C + 1) ≤ C)
    (a b d r : nat -> Fin n -> R) (ha1 : forall t i, a t i ≤ 1) (hb0 : forall t i, 0 ≤ b t i)
    (hba : forall t i, b t i ≤ a t i).

  Theorem drift_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (hstep : forall t e, vmax_abs n (r t) ≤ e -> forall i,
               Rabs (d (S t) i) ≤ (1 - a t i) * Rabs (d t i) + g * b t i * (vmax_abs n (d t) + e))
      (hr : Un_cv (fun t => vmax_abs n (r t)) 0)
      (hy : forall N, Un_cv (fun t => vmax_abs n (lemma3_run n (g * ((C + 1) / C)) (fun s => a (s + N)%nat)
                                                 (fun s => b (s + N)%nat) (fun i => Rabs (d N i)) t)) 0)
      : Un_cv (fun t => vmax_abs n (d t)) 0.
  Proof.
    intros eps heps.
    set (e := eps / (2 * C)).
    assert (he : 0 < e) by exact (Rdiv_pos eps (2 * C) heps (ltac:(linarith))).
    assert (hCe : C * e < eps).
    { assert (q : C * e = eps / 2) by (unfold e; cfield_paths; repeat split; first [positivity | apply Rlt_neq; assumption | apply Rlt_neq; linarith]). rewrite q. linarith. }
    refine (Trunc_rec _ (hr e he)). intros [N hN].
    assert (hs : forall t i, Rabs (d (S (t + N)) i)
                             ≤ (1 - a (t + N)%nat i) * Rabs (d (t + N)%nat i)
                               + g * b (t + N)%nat i * (vmax_abs n (d (t + N)%nat) + e)).
    { intros t. refine (hstep (t + N)%nat e _).
      pose proof (hN (t + N)%nat (leq_add_l _ _)) as k. rewrite Rdist_0_r in k.
      pose proof (Rle_abs (vmax_abs n (r (t + N)%nat))). linarith. }
    refine (Trunc_functor _ _ (absorb n g C e hg hC he hgC (fun s => a (s + N)%nat) (fun s => b (s + N)%nat)
                                 (fun s => d (s + N)%nat) (fun s => ha1 _) (fun s => hb0 _) (fun s => hba _)
                                 hs (hy N))).
    intros [T hT]. exists (T + N)%nat. intros m hm.
    rewrite Rdist_0_r, (Rabs_pos_eq _ (vmax_abs_nonneg n _)).
    pose proof (hT (m - (T + N))%nat) as k. cbv beta in k.
    rewrite <- nat_add_assoc, (nat_add_sub_l_cancel hm) in k. linarith.
  Qed.
End Pointwise.

(** * 5. Examples *)

Example lemma3_run_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (g : R) (a b : nat -> Fin n -> R) (v : Fin n -> R)
  : lemma3_run n g a b v 0 = v := idpath.

(** With every step size 1 and no growth term, the recursion is 0 after one step. *)
Example lemma3_run_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (v : Fin n -> R) (i : Fin n)
  : lemma3_run n 0 (fun _ _ => 1) (fun _ _ => 0) v 1 i = 0.
Proof. cbn. cring_paths. Qed.
