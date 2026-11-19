(** Inversion of bounded operators is continuous and differentiable. For a bounded linear
    [A : E → F] with a bounded linear inverse [B], [‖B w‖ ≤ K ‖w‖], and an invertible bounded
    linear [C] with [‖(C - A) v‖ ≤ c ‖v‖] (Differential/OperatorInverse):

    - [inverse_continuous]: [C⁻¹ w - A⁻¹ w = B ((A - C) (C⁻¹ w))] ([inverse_diff]), at most
      [2 K² c ‖w‖] for [c K < 1/2], by [inverse_bound].
    - [inverse_deriv]: [C⁻¹ - A⁻¹ + A⁻¹ (C - A) A⁻¹ = A⁻¹ (A - C) (C⁻¹ - A⁻¹)], at most
      [2 K³ c² ‖w‖], so smaller than [ε c ‖w‖] for [c] small: inversion has the derivative
      [H ↦ - A⁻¹ H A⁻¹] at [A].
    - [inverse_deriv_norm]: the same with [c] the operator norm [‖C - A‖] of
      Functional/BoundedLinearSpace, so the Fréchet derivative of inversion at [A], stated on
      the invertible operators, since inversion is not defined off them.

    No completeness is needed here; Differential/OperatorInverse uses it to show the [C] near
    [A] invertible.

    Original, following C.-L. Wang, *Banach Calculus* (lecture notes dated 2012-04-26),
    2.1.3, p. 5, read in the author's PDF (rendered 2026-11-13): in a Banach algebra [B]
    with identity, inversion on the invertible elements is differentiable at every [x],
    with derivative [h ↦ - x⁻¹ h x⁻¹]. Here it is stated for the bounded operators
    [E → F] with a bounded inverse, at each of them, and needs no completeness; the general
    Banach algebra is not treated. Wang expands [(1 + x⁻¹ h)⁻¹] as a series; the bounds
    here are docs/hints/23-calculus.md's.

    Contents:
    1. Continuity and the derivative of inversion
    2. The operator-norm form
    3. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Group CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear
  BoundedLinearSpace BoundedLinearComplete.
From Quince.Differential Require Import OperatorInverse.
Local Open Scope hierarchy_scope.

Section InverseDeriv.

  Context {E F : Type} `{Plus E} `{Zero E} `{Neg E} `{Scalar R E} `{Plus F} `{Zero F} `{Neg F}
    `{Scalar R F} (nE : E -> R) (nF : F -> R) (A : E -> F) (B : F -> E)
    `{!IsBoundedLinear (K := R) nE nF A} `{!IsBoundedLinear (K := R) nF nE B}
    (hBA : forall v, B (A v) = v) (hAB : forall w, A (B w) = w) (KB : R) (hK0 : 0 ≤ KB)
    (hK : forall w, nE (B w) ≤ KB * nF w).

  (** * 1. Continuity and the derivative of inversion *)

  (** [C⁻¹ w - A⁻¹ w = B ((A - C) (C⁻¹ w))]. *)
  Lemma inverse_diff `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (C : E -> F) (B' : F -> E) (hC : IsInverseOp nE nF C B') (w : F)
    : B' w - B w = B (A (B' w) - C (B' w)).
  Proof. rewrite (modulehom_minus B), hBA, (snd (snd hC) w). reflexivity. Qed.

  Theorem inverse_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (C : E -> F) (B' : F -> E) (hC : IsInverseOp nE nF C B')
    (c : R) (hc0 : 0 ≤ c) (hc : forall v, nF (C v - A v) ≤ c * nE v) (hcK : c * KB < 1 / 2)
    (w : F) : nE (B' w - B w) ≤ 2 * KB * KB * c * nF w.
  Proof.
    rewrite (inverse_diff C B' hC w). set (u := B' w).
    pose proof (hc u) as h. rewrite (normed_minus_sym Rabs nF) in h.
    pose proof (Rle_trans _ _ _ (hK _) (Rmult_le_compat_l _ _ _ hK0 h)) as b.
    pose proof (inverse_bound nE nF A B hBA KB hK0 hK C B' hC c hc w) as ib. fold u in ib.
    pose proof (normed_nonneg (abs := Rabs) u) as nu.
    pose proof (normed_nonneg (abs := Rabs) w) as nw.
    assert (half : 1 / 2 + 1 / 2 = 1) by (cfield_paths; repeat split; positivity).
    assert (ub : nE u ≤ 2 * KB * nF w).
    { assert (E1 : (1 - c * KB) * nE u = nE u - c * KB * nE u) by cring_paths.
      pose proof (Rmult_le_compat_r _ _ _ nu (Rlt_le_incl _ _ hcK)) as m.
      assert (E2 : 2 * (1 / 2 * nE u) = nE u)
        by (cfield_paths; repeat split; positivity).
      rewrite E1 in ib. linarith. }
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hK0 hc0) ub) as m.
    assert (E1 : KB * (c * nE u) = KB * c * nE u) by cring_paths.
    assert (E2 : KB * c * (2 * KB * nF w) = 2 * KB * KB * c * nF w) by cring_paths.
    rewrite E1 in b. rewrite E2 in m. linarith.
  Qed.

  Theorem inverse_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
    : forall eps : R, 0 < eps -> merely {d : R & prod (0 < d)
        (forall (C : E -> F) (B' : F -> E) (c : R), IsInverseOp nE nF C B' -> 0 ≤ c -> c < d
           -> (forall v, nF (C v - A v) ≤ c * nE v)
           -> forall w, nE (B' w - B w + B (C (B w) - A (B w))) ≤ eps * c * nF w)}.
  Proof.
    intros eps he.
    pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2)
                  hK0) hK0) hK0) as q0.
    set (Q := 2 * KB * KB * KB) in q0.
    assert (pP : 0 < 2 * (KB + 1)) by linarith.
    assert (pQ : 0 < Q + 1) by linarith.
    pose proof (Rdiv_pos _ _ Rlt_0_1 pP) as d1. pose proof (Rdiv_pos _ _ he pQ) as d2.
    apply tr. exists (Rmin (1 / (2 * (KB + 1))) (eps / (Q + 1))).
    refine (Rmin_pos _ _ d1 d2, fun C B' c hC hc0 cd hc w => _).
    pose proof (Rlt_le_trans _ _ _ cd (Rmin_l _ _)) as c1.
    pose proof (Rlt_le_trans _ _ _ cd (Rmin_r _ _)) as c2.
    (* [c K < 1 / 2] and [Q c < eps] *)
    assert (hcK : c * KB < 1 / 2).
    { pose proof (Rmult_lt_compat_r _ _ _ pP c1) as m.
      assert (pK1 : 0 < KB + 1) by linarith.
      assert (E1 : 1 / (2 * (KB + 1)) * (2 * (KB + 1)) = 1)
        by (cfield_paths; repeat split; positivity).
      assert (E2 : 1 / 2 + 1 / 2 = 1) by (cfield_paths; repeat split; positivity).
      assert (E3 : c * (2 * (KB + 1)) = 2 * (c * KB) + 2 * c) by cring_paths.
      assert (E4 : 2 * (1 / 2) = 1) by (cfield_paths; repeat split; positivity).
      rewrite E1, E3 in m. linarith. }
    assert (hQ : Q * c ≤ eps).
    { pose proof (Rmult_lt_compat_r _ _ _ pQ c2) as m.
      assert (E1 : eps / (Q + 1) * (Q + 1) = eps) by (cfield_paths; repeat split; positivity).
      assert (E2 : c * (Q + 1) = Q * c + c) by cring_paths.
      rewrite E1, E2 in m. linarith. }
    (* the identity *)
    pose proof (fst (fst hC)) as iC.
    pose (D := fun v => A v - C v).
    assert (hD : forall v, nF (D v) ≤ c * nE v).
    { intro v. unfold D. rewrite (normed_minus_sym Rabs nF). exact (hc v). }
    assert (EQ : B' w - B w + B (C (B w) - A (B w)) = B (D (B' w - B w))).
    { refine (ap (fun z => z + B (C (B w) - A (B w))) (inverse_diff C B' hC w) @ _).
      rewrite <- (neg_minus (A (B w)) (C (B w))), (modulehom_neg B).
      rewrite <- (modulehom_minus B). apply (ap B). unfold D. cbv beta.
      rewrite (modulehom_minus A (B' w) (B w)), (modulehom_minus C (B' w) (B w)).
      rewrite (abgroup_minus_interchange (op := plus) (unit := zero) (inv := neg)
                 (A (B' w)) (- C (B' w)) (A (B w)) (- C (B w))).
      rewrite (abgroup_inv_op (op := plus) (unit := zero) (inv := neg) (C (B' w)) (- C (B w))).
      reflexivity. }
    rewrite EQ.
    pose proof (inverse_continuous C B' hC c hc0 hc hcK w) as ic.
    pose proof (Rle_trans _ _ _ (hK _) (Rmult_le_compat_l _ _ _ hK0 (hD (B' w - B w)))) as b.
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hK0 hc0) ic) as m.
    pose proof (normed_nonneg (abs := Rabs) w) as nw.
    pose proof (Rmult_le_compat_r _ _ _ (Rmult_le_pos _ _ hc0 nw) hQ) as m2.
    assert (E1 : KB * (c * nE (B' w - B w)) = KB * c * nE (B' w - B w)) by cring_paths.
    assert (E2 : KB * c * (2 * KB * KB * c * nF w) = Q * c * (c * nF w))
      by (unfold Q; cring_paths).
    assert (E3 : eps * (c * nF w) = eps * c * nF w) by cring_paths.
    rewrite E1 in b. rewrite E2 in m. rewrite E3 in m2. linarith.
  Qed.

  (** * 2. The operator-norm form *)

  Context `{Funext}.

  Local Notation L := (BoundedLinear R nE nF).
  Local Notation nL := (bl_norm nE nF).

  Definition inverse_center : L := Build_BoundedLinear nE nF A _.

  (** Inversion at [A] has the derivative [H ↦ - A⁻¹ H A⁻¹] for the operator norm. *)
  Theorem inverse_deriv_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
    : forall eps : R, 0 < eps -> merely {d : R & prod (0 < d)
        (forall (C : L) (B' : F -> E), IsInverseOp nE nF C B' -> nL (C - inverse_center) < d
           -> forall w, nE (B' w - B w + B (C (B w) - A (B w)))
                ≤ eps * nL (C - inverse_center) * nF w)}.
  Proof.
    intros eps he.
    refine (Trunc_functor (-1) _ (inverse_deriv eps he)). intros [d [pd h]].
    refine (d; (pd, fun C B' hC cd w => _)).
    pose proof (bl_norm_nonneg nE nF (C - inverse_center)) as n0.
    assert (hc : forall v, nF (C v - A v) ≤ nL (C - inverse_center) * nE v)
      by exact (fun v => bl_diff_le Rabs nE nF C inverse_center v).
    exact (h C B' (nL (C - inverse_center)) hC n0 cd hc w).
  Qed.

End InverseDeriv.

(** * 3. Examples *)

Example inverse_center_at `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (v : R)
  : inverse_center Rabs Rabs idmap v = v
  := idpath.
