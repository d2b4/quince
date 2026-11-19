(** The Neumann series as a fixed point. For a bounded linear [A] on a Banach space [E] with
    [‖A v‖ ≤ k ‖v‖] and [k < 1], the map [x ↦ y + A x] is a [k]-contraction
    ([iscontraction_neumann]). Its fixed point [neumann_inv y] solves [x - A x = y]
    ([neumann_inv_left]), so it inverts [I - A] ([neumann_inv_right]), and its iterates from
    [0] are the partial sums [Σ_{i<n} Aⁱ y] of the Neumann series ([neumann_partial_succ]),
    which so converge to it ([neumann_series]). The inverse is linear, by the uniqueness of
    fixed points, and bounded: [(1 - k) ‖(I - A)⁻¹ y‖ ≤ ‖y‖] ([neumann_inv_bound]), since
    [‖x‖ = ‖y + A x‖ ≤ ‖y‖ + k ‖x‖].

    The route through Topology/Contraction avoids an operator norm and a sum of a series in
    [E]. [banach_fixed_point] ends in [Qed], so [neumann_inv] does not compute; its laws come
    from the fixed-point equation and uniqueness.

    Original; the statement is the first part of Exercise 3 of C.-L. Wang, *Banach Calculus*
    (lecture notes dated 2012-04-26), p. 2, read in the author's PDF (rendered 2026-11-13):
    [1 + a] invertible for [|a| < 1] in a Banach algebra with identity. Here the algebra is
    that of the bounded operators on [E], with [a = - A] and the bound [k < 1] for
    [|a| < 1]; the general Banach algebra is not treated. The second part, the invertible
    elements open, is Differential/OperatorInverse's. The fixed-point route is
    docs/hints/23-calculus.md's.

    Contents:
    1. The step and its fixed point
    2. The inverse of [I - A]
    3. Examples

    Layer: Functional.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Topology Require Import FilterConstructions FilterLimit Metric Contraction.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear.
Local Open Scope hierarchy_scope.

Section Neumann.

  Context `{Funext} {E : Type} `{Plus E} `{Zero E} `{Neg E} `{Scalar R E} (nE : E -> R) (A : E -> E)
    `{!IsModuleHom (R := R) A} (k : R) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hA : forall v, nE (A v) ≤ k * nE v).

  (** * 1. The step and its fixed point *)

  (** [(y + a) - (y + b) = a - b]. *)
  Lemma plus_minus_plus_l `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsBanach0 : !IsBanach E nE} (y u w : E) : (y + u) - (y + w) = u - w.
  Proof.
    refine (abgroup_minus_interchange (op := plus) (unit := zero) (inv := neg) y u y w @ _).
    rewrite (group_inv_r (op := plus) (unit := zero) (inv := neg) y).
    exact (monoid_unit_l (op := plus) (unit := zero) _).
  Qed.

  Definition neumann_step (y x : E) : E := y + A x.

  Global Instance iscontraction_neumann `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsBanach0 : !IsBanach E nE} (y : E) : IsContraction (norm_dist nE) k (neumann_step y).
  Proof.
    split; [exact hk0 | exact hk1 |].
    intros x x'. unfold norm_dist, neumann_step.
    rewrite plus_minus_plus_l, <- (modulehom_minus A x x'). exact (hA _).
  Qed.

  (** The partial sums [Σ_{i<n} Aⁱ y]. *)
  Definition neumann_partial (y : E) (n : nat) : E := nat_iter n (neumann_step y) 0.

  Lemma neumann_partial_succ (y : E) (n : nat)
    : neumann_partial y (S n) = y + A (neumann_partial y n).
  Proof. reflexivity. Qed.

  Definition neumann_inv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsBanach0 : !IsBanach E nE} (y : E) : E
    := (banach_fixed_point (norm_dist nE) k (neumann_step y) (tr 0)).1.

  Lemma neumann_inv_fixed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsBanach0 : !IsBanach E nE} (y : E) : y + A (neumann_inv y) = neumann_inv y.
  Proof. exact (banach_fixed_point (norm_dist nE) k (neumann_step y) (tr 0)).2. Qed.

  Theorem neumann_series `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsBanach0 : !IsBanach E nE} (y : E)
    : @is_lim _ _ (open_metric (norm_dist nE)) (neumann_partial y) eventually (neumann_inv y).
  Proof. exact (banach_iter_lim (norm_dist nE) k (neumann_step y) 0). Qed.

  (** A solution of [x = y + A x] is [neumann_inv y]. *)
  Lemma neumann_inv_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsBanach0 : !IsBanach E nE} (y x : E) (e : y + A x = x) : neumann_inv y = x.
  Proof.
    exact (fixed_point_unique (norm_dist nE) k (neumann_step y) _ _ (neumann_inv_fixed y) e).
  Qed.

  (** * 2. The inverse of [I - A] *)

  Theorem neumann_inv_left `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsBanach0 : !IsBanach E nE} (y : E) : neumann_inv y - A (neumann_inv y) = y.
  Proof.
    refine (ap (fun w => w - A (neumann_inv y)) (neumann_inv_fixed y)^ @ _).
    exact (group_op_inv_cancel_r (op := plus) (unit := zero) (inv := neg) _ _).
  Qed.

  Theorem neumann_inv_right `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsBanach0 : !IsBanach E nE} (x : E) : neumann_inv (x - A x) = x.
  Proof.
    apply neumann_inv_unique.
    exact (group_inv_op_cancel_r (op := plus) (unit := zero) (inv := neg) _ _).
  Qed.

  Theorem neumann_inv_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsBanach0 : !IsBanach E nE} (y : E) : (1 - k) * nE (neumann_inv y) ≤ nE y.
  Proof.
    pose proof (normed_triangle (abs := Rabs) y (A (neumann_inv y))) as t.
    rewrite neumann_inv_fixed in t. pose proof (hA (neumann_inv y)).
    assert (e : (1 - k) * nE (neumann_inv y) = nE (neumann_inv y) - k * nE (neumann_inv y))
      by cring_paths.
    rewrite e. linarith.
  Qed.

  Global Instance ismodulehom_neumann_inv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsBanach0 : !IsBanach E nE} : IsModuleHom (R := R) neumann_inv.
  Proof.
    split.
    - intros y y'. apply neumann_inv_unique.
      rewrite (modulehom_plus A),
        (abgroup_interchange (op := plus) (unit := zero) (inv := neg)).
      exact (ap011 plus (neumann_inv_fixed y) (neumann_inv_fixed y')).
    - intros r y. apply neumann_inv_unique.
      rewrite (modulehom_scalar A), <- scalar_plus_r.
      exact (ap (scalar r) (neumann_inv_fixed y)).
  Qed.

  Global Instance isboundedlinear_neumann_inv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsBanach0 : !IsBanach E nE} : IsBoundedLinear (K := R) nE nE neumann_inv.
  Proof.
    split; [exact _ |].
    assert (p : 0 < 1 - k) by linarith.
    apply tr. exists (1 / (1 - k)).
    refine (Rlt_le_incl _ _ (Rdiv_pos _ _ Rlt_0_1 p), fun y => _).
    apply (Rmult_le_reg_l _ _ _ p).
    assert (e : (1 - k) * (1 / (1 - k) * nE y) = nE y)
      by (cfield_paths; repeat split; positivity).
    rewrite e. exact (neumann_inv_bound y).
  Qed.

End Neumann.

(** * 3. Examples *)

#[local] Instance ismodulehom_zero_R `{ua : Univalence}
    : IsModuleHom (R := R) (fun _ : R => (0 : R)).
Proof. split; intros; [cring_paths | change (0 = r * 0); cring_paths]. Qed.

(** With [A = 0] the step is constant, and its fixed point is [y]. *)
Example neumann_inv_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (y : R)
  : neumann_inv Rabs (fun _ => 0) 0 (Rle_refl 0) Rlt_0_1
      (fun v => Rle_of_eq (Rabs 0) (0 * Rabs v)
                (Rabs_R0 @ (ltac:(cring_paths) : 0 = 0 * Rabs v))) y = y.
Proof.
  apply neumann_inv_unique. exact (Rplus_0_r y).
Qed.

Example neumann_partial_two `{Funext} (c y : R)
  : neumann_partial (fun v => c * v) y 2 = y + c * (y + c * 0)
  := idpath.
