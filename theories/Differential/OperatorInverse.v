(** Inverting bounded operators: the invertible operators are open. A bounded linear
    [A : E → F] with a bounded linear inverse [B] ([IsInverseOp]), [‖B w‖ ≤ K ‖w‖], stays
    invertible under perturbations smaller than [1 / K]. The perturbations are bounded linear
    [C] with [‖(C - A) v‖ ≤ c ‖v‖].

    - [inverse_bound]: any inverse [B'] of [C] has [(1 - c K) ‖B' w‖ ≤ K ‖w‖], since
      [B' w = B (A (B' w))] and [‖A (B' w)‖ ≤ ‖w‖ + c ‖B' w‖].
    - [invertible_open]: for [c K < 1], [C = A (I - T)] with [T v = B (A v - C v)]
      ([perturb_step]), and [‖T v‖ ≤ c K ‖v‖]; Functional/Neumann inverts [I - T], so
      [C⁻¹ = (I - T)⁻¹ B] ([perturb_inv]). [E] must be complete.

    Continuity and the derivative of inversion are in Differential/InverseDeriv.

    Original; the statement is the second part of Exercise 3 of C.-L. Wang, *Banach
    Calculus* (lecture notes dated 2012-04-26), p. 2, read in the author's PDF (rendered
    2026-11-13): the invertible elements of a Banach algebra with identity are open. Here
    they are the bounded operators [E → F] with a bounded inverse, for [E] complete and [F]
    normed, not the units of a Banach algebra; the general algebra is not treated. The first
    part is Functional/Neumann's. The perturbation bounds and the route by
    Functional/Neumann are docs/hints/23-calculus.md's.

    Contents:
    1. Inverses and their bound
    2. The invertible operators are open
    3. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Monoid Group CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear Neumann.
Local Open Scope hierarchy_scope.

(** [A] and [B] are bounded linear and inverse to each other. *)
Definition IsInverseOp {E F : Type} `{Plus E, Scalar R E} `{Plus F, Scalar R F}
  (nE : E -> R) (nF : F -> R) (A : E -> F) (B : F -> E) : Type
  := prod (prod (IsBoundedLinear (K := R) nE nF A) (IsBoundedLinear (K := R) nF nE B))
          (prod (forall v, B (A v) = v) (forall w, A (B w) = w)).

Section Groups.

  Context {G : Type} `{Plus G, Zero G, Neg G} `{!IsAbGroup (A := G) plus zero neg}.

  Lemma minus_minus_cancel (x y : G) : x - (x - y) = y.
  Proof.
    rewrite (abgroup_inv_op (op := plus) (unit := zero) (inv := neg)),
      (group_inv_inv (op := plus) (unit := zero) (inv := neg)).
    rewrite (sg_assoc (op := plus)), (group_inv_r (op := plus) (unit := zero) (inv := neg)).
    exact (monoid_unit_l (op := plus) (unit := zero) y).
  Qed.

  Lemma neg_minus (x y : G) : - (x - y) = y - x.
  Proof.
    rewrite (abgroup_inv_op (op := plus) (unit := zero) (inv := neg)),
      (group_inv_inv (op := plus) (unit := zero) (inv := neg)).
    exact (abgroup_comm (op := plus) _ _).
  Qed.

End Groups.

Section Inverse.

  Context {E F : Type} `{Plus E} `{Zero E} `{Neg E} `{Scalar R E} `{Plus F} `{Zero F} `{Neg F}
    `{Scalar R F} (nE : E -> R) (nF : F -> R) (A : E -> F) (B : F -> E)
    `{!IsBoundedLinear (K := R) nE nF A} `{!IsBoundedLinear (K := R) nF nE B}
    (hBA : forall v, B (A v) = v) (hAB : forall w, A (B w) = w) (KB : R) (hK0 : 0 ≤ KB)
    (hK : forall w, nE (B w) ≤ KB * nF w).

  (** * 1. Inverses and their bound *)

  Lemma inverse_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed1 : !IsNormed F nF} (C : E -> F) (B' : F -> E) (hC : IsInverseOp nE nF C B') (c : R)
    (hc : forall v, nF (C v - A v) ≤ c * nE v) (w : F)
    : (1 - c * KB) * nE (B' w) ≤ KB * nF w.
  Proof.
    set (u := B' w).
    pose proof (hK (A u)) as b. rewrite hBA in b.
    pose proof (Rle_trans _ _ _ (Rle_abs _) (normed_triangle_inv Rabs nF (A u) (C u))) as t.
    rewrite (normed_minus_sym Rabs nF (A u) (C u)) in t.
    unfold u in t at 2. rewrite (snd (snd hC) w) in t. fold u in t.
    pose proof (Rmult_le_compat_l _ _ _ hK0 (Rle_trans _ _ _ t (hc u))) as kt.
    assert (E1 : KB * (nF (A u) - nF w) = KB * nF (A u) - KB * nF w) by cring_paths.
    assert (E2 : KB * (c * nE u) = c * KB * nE u) by cring_paths.
    assert (E3 : (1 - c * KB) * nE u = nE u - c * KB * nE u) by cring_paths.
    rewrite E1, E2 in kt. rewrite E3. linarith.
  Qed.

  (** * 2. The invertible operators are open *)

  Section Perturbed.

    Context (C : E -> F) `{!IsBoundedLinear (K := R) nE nF C} (c : R) (hc0 : 0 ≤ c)
      (hc : forall v, nF (C v - A v) ≤ c * nE v) (hcK : c * KB < 1).

    Definition perturb_step (v : E) : E := B (A v - C v).

    Global Instance ismodulehom_perturb_step `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsNormed1 : !IsNormed F nF} : IsModuleHom (R := R) perturb_step.
    Proof. unfold perturb_step. exact _. Qed.

    Lemma perturb_step_le `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsNormed1 : !IsNormed F nF} (v : E) : nE (perturb_step v) ≤ (c * KB) * nE v.
    Proof.
      unfold perturb_step.
      pose proof (hc v) as h. rewrite (normed_minus_sym Rabs nF) in h.
      pose proof (Rle_trans _ _ _ (hK _) (Rmult_le_compat_l _ _ _ hK0 h)) as b.
      assert (E1 : KB * (c * nE v) = c * KB * nE v) by cring_paths.
      rewrite E1 in b. exact b.
    Qed.

    (** [B (C v) = v - T v]. *)
    Lemma perturb_step_minus `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
        (v : E) : B (C v) = v - perturb_step v.
    Proof.
      unfold perturb_step. refine (_ @ ap (fun x => x - B (A v - C v)) (hBA v)).
      rewrite <- (modulehom_minus B). exact (ap B (minus_minus_cancel _ _))^.
    Qed.

    Definition perturb_inv `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsNormed1 : !IsNormed F nF} `{H7 : Funext} `{IsBanach0 : !IsBanach E nE} (w : F) : E
      := neumann_inv nE perturb_step (c * KB) (Rmult_le_pos _ _ hc0 hK0) hcK perturb_step_le
           (B w).

    Theorem invertible_open `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF} `{H7 : Funext}
        `{IsBanach0 : !IsBanach E nE}
      : prod (IsInverseOp nE nF C perturb_inv)
          (forall w, (1 - c * KB) * nE (perturb_inv w) ≤ KB * nF w).
    Proof.
      assert (inv : IsInverseOp nE nF C perturb_inv).
      { split; [split | split].
        - exact _.
        - unfold perturb_inv. exact _.
        - intro v. unfold perturb_inv. rewrite perturb_step_minus.
          exact (neumann_inv_right _ _ _ _ _ _ _).
        - intro w. unfold perturb_inv.
          set (x := neumann_inv nE perturb_step (c * KB) _ hcK perturb_step_le (B w)).
          pose proof (neumann_inv_left nE perturb_step (c * KB) (Rmult_le_pos _ _ hc0 hK0) hcK
                        perturb_step_le (B w)) as e. fold x in e.
          refine (_ @ ap A e @ hAB w).
          rewrite (modulehom_minus A). unfold perturb_step. rewrite hAB.
          exact (minus_minus_cancel _ _)^. }
      exact (inv, inverse_bound C perturb_inv inv c hc).
    Qed.

  End Perturbed.


End Inverse.

(** * 3. Examples *)

Example isinverseop_id_R `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsInverseOp Rabs Rabs idmap idmap
  := ((_, _), (fun _ => idpath, fun _ => idpath)).

Example perturb_step_at `{Funext} (c v : R)
  : perturb_step idmap idmap (fun x => c * x) v = v - c * v
  := idpath.
