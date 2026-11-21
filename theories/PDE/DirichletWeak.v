(** Weak solutions of the Dirichlet problem [−u'' = f], [u(0) = u(1) = 0]
    on [(0, 1)], for [f ∈ L²(0, 1)]. The functional
    [F_f(u) = ⟨f, u⟩] on PDE/SobolevH10's [H¹₀] is linear
    ([dirichlet_functional]) and bounded for the Dirichlet inner product
    [⟨u', v'⟩] of PDE/Poincare, [|F_f(u)| ≤ ‖f‖ ‖u'‖], by
    Cauchy–Schwarz and the Poincaré inequality [‖u‖ ≤ ‖u'‖]
    ([dirichlet_functional_bound]). A weak solution is a [u ∈ H¹₀] with
    [⟨u', v'⟩ = ⟨f, v⟩] for every [v ∈ H¹₀] ([IsWeakSolution]). One
    exists, by the Riesz representation theorem
    ([dirichlet_weak_solution]) and by the Lax–Milgram theorem for the
    Dirichlet form ([dirichlet_weak_lax_milgram]); it is unique
    ([dirichlet_weak_unique]); and [‖u'‖ ≤ ‖f‖], by testing with [u]
    ([dirichlet_weak_bound]). Examples: the two definitions unfold to
    their statements.

    Written here, following J. K. Hunter, *Notes on Partial Differential
    Equations* (UC Davis, revised 2014-06-18), Definition 4.2 and the
    functional [F_f], p. 92, and Theorem 4.11, p. 99 (existence and
    uniqueness by the Riesz theorem on [H¹₀] with the inner product
    (4.12)), for [Ω = (0, 1)] and [f ∈ L²], not a general [f ∈ H⁻¹];
    Theorem 4.20, p. 103 (Lax–Milgram), applied to the Dirichlet form;
    and J. van Neerven, *Functional Analysis*, arXiv 2112.11166v8,
    Theorem 11.44, p. 412, whose bound [‖u‖_{H¹₀} ≤ C ‖f‖₂] holds here
    with [C = 1]. Van Neerven's weak solutions are tested against
    [C_c^∞(D)], Hunter's (and these) against [H¹₀]. All pages rendered
    and read.

    Contents:
    1. The functional of [f]
    2. Weak solutions
    3. Existence, uniqueness and the bound
    4. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Algebra Require Import Submodule.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import LinearFunctional.
From Quince.Topology Require Import BilinearForm.
From Quince.Topology Require Import Riesz.
From Quince.Topology Require Import LaxMilgram.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.PDE Require Import SobolevH1.
From Quince.PDE Require Import SobolevH10.
From Quince.PDE Require Import Poincare.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section DirichletWeak.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).
  Local Notation N := (inner_norm (l2_qinner mu)).

  (** * 1. The functional of [f] *)

  (** [F_f(u) = ⟨f, u⟩]. *)
  Definition dirichlet_functional `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : Lp mu 2) (u : H10) : R
    := l2_qinner mu f (h1_class u.1).

  Global Instance ismodulehom_dirichlet_functional `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : Lp mu 2)
    : IsModuleHom (R := R) (dirichlet_functional f).
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    split.
    - intros u v. unfold dirichlet_functional. cbn.
      rewrite h1_class_plus. exact (inner_plus_r (l2_qinner mu) _ _ _).
    - intros a u. unfold dirichlet_functional. cbn.
      rewrite h1_class_scalar. exact (inner_scalar_r (l2_qinner mu) _ _ _).
  Qed.

  (** [|F_f(u)| ≤ ‖f‖ ‖u'‖]. *)
  Lemma dirichlet_functional_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : Lp mu 2) (u : H10)
    : Rabs (dirichlet_functional f u) ≤ N f * N (h1_der u.1).
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    destruct u as [p [z0 z1]].
    refine (Rle_trans _ _ _ (inner_abs_le_norm (l2_qinner mu) f (h1_class p)) _).
    exact (Rmult_le_compat_l _ _ _ (inner_norm_nonneg _ f) (poincare_interval p z0)).
  Qed.

  Lemma isbounded_dirichlet_functional `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : Lp mu 2)
    : IsBounded h10_dirichlet (dirichlet_functional f).
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    exact (tr (N f; (inner_norm_nonneg _ f, fun u => dirichlet_functional_bound f u))).
  Qed.

  (** * 2. Weak solutions *)

  (** Hunter's Definition 4.2 on [(0, 1)]: [⟨u', v'⟩ = ⟨f, v⟩] for every
      [v ∈ H¹₀]. *)
  Definition IsWeakSolution `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : Lp mu 2) (u : H10) : Type
    := forall v : H10, h10_dirichlet u v = dirichlet_functional f v.

  (** * 3. Existence, uniqueness and the bound *)

  (** Hunter's Theorem 4.11, existence: the Riesz representation of
      [F_f] for the Dirichlet inner product. *)
  Theorem dirichlet_weak_solution `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : Lp mu 2)
    : {u : H10 & IsWeakSolution f u}.
  Proof.
    pose proof ishilbert_h10_dirichlet as hh.
    destruct (riesz h10_dirichlet (dirichlet_functional f) (isbounded_dirichlet_functional f))
      as [u hu].
    exact (u; fun v => (hu v)^).
  Qed.

  (** The same solution by Lax–Milgram, with the Dirichlet form bounded
      and coercive with constants [1]. *)
  Theorem dirichlet_weak_lax_milgram `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : Lp mu 2)
    : {u : H10 & IsWeakSolution f u}.
  Proof.
    pose proof ishilbert_h10_dirichlet as hh.
    pose proof isinnerproduct_h10_dirichlet as hi.
    exact (lax_milgram h10_dirichlet h10_dirichlet 1 (isboundedform_inner h10_dirichlet) 1
             (iscoercive_inner h10_dirichlet) (dirichlet_functional f)
             (isbounded_dirichlet_functional f)).
  Qed.

  Theorem dirichlet_weak_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : Lp mu 2) (u u' : H10) (h : IsWeakSolution f u) (h' : IsWeakSolution f u')
    : u = u'.
  Proof.
    pose proof isinnerproduct_h10_dirichlet as hi.
    exact (lax_milgram_unique h10_dirichlet h10_dirichlet 1 (iscoercive_inner h10_dirichlet)
             (dirichlet_functional f) u u' h h').
  Qed.

  (** Van Neerven's bound with [C = 1]: [‖u'‖ ≤ ‖f‖]. *)
  Theorem dirichlet_weak_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : Lp mu 2) (u : H10) (h : IsWeakSolution f u)
    : N (h1_der u.1) ≤ N f.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    pose proof (inner_norm_nonneg (l2_qinner mu) (h1_der u.1)) as x0.
    pose proof (inner_norm_nonneg (l2_qinner mu) f) as a0.
    pose proof (Rle_trans _ _ _ (Rle_abs _) (dirichlet_functional_bound f u)) as b.
    rewrite <- (h u) in b. unfold h10_dirichlet in b.
    rewrite <- (inner_norm_square (l2_qinner mu)) in b.
    destruct (Rle_lt_dec (N (h1_der u.1)) 0) as [l | l]; [linarith |].
    exact (Rmult_le_reg_r _ _ _ l b).
  Qed.

End DirichletWeak.

(** * 4. Examples *)

Example dirichlet_functional_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (f : Lp (interval_measure 0 1) 2) (u : H10)
  : dirichlet_functional f u = l2_qinner (interval_measure 0 1) f (h1_class u.1)
  := idpath.

Example isweaksolution_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (f : Lp (interval_measure 0 1) 2) (u : H10)
  : IsWeakSolution f u = forall v : H10, h10_dirichlet u v = dirichlet_functional f v
  := idpath.
