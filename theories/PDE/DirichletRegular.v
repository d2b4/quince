(** Regularity of the weak solution of [−u'' = f], [u(0) = u(1) = 0], on
    [(0, 1)] for [f ∈ L²(0, 1)]. A [u ∈ H¹₀] whose derivative is
    [m · 1 − ∫₀ˣ f] for some constant [m] is a weak solution
    ([isweaksolution_of_der]), by integration by parts. With
    [m = ⟨∫₀ˣ f, 1⟩] the pair [(0, m · 1 − ∫₀ˣ f)] lies in [H¹₀]
    ([dirichlet_solution]), so it is a weak solution, found without the
    Riesz theorem ([isweaksolution_dirichlet_solution]). By uniqueness
    every weak solution has this derivative
    ([dirichlet_weak_derivative]): [u' = ⟨∫₀ˣ f, 1⟩ − ∫₀ˣ f]. So [u'] has
    weak derivative [−f], and [u ∈ H²(0, 1)] ([dirichlet_h2]).

    Written here, following J. van Neerven, *Functional Analysis*,
    arXiv 2112.11166v8, p. 410, where for [d = 1] the equation is
    integrated twice and the two constants are fixed by
    [u(a) = u(b) = 0]; here the first integration is done in [L²]. The
    weak solutions are those of PDE/DirichletWeak (J. K. Hunter, *Notes
    on Partial Differential Equations*, Definition 4.2, p. 92). Page
    rendered and read.

    Contents:
    1. Weak solutions from their derivative
    2. The explicit solution
    3. The derivative of a weak solution
    4. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Numbers Require Import Linarith.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import AlmostEverywhere.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.PDE Require Import IndefiniteIntegral.
From Quince.PDE Require Import IndefiniteIntegralRiemann.
From Quince.PDE Require Import IntegrationByParts.
From Quince.PDE Require Import WeakDerivative.
From Quince.PDE Require Import SobolevH1.
From Quince.PDE Require Import SobolevH10.
From Quince.PDE Require Import Poincare.
From Quince.PDE Require Import DirichletWeak.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section DirichletRegular.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).

  (** * 1. Weak solutions from their derivative *)

  Lemma lint_neg `{lem : ExcludedMiddle} `{ua : Univalence} (g : Lp mu 2) (x : R)
    : lint (- g) x = - lint g x.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip. exact (inner_neg_l (l2_qinner mu) g (l2i_ind x)).
  Qed.

  Lemma lint_l2_neg `{lem : ExcludedMiddle} `{ua : Univalence} (g : Lp mu 2)
    : lint_l2 (- g) = - lint_l2 g.
  Proof. apply lp_class_eq. exact (ae_of_all mu _ (fun t => lint_neg g t)). Qed.

  (** [u' = m · 1 − ∫₀ˣ f] makes [u] a weak solution: for [v = (0, h)] with
      [⟨h, 1⟩ = 0], [⟨m · 1 − ∫₀ˣ f, h⟩ = ⟨f, ∫₀ˣ h⟩] by parts. *)
  Lemma isweaksolution_of_der `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : Lp mu 2) (u : H10) (m : R) (e : h1_der u.1 = scalar m l2i_one - lint_l2 f)
    : IsWeakSolution f u.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    intros [[c h] hv]. destruct (fst (h1_zero_iff c h) hv) as [c0 h1].
    unfold h10_dirichlet, dirichlet_functional, h1_class. cbn [pr1 fst snd]. rewrite e.
    pose proof (lint_by_parts f h) as b.
    rewrite (lint_right h 1 (Rle_refl _)), h1 in b.
    rewrite c0, (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)),
      (inner_scalar_l (l2_qinner mu)), (inner_plus_r (l2_qinner mu)),
      (inner_scalar_r (l2_qinner mu)), (inner_sym (l2_qinner mu) l2i_one h), h1.
    change (h1_der (0, h)) with h. linarith.
  Qed.

  (** * 2. The explicit solution *)

  (** [m = ⟨∫₀ˣ f, 1⟩ = ∫₀¹ ∫₀ˣ f]. *)
  Lemma h1_zero_dirichlet_solution `{lem : ExcludedMiddle} `{ua : Univalence} (f : Lp mu 2)
    : h1_zero (0, scalar (l2_qinner mu (lint_l2 f) l2i_one) l2i_one - lint_l2 f).
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    apply (snd (h1_zero_iff _ _)). refine (idpath, _).
    rewrite (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)),
      (inner_scalar_l (l2_qinner mu)), l2i_one_inner.
    cring_paths.
  Qed.

  (** [(0, ⟨∫₀ˣ f, 1⟩ · 1 − ∫₀ˣ f)]: the solution [x ↦ m x − ∫₀ˣ ∫₀ᵗ f]. *)
  Definition dirichlet_solution `{lem : ExcludedMiddle} `{ua : Univalence} (f : Lp mu 2) : H10
    := ((0, scalar (l2_qinner mu (lint_l2 f) l2i_one) l2i_one - lint_l2 f);
        h1_zero_dirichlet_solution f).

  (** Existence without the Riesz theorem. *)
  Theorem isweaksolution_dirichlet_solution `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : Lp mu 2)
    : IsWeakSolution f (dirichlet_solution f).
  Proof. exact (isweaksolution_of_der f (dirichlet_solution f) _ idpath). Qed.

  (** * 3. The derivative of a weak solution *)

  (** [u' = ⟨∫₀ˣ f, 1⟩ · 1 − ∫₀ˣ f]. Testing with [(0, k)] for [k ⊥ 1]
      gives [⟨u', k⟩ = − ⟨∫₀ˣ f, k⟩]; the difference [d] of the two sides
      is orthogonal to [1], so to itself. *)
  Theorem dirichlet_weak_derivative `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : Lp mu 2) (u : H10) (h : IsWeakSolution f u)
    : h1_der u.1 = scalar (l2_qinner mu (lint_l2 f) l2i_one) l2i_one - lint_l2 f.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    destruct u as [[c g] hu]. destruct (fst (h1_zero_iff c g) hu) as [c0 g1].
    change (g = scalar (l2_qinner mu (lint_l2 f) l2i_one) l2i_one - lint_l2 f).
    assert (ok : forall k, l2_qinner mu k l2i_one = 0
                -> l2_qinner mu g k = - l2_qinner mu (lint_l2 f) k).
    { intros k k1. pose proof (h ((0, k); snd (h1_zero_iff 0 k) (idpath, k1))) as e.
      unfold h10_dirichlet, dirichlet_functional, h1_class in e. cbn [pr1 fst snd] in e.
      change (l2_qinner mu g k = l2_qinner mu f (scalar 0 l2i_one + lint_l2 k)) in e.
      rewrite (inner_plus_r (l2_qinner mu)), (inner_scalar_r (l2_qinner mu)) in e.
      pose proof (lint_by_parts f k) as b. rewrite (lint_right k 1 (Rle_refl _)), k1 in b.
      linarith. }
    apply (group_eq_of_op_inv (op := plus)). apply (inner_self_zero (l2_qinner mu)).
    set (m := l2_qinner mu (lint_l2 f) l2i_one).
    set (d := g - (scalar m l2i_one - lint_l2 f)).
    assert (d1 : l2_qinner mu d l2i_one = 0).
    { unfold d. rewrite !(inner_plus_l (l2_qinner mu)), !(inner_neg_l (l2_qinner mu)),
        (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)),
        (inner_scalar_l (l2_qinner mu)), l2i_one_inner, g1.
      unfold m. cring_paths. }
    change (l2_qinner mu d d = 0). unfold d at 1.
    rewrite (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)),
      (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)),
      (inner_scalar_l (l2_qinner mu)), (inner_sym (l2_qinner mu) l2i_one d), d1, (ok d d1).
    cring_paths.
  Qed.

  (** [u'] has weak derivative [−f]: [u ∈ H²(0, 1)]. *)
  Theorem dirichlet_h2 `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : Lp mu 2) (u : H10) (h : IsWeakSolution f u)
    : IsWeakDeriv (h1_der u.1) (- f).
  Proof.
    rewrite (dirichlet_weak_derivative f u h).
    assert (e : scalar (l2_qinner mu (lint_l2 f) l2i_one) l2i_one - lint_l2 f
                = h1_class (l2_qinner mu (lint_l2 f) l2i_one, - f)).
    { unfold h1_class. cbn [fst snd]. rewrite lint_l2_neg. reflexivity. }
    rewrite e. exact (weak_deriv_h1 _ (- f)).
  Qed.

End DirichletRegular.

(** * 4. Examples *)

Example dirichlet_solution_at `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (f : Lp (interval_measure 0 1) 2)
  : h1_der (dirichlet_solution f).1
    = scalar (l2_qinner (interval_measure 0 1) (lint_l2 f) l2i_one) l2i_one - lint_l2 f
  := idpath.
