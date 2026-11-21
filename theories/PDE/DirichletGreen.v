(** The Green function of [−u'' = f], [u(0) = u(1) = 0], on [(0, 1)]:
    [k(x, y) = min(x, y) − x y], which is [(1 − x) y] for [y ≤ x] and
    [(1 − y) x] for [x ≤ y] ([green_kernel], [green_kernel_le],
    [green_kernel_ge]). For every [f ∈ L²(0, 1)] the weak solution [u]
    of PDE/DirichletWeak is, at every [x ∈ [0, 1]],
    [u(x) = ∫₀¹ k(x, y) f(y) dy] ([dirichlet_green]). On [[0, 1]] the
    kernel's class is [∫₀ʸ (χ_[0, x) − x)], since [∫₀ʸ χ_[0, x) = min(x, y)]
    ([lint_ind]) and [∫₀ʸ 1 = y] ([lint_one]); the formula follows by
    one integration by parts and PDE/DirichletRegular's
    [u' = ⟨∫₀ˣ f, 1⟩ − ∫₀ˣ f]. Examples: the kernel at two points.

    Written here, following J. van Neerven, *Functional Analysis*,
    arXiv 2112.11166v8, pp. 410–411 (the Green function on [(a, b)], here
    [a = 0], [b = 1]) and Problem 11.19, p. 432: for [f ∈ L²(0, 1)],
    [T_k f] lies in [H¹₀(0, 1)] and is a weak solution of [−u'' = f],
    [u(0) = u(1) = 0]. Here the weak solution, unique by
    PDE/DirichletWeak, is shown to be [T_k f]: the two statements are
    equivalent. Part (a) of the problem (compactness, eigenvalues) is not
    proved. Pages rendered and read.

    Contents:
    1. The Green function
    2. Two indefinite integrals
    3. The Green formula
    4. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Integral.
From Quince.Analysis Require Import Primitive.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import IndicatorReal.
From Quince.Measure Require Import LebesgueIntervals.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Inner.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.
From Quince.PDE Require Import IndefiniteIntegral.
From Quince.PDE Require Import IndefiniteIntegralRiemann.
From Quince.PDE Require Import IntegrationByParts.
From Quince.PDE Require Import SobolevH1.
From Quince.PDE Require Import SobolevH10.
From Quince.PDE Require Import DirichletWeak.
From Quince.PDE Require Import DirichletRegular.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The Green function *)

(** Van Neerven's [k(x, y)] on [[0, 1]]. *)
Definition green_kernel `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : R
  := Rmin x y - x * y.

Lemma green_kernel_le `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) (p : y ≤ x)
  : green_kernel x y = (1 - x) * y.
Proof. unfold green_kernel. rewrite (Rmin_right x y p). cring_paths. Qed.

Lemma green_kernel_ge `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) (p : x ≤ y)
  : green_kernel x y = (1 - y) * x.
Proof. unfold green_kernel. rewrite (Rmin_left x y p). cring_paths. Qed.

(** [y ↦ min(x, y)] is [1]-Lipschitz. *)
Lemma continuity_pt_green_kernel `{lem : ExcludedMiddle} `{ua : Univalence} (x y0 : R)
  : continuity_pt (green_kernel x) y0.
Proof.
  refine (continuity_pt_minus (fun y => Rmin x y) (fun y => x * y) y0 _
            (continuity_pt_scal x _ y0 (continuity_pt_id y0))).
  refine (continuity_pt_of_lipschitz _ 1 (fun u v => _) y0).
  pose proof (Rle_abs (u - v)) as a1. pose proof (Rle_abs (- (u - v))) as a2.
  rewrite Rabs_Ropp in a2.
  assert (e : 1 * Rabs (u - v) = Rabs (u - v)) by cring_paths. rewrite e.
  destruct (Rle_lt_dec x u) as [p | p];
    [rewrite (Rmin_left x u p) | rewrite (Rmin_right x u (Rlt_le_incl _ _ p))];
    (destruct (Rle_lt_dec x v) as [q | q];
      [rewrite (Rmin_left x v q) | rewrite (Rmin_right x v (Rlt_le_incl _ _ q))]);
    apply Rabs_le; linarith.
Qed.

Section DirichletGreen.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).

  (** * 2. Two indefinite integrals *)

  (** [∫₀ʸ 1 = y] on [[0, 1]]. *)
  Lemma lint_one `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) (l : 0 ≤ y) (u : y ≤ 1)
    : lint l2i_one y = y.
  Proof.
    change (lint (l2i_class (fun _ => 1) (continuity_pt_const 1)) y = y).
    rewrite (lint_riemann (fun _ => 1) (continuity_pt_const 1) y l u
               (cont_integrable _ (continuity_pt_const 1) 0 y l)).
    rewrite RiemannInt_const. cring_paths.
  Qed.

  (** [∫₀ʸ χ_[0, x) = min(x, y)]. *)
  Lemma lint_ind `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R)
      (lx : 0 ≤ x) (ly : 0 ≤ y) (uy : y ≤ 1)
    : lint (l2i_ind x) y = Rmin x y.
  Proof.
    pose proof (Rmin_r x y) as m1. pose proof (Rmin_glb x y 0 lx ly) as m0.
    rewrite <- (lint_one (Rmin x y) m0 (Rle_trans _ _ _ m1 uy)).
    change (l2_inner mu (rind (ico 0 x)) (rind (ico 0 y))
            = l2_inner mu (fun _ => 1) (rind (ico 0 (Rmin x y)))).
    rewrite !l2_inner_at. apply ap, path_forall. intros t.
    destruct (LEM (ico 0 (Rmin x y) t) _) as [[a b] | n].
    - rewrite (rind_in (ico 0 x) t (a, Rlt_le_trans _ _ _ b (Rmin_l x y))),
        (rind_in (ico 0 y) t (a, Rlt_le_trans _ _ _ b m1)), (rind_in (ico 0 (Rmin x y)) t (a, b)).
      cring_paths.
    - rewrite (rind_out _ t n). destruct (LEM (ico 0 x t) _) as [[a b] | n'].
      + rewrite (rind_out (ico 0 y) t (fun q => n (a, Rmin_glb_lt _ _ _ b (snd q)))). cring_paths.
      + rewrite (rind_out _ t n'). cring_paths.
  Qed.

  (** * 3. The Green formula *)

  (** On [[0, 1]] the class of [k(x, ·)] is [∫₀ʸ (χ_[0, x) − x)]. *)
  Lemma green_kernel_class `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
      (lx : 0 ≤ x) (ux : x ≤ 1)
    : l2i_class (green_kernel x) (continuity_pt_green_kernel x)
      = lint_l2 (l2i_ind x - scalar x l2i_one).
  Proof.
    apply l2i_class_agree. intros y ly uy.
    rewrite lint_plus, lint_neg, lint_scalar, (lint_ind x y lx ly uy), (lint_one y ly uy).
    unfold green_kernel. cring_paths.
  Qed.

  (** Van Neerven's Problem 11.19 (b)–(c): the weak solution is
      [u(x) = ∫₀¹ k(x, y) f(y) dy] on [[0, 1]]. *)
  Theorem dirichlet_green `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : Lp mu 2) (u : H10) (h : IsWeakSolution f u) (x : R) (lx : 0 ≤ x) (ux : x ≤ 1)
    : h1_fun u.1 x = l2_qinner mu (l2i_class (green_kernel x) (continuity_pt_green_kernel x)) f.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    pose proof (dirichlet_weak_derivative f u h) as e.
    destruct u as [[c g] hu]. destruct (fst (h1_zero_iff c g) hu) as [c0 _].
    change (g = scalar (l2_qinner mu (lint_l2 f) l2i_one) l2i_one - lint_l2 f) in e.
    change (c + lint g x = l2_qinner mu (l2i_class (green_kernel x) (continuity_pt_green_kernel x)) f).
    rewrite (green_kernel_class x lx ux), c0, e, lint_plus, lint_neg, lint_scalar, (lint_one x lx ux).
    set (k := l2i_ind x - scalar x l2i_one).
    pose proof (lint_by_parts k f) as b.
    assert (k1 : lint k 1 = 0).
    { unfold k. rewrite lint_plus, lint_neg, lint_scalar, (lint_ind x 1 lx (Rlt_le_incl _ _ Rlt_0_1)
        (Rle_refl _)), (lint_one 1 (Rlt_le_incl _ _ Rlt_0_1) (Rle_refl _)), (Rmin_left x 1 ux).
      cring_paths. }
    assert (kl : l2_qinner mu k (lint_l2 f)
                 = lint (lint_l2 f) x - x * l2_qinner mu (lint_l2 f) l2i_one).
    { unfold k, lint. rewrite (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)),
        (inner_scalar_l (l2_qinner mu)), (inner_sym (l2_qinner mu) (l2i_ind x)),
        (inner_sym (l2_qinner mu) l2i_one).
      cring_paths. }
    rewrite k1, kl in b. linarith.
  Qed.

End DirichletGreen.

(** * 4. Examples *)

Example green_kernel_diag `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : green_kernel x x = x - x * x.
Proof. unfold green_kernel. rewrite (Rmin_left x x (Rle_refl _)). reflexivity. Qed.

Example green_kernel_zero `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) (p : 0 ≤ y)
  : green_kernel 0 y = 0.
Proof. rewrite (green_kernel_ge 0 y p). cring_paths. Qed.
