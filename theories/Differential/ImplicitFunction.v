(** The implicit function theorem in Banach spaces. Let [f : E × F → G] be
    strictly differentiable at [(a, b)] with derivative [D], and let
    [w ↦ D (0, w)] have a bounded inverse [C]. Then there are [r, s > 0] and
    [g : E → F] with [g a = b] such that, for [‖x - a‖ < s], [g x] is the
    unique [y] with [‖y - b‖ ≤ r] and [f (x, y) = f (a, b)]; and [g] has
    derivative [u ↦ - C (D (u, 0))] at [a] ([implicit_function]).
    [implicit_function_of_deriv] takes derivatives near [(a, b)] that tend
    to [D] instead of strict differentiability.

    The proof applies the inverse function theorem
    ([inverse_function_fderiv]) to the lift [(x, y) ↦ (x, f (x, y))] of
    Differential/ImplicitLift on the Banach space [E × F]
    (Functional/ProductBanach), and reads [g x] off the second component
    of the local inverse at [(x, f (a, b))]. Its derivative is the chain
    rule through [x ↦ (x, f (a, b))].

    No excluded middle and no choice are used.

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National Taiwan
    University (dated 2012-04-26), 3.3, p. 11, read in the author's PDF on 2026-11-07, and
    J. Lebl, *Basic Analysis II*, version 6.3 (2026-05-15), Theorem 8.5.6,
    p. 55, read in the text, for the [R]ⁿ case and the derivative
    [g' (p) = - (A_y)⁻¹ A_x]. The conclusion is weaker than theirs: Wang's
    [g] is the unique continuous one and is [Cᵖ], Lebl's is [C¹] on an open
    [W]; here [g x] is unique in a closed ball for each [x], [g] has a
    derivative at [a] only, and no continuity of [g] is proved. The
    hypothesis is weaker too: [f] strictly differentiable at [(a, b)].

    Contents:
    1. The implicit function theorem
    2. Example

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Reals Require Import Axioms Derived MinMax Abs.
From Quince.Algebra Require Import Module ModuleHom ProductRing ProductModule.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear ProductNorm
  ProductBanach.
From Quince.Differential Require Import FDeriv FDerivChain StrictDeriv InverseFunctionDeriv
  ImplicitLift.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The implicit function theorem *)

Theorem implicit_function `{Funext} {E F G : Type} `{Plus E, Zero E, Neg E, Scalar R E}
  `{Plus F, Zero F, Neg F, Scalar R F} `{Plus G, Zero G, Neg G, Scalar R G} (nE : E -> R)
  (nF : F -> R) (nG : G -> R) `{!IsBanach E nE} `{!IsBanach F nF} `{!IsNormed G nG}
  (f : E * F -> G) (D : E * F -> G) (C : G -> F)
  `{!IsBoundedLinear (K := R) (prod_norm nE nF) nG D} `{!IsBoundedLinear (K := R) nG nF C}
  (hCD : forall w, C (D (0, w)) = w) (hDC : forall z, D (0, C z) = z) (a : E) (b : F)
  (hs : IsStrictAt (prod_norm nE nF) nG f D (a, b))
  : merely {r : R & {s : R & {g : E -> F & prod (prod (prod (0 < r) (0 < s)) (g a = b))
      (prod (forall x, nE (x - a) < s
               -> prod (prod (nF (g x - b) ≤ r) (f (x, g x) = f (a, b)))
                    (forall y, nF (y - b) ≤ r -> f (x, y) = f (a, b) -> y = g x))
        (HasFDerivAt nE nF g a (fun u => - C (D (u, 0)))))}}}.
Proof.
  pose proof (bounded_const (prod_norm nE nG) (prod_norm nE nF) (lift_inverse D C)) as kb.
  strip_truncations. destruct kb as [KB [hK0 hK]].
  pose proof (inverse_function_fderiv (prod_norm nE nF) (prod_norm nE nG) (implicit_lift f)
    (fun v => (fst v, D v)) (lift_inverse D C) (lift_inverse_left nE nF nG D C hCD)
    (lift_inverse_right nE nF nG D C hDC) KB hK0 hK (a, b)
    (strict_implicit_lift nE nF nG f D (a, b) hs)) as ift.
  refine (Trunc_functor (-1) _ ift). intros [r [s [g' [[[pr ps] spec] dg]]]].
  set (c := f (a, b)).
  (* Below [min s r], the point [(x, c)] is within [s] of the lift of
     [(a, b)], and [(x, y)] within [r] of [(a, b)] when [‖y - b‖ ≤ r]. *)
  assert (key : forall x, nE (x - a) < Rmin s r
     -> prod (prod (nF (snd (g' (x, c)) - b) ≤ r) (f (x, snd (g' (x, c))) = c))
          (forall y, nF (y - b) ≤ r -> f (x, y) = c -> y = snd (g' (x, c)))).
  { intros x hx.
    assert (hq : prod_norm nE nG ((x, c) - implicit_lift f (a, b)) < s).
    { change (Rmax (nE (x - a)) (nG (c - c)) < s).
      rewrite (group_inv_r (op := plus) c), (normed_norm_zero Rabs nG).
      exact (Rmax_lub_lt _ _ _ (Rlt_le_trans _ _ _ hx (Rmin_l _ _)) ps). }
    destruct (spec (x, c) hq) as [[hb hfix] huniq].
    assert (ep : g' (x, c) = (x, snd (g' (x, c)))) by exact (path_prod' (ap fst hfix) idpath).
    refine ((Rle_trans _ _ _ (Rmax_r _ _) hb, (ap f ep)^ @ ap snd hfix), fun y hy fy => _).
    refine (ap snd (huniq (x, y) _ (ap (pair x) fy))).
    exact (Rmax_lub _ _ _ (Rlt_le_incl _ _ (Rlt_le_trans _ _ _ hx (Rmin_r _ _))) hy). }
  pose proof (Rmin_pos _ _ ps pr) as psr.
  assert (ha : nE (a - a) < Rmin s r).
  { rewrite (group_inv_r (op := plus) a), (normed_norm_zero Rabs nE). exact psr. }
  assert (ga : snd (g' (a, c)) = b).
  { refine ((snd (key a ha) b _ idpath)^).
    rewrite (group_inv_r (op := plus) b), (normed_norm_zero Rabs nF). exact (Rlt_le_incl _ _ pr). }
  refine (r; (Rmin s r; (fun x => snd (g' (x, c)); (((pr, psr), ga), (key, _))))).
  pose proof (fderiv_compose nE (prod_norm nE nG) (prod_norm nE nF) (fun x => (x, c)) g' a _ _
    (fderiv_pair_const nE nG c a) dg) as d1.
  pose proof (fderiv_compose nE (prod_norm nE nF) nF _ snd a _ snd d1
    (fderiv_bounded_linear (prod_norm nE nF) nF snd _)) as d2.
  assert (e : (fun v => snd (lift_inverse D C (v, 0))) = (fun u => - C (D (u, 0)))).
  { apply path_forall. intro u. unfold lift_inverse; cbn.
    exact (ap C (monoid_unit_l (op := plus) _) @ modulehom_neg C _). }
  exact (transport (HasFDerivAt nE nF (fun x => snd (g' (x, c))) a) e d2).
Qed.

(** With derivatives [L z] near [(a, b)] tending to [D], as the hint's
    statement has it; [strict_of_deriv] gives the strictness. *)
Corollary implicit_function_of_deriv `{Funext} {E F G : Type} `{Plus E, Zero E, Neg E, Scalar R E}
  `{Plus F, Zero F, Neg F, Scalar R F} `{Plus G, Zero G, Neg G, Scalar R G} (nE : E -> R)
  (nF : F -> R) (nG : G -> R) `{!IsBanach E nE} `{!IsBanach F nF} `{!IsNormed G nG}
  (f : E * F -> G) (L : E * F -> E * F -> G) (D : E * F -> G) (C : G -> F)
  `{!IsBoundedLinear (K := R) (prod_norm nE nF) nG D} `{!IsBoundedLinear (K := R) nG nF C}
  (hCD : forall w, C (D (0, w)) = w) (hDC : forall z, D (0, C z) = z) (a : E) (b : F)
  (r0 : R) (pr0 : 0 < r0)
  (hd : forall z, prod_norm nE nF (z - (a, b)) < r0 -> HasFDerivAt (prod_norm nE nF) nG f z (L z))
  (hc : forall eps, 0 < eps
        -> merely {d : R & prod (0 < d)
             (forall z v, prod_norm nE nF (z - (a, b)) < d
              -> nG (L z v - D v) ≤ eps * prod_norm nE nF v)})
  : merely {r : R & {s : R & {g : E -> F & prod (prod (prod (0 < r) (0 < s)) (g a = b))
      (prod (forall x, nE (x - a) < s
               -> prod (prod (nF (g x - b) ≤ r) (f (x, g x) = f (a, b)))
                    (forall y, nF (y - b) ≤ r -> f (x, y) = f (a, b) -> y = g x))
        (HasFDerivAt nE nF g a (fun u => - C (D (u, 0)))))}}}.
Proof.
  exact (implicit_function nE nF nG f D C hCD hDC a b
           (strict_of_deriv (prod_norm nE nF) nG f L D (a, b) r0 pr0 hd hc)).
Qed.

(** * 2. Example

    The point [(x, f (a, b))] lies within [s] of the lift of [(a, b)] when
    [x] lies within [s] of [a]: its distance is a maximum with [0]. *)

Example lift_dist_at (f : R * R -> R) (a b x : R)
  : prod_norm Rabs Rabs ((x, f (a, b)) - implicit_lift f (a, b))
    = Rmax (Rabs (x - a)) (Rabs (f (a, b) - f (a, b)))
  := idpath.

End Classical.
