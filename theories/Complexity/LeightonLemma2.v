(** Leighton's Lemma 2: for [g ≥ 0] bounded between [c₁ g x] and
    [c₂ g x] on a window [[y, x]] with [β x ≤ y ≤ β' x] and [x ≥ 1],
    [x^p ∫_y^x g(u) / u^(p+1) du] lies between
    [(1 - β') c₁ / max(1, β^(p+1)) g x] and [c₄ g x], with [c₄] the
    constant [leighton_c4 β p c₂] of Lemma 1. It is Lemma 1 on the
    window [[y, x]]: the integrand is bounded as on [[β x, x]], and the
    window's length lies between [(1 - β') x] and [(1 - β) x].

    Original, following Leighton, "Notes on better master theorems for
    divide-and-conquer recurrences" (MIT, 1996-10-09), Section 3,
    Lemma 2, page 6, read in the rendered page. The notes state the
    lemma for the perturbed arguments of Equation 2; here the window is
    any [[y, x]] in [[β x, β' x]], and the integrability of
    [g(u) / u^(p+1)] on it is a hypothesis. Until 2026-11-05 this was
    section 1 of [Complexity/AkraBazziPerturbed] (S18-8).

    Layer: Complexity.
    Dependencies: Complexity LeightonLemma; Analysis Rpower, Integral,
    IntegralLinear; Numbers Linarith; Reals Axioms, Derived, Ring,
    Order, Inequalities, MinMax; Hierarchy Operations, Notations; HoTT
    Basics, Types; Stdlib Setoid, Morphisms, Ring, Field.

    License: MIT (this repository's LICENSE). *)

From Stdlib Require Import Setoid Morphisms Ring Field.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Rpower Integral IntegralLinear.
From Quince.Complexity Require Import LeightonLemma.

Local Open Scope hierarchy_scope.

(** Leighton's Lemma 2 for one window [[y, x]] with [β x ≤ y ≤ β' x],
    with its explicit constants. *)
Theorem leighton_lemma2 (g : R -> R) (beta beta' p c1 c2 x y : R) (hb : 0 < beta)
  (hc1 : 0 ≤ c1) (hgx : 0 ≤ g x)
  (hg : forall u, y ≤ u -> u ≤ x -> prod (c1 * g x ≤ g u) (g u ≤ c2 * g x)) (hx : 1 ≤ x)
  (hl : beta * x ≤ y) (hr : y ≤ beta' * x) (hyx : y ≤ x)
  (pr : Riemann_integrable (fun u => g u / Rpower u (p + 1)) y x)
  : prod ((1 - beta') * c1 / Rmax 1 (Rpower beta (p + 1)) * g x ≤ Rpower x p * RiemannInt _ _ _ pr)
      (Rpower x p * RiemannInt _ _ _ pr ≤ leighton_c4 beta p c2 * g x).
Proof.
  assert (hx0 : 0 < x) by linarith.
  pose proof (Rpower_pos x p) as hP.
  pose proof (Rpower_pos x (p + 1)) as hX.
  pose proof (Rmin_1_Rpower_pos beta (p + 1)) as hm.
  pose proof (Rmax_1_Rpower_pos beta (p + 1)) as hM.
  destruct (RiemannInt_bounds _ _ _ _ _ pr
    (fun u hl' hr' => fst (integrand_window_at g beta p c1 c2 x u hb hx hc1 hgx
                             (fst (hg u hl' hr')) (snd (hg u hl' hr'))
                             (Rle_trans _ _ _ hl hl') hr'))
    (fun u hl' hr' => snd (integrand_window_at g beta p c1 c2 x u hb hx hc1 hgx
                             (fst (hg u hl' hr')) (snd (hg u hl' hr'))
                             (Rle_trans _ _ _ hl hl') hr'))) as [lo hi].
  assert (hbx : beta * x ≤ x) by linarith.
  pose proof (snd (hg x hyx (Rle_refl x))) as hc2g.
  pose proof (Rmult_le_pos _ _ hc1 hgx) as hcg.
  assert (hcg2 : 0 ≤ c2 * g x) by linarith.
  assert (w1 : (1 - beta') * x ≤ x - y)
    by (assert (e : (1 - beta') * x = x - beta' * x) by ring_paths; linarith).
  assert (w2 : x - y ≤ (1 - beta) * x)
    by (assert (e : (1 - beta) * x = x - beta * x) by ring_paths; linarith).
  pose proof (Rmult_lt_0_compat _ _ hX hM) as hXM.
  pose proof (Rmult_lt_0_compat _ _ hX hm) as hXm.
  pose proof (Rmult_le_compat_l _ _ _
    (Rmult_le_pos _ _ hcg (Rlt_le_incl _ _ (Rinv_pos _ hXM))) w1) as k1.
  pose proof (Rmult_le_compat_l _ _ _
    (Rmult_le_pos _ _ hcg2 (Rlt_le_incl _ _ (Rinv_pos _ hXm))) w2) as k2.
  change (x - y) with (x + - y) in k1, k2.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hP) (Rle_trans _ _ _ k1 lo)) as lo'.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hP) (Rle_trans _ _ _ hi k2)) as hi'.
  rewrite (Rpower_plus p 1 x), (Rpower_1 x hx0) in lo', hi'.
  unfold leighton_c4.
  split.
  - refine (Rle_trans _ _ _ (Rle_of_eq _ _ _) lo'). field_lra.
  - refine (Rle_trans _ _ _ hi' (Rle_of_eq _ _ _)). field_lra.
Qed.
