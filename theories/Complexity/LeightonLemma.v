(** Leighton's Lemma 1, the integral estimate behind the Akra–Bazzi
    theorem. A function [g] has polynomial growth for a ratio
    [0 < b] with constants [c₁], [c₂] when [c₁ g x ≤ g u ≤ c₂ g x] for
    [x ≥ 1] and [u ∈ [b x, x]]. For such a [g], nonnegative at [x ≥ 1],
    and any real [p],
    [c₃ g x ≤ x^p ∫_{b x}^x g(u) / u^(p+1) du ≤ c₄ g x], with
    [c₃ = (1 - b) c₁ / max (1, b^(p+1))] and
    [c₄ = (1 - b) c₂ / min (1, b^(p+1))]: on the window [[b x, x]] the
    power [u^(p+1)] lies between [x^(p+1) min (1, b^(p+1))] and
    [x^(p+1) max (1, b^(p+1))], so the integrand is bounded by
    constants, and the integral by those constants times [(1 - b) x].
    For [k] ratios [b i ∈ (0, 1)] with common [c₁, c₂ > 0], one pair of
    positive constants serves every [i < k].

    Original, following Leighton, "Notes on better master theorems for
    divide-and-conquer recurrences" (MIT, 1996-10-09), Lemma 1, page 3,
    with the polynomial-growth condition of page 2, both read in the
    rendered pages. Two departures. The notes take the integral to
    exist; here its integrability on [[b x, x]] is a hypothesis, since
    polynomial growth does not give it. And the notes' bound for [c₃]
    has [c₂] where the line above it has [c₁]; [c₁] is meant, and
    [leighton_c3] uses it. Here [u^q] is [Rpower u q], [exp (q ln u)].

    Contents:
    1. Polynomial growth and the constants
    2. Powers over the window
    3. Lemma 1
    4. Uniform constants
    5. Examples

    Layer: Complexity.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Rpower Integral IntegralLinear.

Local Open Scope hierarchy_scope.

(** * 1. Polynomial growth and the constants *)

(** Leighton's polynomial-growth condition for one ratio [b]. *)
Definition poly_growth (b c1 c2 : R) (g : R -> R) : Type
  := forall x u, 1 ≤ x -> b * x ≤ u -> u ≤ x -> prod (c1 * g x ≤ g u) (g u ≤ c2 * g x).

Example poly_growth_const `{ua : Univalence} (b c : R) : poly_growth b 1 1 (fun _ => c).
Proof. intros x u _ _ _. rewrite Rmult_1_l. exact (Rle_refl _, Rle_refl _). Qed.

Definition leighton_c3 `{lem : ExcludedMiddle} `{ua : Univalence}
  (b p c1 : R) : R := (1 - b) * c1 / Rmax 1 (Rpower b (p + 1)).

Definition leighton_c4 `{lem : ExcludedMiddle} `{ua : Univalence}
  (b p c2 : R) : R := (1 - b) * c2 / Rmin 1 (Rpower b (p + 1)).

Lemma Rmin_1_Rpower_pos `{lem : ExcludedMiddle} `{ua : Univalence}
  (b q : R) : 0 < Rmin 1 (Rpower b q).
Proof. exact (Rmin_case (fun t => 0 < t) _ _ Rlt_0_1 (Rpower_pos _ _)). Qed.

Lemma Rmax_1_Rpower_pos `{lem : ExcludedMiddle} `{ua : Univalence}
  (b q : R) : 0 < Rmax 1 (Rpower b q).
Proof. exact (Rmax_case (fun t => 0 < t) _ _ Rlt_0_1 (Rpower_pos _ _)). Qed.

Lemma leighton_c3_pos `{lem : ExcludedMiddle} `{ua : Univalence}
  (b p c1 : R) (hb : b < 1) (hc1 : 0 < c1) : 0 < leighton_c3 b p c1.
Proof.
  exact (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ (ltac:(linarith) : 0 < 1 - b) hc1) (Rmax_1_Rpower_pos _ _)).
Qed.

Lemma leighton_c4_pos `{lem : ExcludedMiddle} `{ua : Univalence}
  (b p c2 : R) (hb : b < 1) (hc2 : 0 < c2) : 0 < leighton_c4 b p c2.
Proof.
  exact (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ (ltac:(linarith) : 0 < 1 - b) hc2) (Rmin_1_Rpower_pos _ _)).
Qed.

(** At [p = -1] the power [b^(p+1)] is [1], and both constants are
    [(1 - b) c]. *)
Lemma Rpower_neg1_plus1 `{lem : ExcludedMiddle} `{ua : Univalence} (b : R) : Rpower b (-1 + 1) = 1.
Proof. rewrite Rplus_opp_l. exact (Rpower_O b). Qed.

Example leighton_c3_neg1 `{lem : ExcludedMiddle} `{ua : Univalence}
  (b c1 : R) : leighton_c3 b (-1) c1 = (1 - b) * c1.
Proof.
  unfold leighton_c3. rewrite Rpower_neg1_plus1, (Rmax_left 1 1 (Rle_refl 1)). cfield_paths.
Qed.

Example leighton_c4_neg1 `{lem : ExcludedMiddle} `{ua : Univalence}
  (b c2 : R) : leighton_c4 b (-1) c2 = (1 - b) * c2.
Proof.
  unfold leighton_c4. rewrite Rpower_neg1_plus1, (Rmin_left 1 1 (Rle_refl 1)). cfield_paths.
Qed.

(** * 2. Powers over the window *)

(** For [u ∈ [b x, x]], [u^q] lies between [x^q min (1, b^q)] and
    [x^q max (1, b^q)], whatever the sign of [q]. *)
Lemma Rpower_window `{lem : ExcludedMiddle} `{ua : Univalence}
  (b x u q : R) (hb : 0 < b) (hx : 0 < x) (hl : b * x ≤ u) (hr : u ≤ x)
  : prod (Rpower x q * Rmin 1 (Rpower b q) ≤ Rpower u q)
      (Rpower u q ≤ Rpower x q * Rmax 1 (Rpower b q)).
Proof.
  assert (hbx : 0 < b * x) by exact (Rmult_lt_0_compat _ _ hb hx).
  assert (hu : 0 < u) by linarith.
  pose proof (ln_le _ _ hbx hl) as h1. pose proof (ln_le _ _ hu hr) as h2.
  rewrite (ln_mult _ _ hb hx) in h1.
  assert (ex : Rpower x q * Rpower b q = exp (q * (ln b + ln x))).
  { rewrite !Rpower_unfold, <- exp_plus. apply ap. cring_paths. }
  pose proof (Rpower_pos x q) as hxq.
  rewrite (Rpower_unfold u q).
  destruct (Rle_lt_dec 0 q) as [hq | hq].
  - pose proof (Rmult_le_compat_l _ _ _ hq h1) as k1.
    pose proof (Rmult_le_compat_l _ _ _ hq h2) as k2.
    split.
    + refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hxq) (Rmin_r 1 _)) _).
      rewrite ex. exact (exp_le _ _ k1).
    + refine (Rle_trans _ _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hxq) (Rmax_l 1 _))).
      rewrite Rmult_1_r, Rpower_unfold. exact (exp_le _ _ k2).
  - assert (hq' : 0 ≤ - q) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ hq' h1) as k1.
    pose proof (Rmult_le_compat_l _ _ _ hq' h2) as k2.
    split.
    + refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hxq) (Rmin_l 1 _)) _).
      rewrite Rmult_1_r, Rpower_unfold. refine (exp_le _ _ _). linarith.
    + refine (Rle_trans _ _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hxq) (Rmax_r 1 _))).
      rewrite ex. refine (exp_le _ _ _). linarith.
Qed.

(** The integrand [g u / u^(p+1)] at one point [u] of the window,
    between constants, from the growth bounds at [u] alone. *)
Lemma integrand_window_at `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> R) (b p c1 c2 x u : R) (hb : 0 < b) (hx : 1 ≤ x)
  (hc1 : 0 ≤ c1) (hgx : 0 ≤ g x) (g1 : c1 * g x ≤ g u) (g2 : g u ≤ c2 * g x)
  (hl : b * x ≤ u) (hr : u ≤ x)
  : prod (c1 * g x / (Rpower x (p + 1) * Rmax 1 (Rpower b (p + 1))) ≤ g u / Rpower u (p + 1))
      (g u / Rpower u (p + 1) ≤ c2 * g x / (Rpower x (p + 1) * Rmin 1 (Rpower b (p + 1)))).
Proof.
  assert (hx0 : 0 < x) by linarith.
  destruct (Rpower_window b x u (p + 1) hb hx0 hl hr) as [w1 w2].
  pose proof (Rpower_pos x (p + 1)) as hX. pose proof (Rpower_pos u (p + 1)) as hU.
  pose proof (Rmult_lt_0_compat _ _ hX (Rmin_1_Rpower_pos b (p + 1))) as hXm.
  pose proof (Rmult_lt_0_compat _ _ hX (Rmax_1_Rpower_pos b (p + 1))) as hXM.
  pose proof (Rmult_le_pos _ _ hc1 hgx) as hcg.
  assert (hgu : 0 ≤ g u) by linarith.
  split.
  - refine (Rle_trans _ (g u / (Rpower x (p + 1) * Rmax 1 (Rpower b (p + 1)))) _ _ _).
    + exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hXM)) g1).
    + exact (Rmult_le_compat_l _ _ _ hgu (Rinv_le_contravar _ _ hU w2)).
  - refine (Rle_trans _ (g u / (Rpower x (p + 1) * Rmin 1 (Rpower b (p + 1)))) _ _ _).
    + exact (Rmult_le_compat_l _ _ _ hgu (Rinv_le_contravar _ _ hXm w1)).
    + exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hXm)) g2).
Qed.

(** The integrand [g u / u^(p+1)] on the window, between constants. *)
Lemma integrand_window `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> R) (b p c1 c2 x u : R) (hb : 0 < b) (hx : 1 ≤ x)
  (hc1 : 0 ≤ c1) (hgx : 0 ≤ g x) (hg : poly_growth b c1 c2 g) (hl : b * x ≤ u) (hr : u ≤ x)
  : prod (c1 * g x / (Rpower x (p + 1) * Rmax 1 (Rpower b (p + 1))) ≤ g u / Rpower u (p + 1))
      (g u / Rpower u (p + 1) ≤ c2 * g x / (Rpower x (p + 1) * Rmin 1 (Rpower b (p + 1)))).
Proof.
  destruct (hg x u hx hl hr) as [g1 g2].
  exact (integrand_window_at g b p c1 c2 x u hb hx hc1 hgx g1 g2 hl hr).
Qed.

(** * 3. Lemma 1 *)

(** Leighton's Lemma 1 for one ratio [b], with its explicit constants. *)
Theorem leighton_lemma1 `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> R) (b p c1 c2 x : R) (hb : 0 < b) (hc1 : 0 ≤ c1)
  (hgx : 0 ≤ g x) (hg : poly_growth b c1 c2 g) (hx : 1 ≤ x)
  (pr : Riemann_integrable (fun u => g u / Rpower u (p + 1)) (b * x) x)
  : prod (leighton_c3 b p c1 * g x ≤ Rpower x p * RiemannInt _ _ _ pr)
      (Rpower x p * RiemannInt _ _ _ pr ≤ leighton_c4 b p c2 * g x).
Proof.
  assert (hx0 : 0 < x) by linarith.
  pose proof (Rpower_pos x p) as hP.
  pose proof (Rmin_1_Rpower_pos b (p + 1)) as hm.
  pose proof (Rmax_1_Rpower_pos b (p + 1)) as hM.
  destruct (RiemannInt_bounds _ _ _ _ _ pr
    (fun u hl hr => fst (integrand_window g b p c1 c2 x u hb hx hc1 hgx hg hl hr))
    (fun u hl hr => snd (integrand_window g b p c1 c2 x u hb hx hc1 hgx hg hl hr))) as [lo hi].
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hP) lo) as lo'.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hP) hi) as hi'.
  rewrite (Rpower_plus p 1 x), (Rpower_1 x hx0) in lo', hi'.
  unfold leighton_c3, leighton_c4.
  split.
  - refine (Rle_trans _ _ _ (Rle_of_eq _ _ _) lo'). cfield_lra.
  - refine (Rle_trans _ _ _ hi' (Rle_of_eq _ _ _)). cfield_lra.
Qed.

(** * 4. Uniform constants *)

(** Finitely many positive reals have a positive lower and upper bound. *)
Lemma range_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) (f : nat -> R) (hf : forall i, (i < k)%nat -> 0 < f i)
  : {m : R & {M : R & prod (prod (0 < m) (0 < M))
      (forall i, (i < k)%nat -> prod (m ≤ f i) (f i ≤ M))}}.
Proof.
  induction k as [|k IH].
  - exists 1, 1. refine ((Rlt_0_1, Rlt_0_1), _). intros i hi. elim (not_lt_zero_r i hi).
  - destruct (IH (fun i hi => hf i (leq_trans hi (leq_succ_r (leq_refl k)))))
      as [m [M [[hm hM] h]]].
    pose proof (hf k (leq_refl _)) as hk.
    exists (Rmin m (f k)), (Rmax M (f k)).
    refine ((Rmin_case (fun t => 0 < t) _ _ hm hk, Rmax_case (fun t => 0 < t) _ _ hM hk), _).
    intros i hi.
    destruct (dec (i = k)) as [e | ne].
    + destruct e^. exact (Rmin_r _ _, Rmax_r _ _).
    + destruct (fst neq_iff_lt_or_gt ne) as [l | l].
      * destruct (h i l) as [h1 h2].
        exact (Rle_trans _ _ _ (Rmin_l _ _) h1, Rle_trans _ _ _ h2 (Rmax_l _ _)).
      * elim (lt_irrefl k (leq_trans l (equiv_leq_succ _ _ hi))).
Qed.

(** Lemma 1 as Leighton states it: for ratios [b i ∈ (0, 1)], [i < k],
    sharing the growth constants [c₁, c₂ > 0], positive [c₃], [c₄]
    that serve every [i] and every [x ≥ 1]. *)
Theorem leighton_lemma1_uniform `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) (b : nat -> R) (p c1 c2 : R) (g : R -> R)
  (hb0 : forall i, (i < k)%nat -> 0 < b i) (hb1 : forall i, (i < k)%nat -> b i < 1)
  (hc1 : 0 < c1) (hc2 : 0 < c2) (hg0 : forall x, 1 ≤ x -> 0 ≤ g x)
  (hg : forall i, (i < k)%nat -> poly_growth (b i) c1 c2 g)
  : {c3 : R & {c4 : R & prod (prod (0 < c3) (0 < c4))
      (forall i x (hi : (i < k)%nat) (hx : 1 ≤ x)
         (pr : Riemann_integrable (fun u => g u / Rpower u (p + 1)) (b i * x) x),
       prod (c3 * g x ≤ Rpower x p * RiemannInt _ _ _ pr)
         (Rpower x p * RiemannInt _ _ _ pr ≤ c4 * g x))}}.
Proof.
  destruct (range_bounds k (fun i => leighton_c3 (b i) p c1)
    (fun i hi => leighton_c3_pos _ _ _ (hb1 i hi) hc1)) as [m [M3 [[hm _] h3]]].
  destruct (range_bounds k (fun i => leighton_c4 (b i) p c2)
    (fun i hi => leighton_c4_pos _ _ _ (hb1 i hi) hc2)) as [m4 [M [[_ hM] h4]]].
  exists m, M. refine ((hm, hM), _). intros i x hi hx pr.
  pose proof (hg0 x hx) as hgx.
  destruct (leighton_lemma1 g (b i) p c1 c2 x (hb0 i hi) (Rlt_le_incl _ _ hc1) hgx (hg i hi) hx pr)
    as [l u].
  split.
  - exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ hgx (fst (h3 i hi))) l).
  - exact (Rle_trans _ _ _ u (Rmult_le_compat_r _ _ _ hgx (snd (h4 i hi)))).
Qed.

(** * 5. Examples *)

(** For [g = 1] and [p = -1] the quantity is [x⁻¹ (x - b x) = 1 - b],
    and both constants of Lemma 1 are [1 - b]: the bounds are tight. *)
Example leighton_tight `{lem : ExcludedMiddle} `{ua : Univalence} (b x : R) (hx : 0 < x)
  (pr : Riemann_integrable (fun u => 1 / Rpower u (-1 + 1)) (b * x) x)
  : Rpower x (-1) * RiemannInt _ _ _ pr = 1 - b.
Proof.
  assert (e : forall y, 1 / Rpower y (-1 + 1) = 1).
  { intro y. rewrite Rpower_neg1_plus1. cfield_paths. }
  rewrite (RiemannInt_ext _ (fun _ => 1) _ _ pr
    (Riemann_integrable_const 1 _ _ (integrable_le _ _ _ pr)) e), RiemannInt_const.
  pose proof (Rpower_pred x 0 hx) as h. rewrite Rpower_O, Rplus_0_l in h.
  transitivity ((Rpower x (-1) * x) * (1 - b)); [cring_paths |].
  rewrite <- h. cring_paths.
Qed.
