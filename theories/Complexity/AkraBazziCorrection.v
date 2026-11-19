(** Leighton's correction [φ x = 1 / ln^(ε/2) x] for the Akra–Bazzi
    theorem with perturbed arguments. Take [k] ratios with
    [β < b i < β'], [0 < β], [β' < 1], an exponent [p], [ε > 0], and
    perturbations with [|h i x| ≤ x / ln^(1+ε) x] for [x ≥ X₀]. Then
    past an explicit [X ≥ X₀], [0 ≤ φ x ≤ 1/2] and, for every [i < k]
    and [y = b i x + h i x], [β x ≤ y ≤ β' x],
    [b i^p x^p (1 + φ x) ≤ y^p (1 + φ y)] and
    [y^p (1 - φ y) ≤ b i^p x^p (1 - φ x)]: the conditions under which
    [Complexity/AkraBazziPerturbed] proves Leighton's Theorem 2.

    Write [y = b i x (1 + t)] with [|t| ≤ ln^(-(1+ε)) x / β]. Then
    [(1 + t)^p] lies within [s = 2 |p| |t|] of [1]
    ([one_plus_pow_bounds], from [|ln (1 + t)| ≤ 2 |t|] and
    [1 + z ≤ exp z]), while [ln y ≤ ln x - δ] with [δ = - ln β'] makes
    [φ y ≥ φ x (1 + (ε/2) δ / ln x)] ([phi_gap], from the tangent of
    [exp]). The gain [φ x (ε/2) δ / ln x] is a multiple of
    [ln^(-1-ε/2) x] and the loss [s] of [ln^(-1-ε) x], so the gain wins
    once [ln^(ε/2) x] is large; [ab_phi_step] does the comparison at one
    [x], and [ab_phi_conditions] chooses [X].

    Original, following Leighton, "Notes on better master theorems for
    divide-and-conquer recurrences" (MIT, 1996-10-09), Section 3,
    condition 2 and conditions 4(a)-(d) with footnote 2 ("such a
    constant value of [x₀] can be shown to exist using standard Taylor
    series expansions and asymptotic analysis"), page 5, read in the
    rendered page. Here [log] is [ln], which weakens condition 2's
    bound for any other base above [e]; the bound on [h i] is written
    [x ln^(-(1+ε)) x]; and the conditions are those of
    [Complexity/AkraBazziPerturbed], which correct 4(a) and 4(b).

    Contents:
    1. The correction
    2. Powers of [1 + t]
    3. The gap of [φ]
    4. One point
    5. The threshold

    Layer: Complexity.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities MinMax Archimedean Abs
  AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Rpower.
From Quince.Complexity Require Import LeightonLemma.

Local Open Scope hierarchy_scope.

(** * 1. The correction *)

(** [φ x = ln^(-ε/2) x]. *)
Definition ab_phi `{lem : ExcludedMiddle} `{ua : Univalence}
  (eps x : R) : R := Rpower (ln x) (- (eps / 2)).

Example ab_phi_e `{lem : ExcludedMiddle} `{ua : Univalence} (eps : R) : ab_phi eps (exp 1) = 1.
Proof. unfold ab_phi. rewrite ln_exp. exact (Rpower_base_1 _). Qed.

(** * 2. Powers of [1 + t] *)

Lemma ln_one_plus_abs `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) (h1 : - (1 / 2) ≤ t) (h2 : t ≤ 1 / 2)
  : Rabs (ln (1 + t)) ≤ 2 * Rabs t.
Proof.
  assert (ht : 0 < 1 + t) by linarith.
  pose proof (Rinv_pos _ ht) as hu.
  assert (e : / (1 + t) * (1 + t) = 1) by (cfield_paths; repeat split; positivity).
  pose proof (ln_le_sub1 _ ht) as up.
  pose proof (ln_le_sub1 _ hu) as lo.
  pose proof (ln_mult _ _ hu ht) as lm. rewrite e, ln_1 in lm.
  pose proof (Rle_abs t). pose proof (Rabs_opp_le t). pose proof (Rabs_pos t).
  assert (key : / (1 + t) ≤ 1 + 2 * Rabs t).
  { destruct (Rle_lt_dec 0 t) as [l | l].
    - pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hu) l) as k.
      assert (z : / (1 + t) * 0 = 0) by cring_paths.
      assert (e2 : / (1 + t) * (1 + t) = / (1 + t) + / (1 + t) * t) by cring_paths.
      linarith.
    - rewrite (Rabs_left _ l).
      pose proof (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ - t)
        (ltac:(linarith) : 0 ≤ 1 + 2 * t)) as k.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hu)
        (ltac:(linarith) : 1 ≤ (1 + t) * (1 - 2 * t))) as k2.
      assert (e2 : / (1 + t) * ((1 + t) * (1 - 2 * t)) = / (1 + t) * (1 + t) * (1 - 2 * t))
        by cring_paths.
      assert (e3 : (1 + t) * (1 - 2 * t) = 1 + - t * (1 + 2 * t)) by cring_paths.
      rewrite Rmult_1_r in k2. rewrite e, Rmult_1_l in e2. linarith. }
  apply Rabs_le; linarith.
Qed.

(** With [s = 2 |p| |t|]: [1 - s ≤ (1 + t)^p] and [(1 + t)^p (1 - s) ≤ 1]. *)
Lemma one_plus_pow_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
  (p t : R) (h1 : - (1 / 2) ≤ t) (h2 : t ≤ 1 / 2)
  : prod (1 - 2 * Rabs p * Rabs t ≤ Rpower (1 + t) p)
      (Rpower (1 + t) p * (1 - 2 * Rabs p * Rabs t) ≤ 1).
Proof.
  pose proof (ln_one_plus_abs t h1 h2) as hl.
  pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos p) hl) as k.
  rewrite <- Rabs_mult in k.
  assert (e : Rabs p * (2 * Rabs t) = 2 * Rabs p * Rabs t) by cring_paths.
  pose proof (Rle_abs (p * ln (1 + t))). pose proof (Rabs_opp_le (p * ln (1 + t))).
  rewrite Rpower_unfold. split.
  - pose proof (exp_ineq1_le (p * ln (1 + t))). linarith.
  - pose proof (exp_tangent (p * ln (1 + t)) 0) as tg. rewrite exp_0 in tg.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (p * ln (1 + t))))
      (ltac:(linarith) : 1 - 2 * Rabs p * Rabs t ≤ 1 + (0 + - (p * ln (1 + t))))).
    linarith.
Qed.

(** * 3. The gap of [φ] *)

(** For [0 < l ≤ L - δ]: [L^(-a) (1 + a δ / L) ≤ l^(-a)]. *)
Lemma phi_gap `{lem : ExcludedMiddle} `{ua : Univalence}
  (a L l delta : R) (ha : 0 ≤ a) (hL : 0 < L) (hl : 0 < l) (hd : 0 ≤ delta)
  (hlL : l ≤ L - delta)
  : Rpower L (- a) * (1 + a * delta / L) ≤ Rpower l (- a).
Proof.
  pose proof (Rinv_pos _ hL) as hu.
  assert (e1 : L * / L = 1) by (cfield_paths; repeat split; positivity).
  pose proof (ln_mult _ _ hL hu) as m1. rewrite e1, ln_1 in m1.
  pose proof (Rmult_lt_0_compat _ _ hl hu) as hlu.
  pose proof (ln_le_sub1 _ hlu) as s1. rewrite (ln_mult _ _ hl hu) in s1.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hu) hlL) as s2.
  assert (e2 : (L - delta) * / L = 1 - delta * / L)
    by (cfield_paths; repeat split; positivity).
  pose proof (Rmult_le_compat_l _ _ _ ha
    (ltac:(linarith) : delta * / L ≤ ln L - ln l)) as s3.
  rewrite !Rpower_unfold.
  pose proof (exp_tangent (- a * ln L) (- a * ln l)) as tg.
  refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos _)) _) tg).
  assert (e3 : a * (ln L - ln l) = - a * ln l + - (- a * ln L)) by cring_paths.
  assert (e4 : a * delta / L = a * (delta * / L)) by cring_paths.
  linarith.
Qed.

(** * 4. One point *)

(** The conditions at one [x], for one ratio [b] with margin [m] inside
    [(β, β')] and [|h| ≤ x ln^(-(1+ε)) x], once [φ x] is small enough. *)
Lemma ab_phi_step `{lem : ExcludedMiddle} `{ua : Univalence} (b p eps beta beta' m x hx : R)
  (heps : 0 < eps) (hbeta : 0 < beta) (hbeta' : beta' < 1) (hm0 : 0 ≤ m)
  (hmb : m ≤ b - beta) (hmb' : m ≤ beta' - b)
  (hL : 1 ≤ ln x) (hy : 1 < beta * x)
  (hp1 : ab_phi eps x ≤ 1 / 2) (hp2 : ab_phi eps x ≤ m) (hp3 : ab_phi eps x ≤ beta / 2)
  (hp4 : 4 * Rabs p * ab_phi eps x ≤ beta)
  (hp5 : 6 * Rabs p * ab_phi eps x ≤ eps / 2 * - ln beta' * beta)
  (hh : Rabs hx ≤ x * Rpower (ln x) (- (1 + eps)))
  : prod (prod (beta * x ≤ b * x + hx) (b * x + hx ≤ beta' * x))
      (prod (Rpower b p * Rpower x p * (1 + ab_phi eps x)
             ≤ Rpower (b * x + hx) p * (1 + ab_phi eps (b * x + hx)))
        (Rpower (b * x + hx) p * (1 - ab_phi eps (b * x + hx))
         ≤ Rpower b p * Rpower x p * (1 - ab_phi eps x))).
Proof.
  unfold ab_phi in *.
  pose proof Rlt_0_2 as h02.
  assert (hL0 : 0 < ln x) by linarith.
  assert (hx0 : 0 < x).
  { destruct (Rle_lt_dec x 0) as [l | l]; [| exact l].
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hbeta) l) as k.
    assert (z : beta * 0 = 0) by cring_paths. linarith. }
  assert (hb : 0 < b) by linarith.
  pose proof (Rpower_pos (ln x) (- (eps / 2))) as hphi0.
  pose proof (Rpower_pos (ln x) (- (1 + eps))) as hsig0.
  pose proof (Rpower_le_exponent (ln x) (- (1 + eps)) (- (eps / 2)) hL
    (ltac:(linarith) : - (1 + eps) ≤ - (eps / 2))) as hsp.
  assert (ei : Rpower (ln x) (- 1) = / ln x).
  { pose proof (Rpower_plus (- 1) 1 (ln x)) as e1.
    assert (ez : - 1 + 1 = 0) by cring_paths.
    rewrite ez, Rpower_O, (Rpower_1 _ hL0) in e1.
    assert (e2 : Rpower (ln x) (- 1) = Rpower (ln x) (- 1) * ln x * / ln x)
      by (cfield_paths; repeat split; positivity).
    rewrite e2, <- e1. cring_paths. }
  assert (esig : Rpower (ln x) (- (1 + eps))
                 = Rpower (ln x) (- (eps / 2)) * Rpower (ln x) (- (eps / 2)) * / ln x).
  { assert (ex : - (1 + eps) = - (eps / 2) + - (eps / 2) + - 1)
      by (cfield_paths; apply Rlt_neq; exact Rlt_0_2).
    rewrite ex, !Rpower_plus, ei. reflexivity. }
  pose proof (Rle_abs hx) as a1. pose proof (Rabs_opp_le hx) as a2.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hx0)
    (ltac:(linarith) : Rpower (ln x) (- (1 + eps)) ≤ m)) as k1.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hx0) hmb) as k2.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hx0) hmb') as k3.
  assert (e2 : x * (b - beta) = b * x - beta * x) by cring_paths.
  assert (e3 : x * (beta' - b) = beta' * x - b * x) by cring_paths.
  assert (w1 : beta * x ≤ b * x + hx) by linarith.
  assert (w2 : b * x + hx ≤ beta' * x) by linarith.
  assert (hy1 : 1 < b * x + hx) by linarith.
  assert (hy0 : 0 < b * x + hx) by linarith.
  assert (hlny : 0 < ln (b * x + hx)).
  { pose proof (Rinv_pos _ hy0) as hu.
    assert (e4 : (b * x + hx) * / (b * x + hx) = 1)
      by (cfield_paths; repeat split; positivity).
    pose proof (Rmult_lt_compat_l _ _ _ hu hy1) as k4.
    assert (e5 : / (b * x + hx) * (b * x + hx) = 1)
      by (cfield_paths; repeat split; positivity).
    rewrite Rmult_1_r, e5 in k4.
    pose proof (ln_lt_0 _ hu k4) as k5.
    pose proof (ln_mult _ _ hy0 hu) as k6. rewrite e4, ln_1 in k6. linarith. }
  assert (hb'0 : 0 < beta') by linarith.
  pose proof (ln_lt_0 _ hb'0 hbeta') as hd.
  pose proof (ln_le _ _ hy0 w2) as k7. rewrite (ln_mult _ _ hb'0 hx0) in k7.
  pose proof (phi_gap (eps / 2) (ln x) (ln (b * x + hx)) (- ln beta') ltac:(linarith) hL0 hlny
    ltac:(linarith) ltac:(linarith)) as gap.
  assert (hbx : 0 < b * x) by exact (Rmult_lt_0_compat _ _ hb hx0).
  pose proof (Rinv_pos _ hbx) as hibx.
  pose (t := hx * / (b * x)).
  assert (ey : b * x + hx = b * x * (1 + t))
    by (unfold t; cfield_paths; repeat split; apply Rlt_neq; assumption).
  assert (at1 : Rabs t = Rabs hx * / (b * x))
    by (unfold t; rewrite Rabs_mult, (Rabs_pos_eq _ (Rlt_le_incl _ _ hibx)); reflexivity).
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hibx) hh) as k8.
  assert (e6 : x * Rpower (ln x) (- (1 + eps)) * / (b * x) = Rpower (ln x) (- (1 + eps)) * / b)
    by (cfield_paths; repeat split; apply Rlt_neq; assumption).
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hsig0)
    (Rinv_le_contravar _ _ hbeta (ltac:(linarith) : beta ≤ b))) as k9.
  assert (ht1 : Rabs t ≤ Rpower (ln x) (- (1 + eps)) * / beta) by (rewrite at1; linarith).
  pose proof (Rinv_pos _ hbeta) as hib.
  assert (eb : beta / 2 * / beta = 1 / 2)
    by (cfield_paths; repeat split; apply Rlt_neq; assumption).
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hib)
    (ltac:(linarith) : Rpower (ln x) (- (1 + eps)) ≤ beta / 2)) as k10.
  pose proof (Rle_abs t). pose proof (Rabs_opp_le t). pose proof (Rabs_pos t).
  destruct (one_plus_pow_bounds p t ltac:(linarith) ltac:(linarith)) as [P1 P2].
  assert (h1t : 0 < 1 + t) by linarith.
  assert (ep : Rpower (b * x + hx) p = Rpower b p * Rpower x p * Rpower (1 + t) p)
    by (rewrite ey, (Rpower_mult_base _ _ p hbx h1t), (Rpower_mult_base _ _ p hb hx0);
        reflexivity).
  pose proof (Rabs_pos p) as hp0.
  pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ 2 * Rabs p) ht1) as hs1.
  assert (hs3 : 2 * Rabs p * (Rpower (ln x) (- (1 + eps)) * / beta) ≤ 1 / 2).
  { pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ 2 * Rabs p)
      (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hib) hsp)) as k11.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hib) hp4) as k12.
    assert (e7 : 2 * Rabs p * (Rpower (ln x) (- (eps / 2)) * / beta)
                 = 1 / 2 * (4 * Rabs p * Rpower (ln x) (- (eps / 2)) * / beta))
      by (cfield_paths; repeat split; apply Rlt_neq; assumption).
    assert (e8 : beta * / beta = 1)
      by (cfield_paths; repeat split; apply Rlt_neq; assumption).
    linarith. }
  assert (hs2 : 3 * (2 * Rabs p * (Rpower (ln x) (- (1 + eps)) * / beta))
                ≤ Rpower (ln x) (- (eps / 2)) * ((eps / 2 * - ln beta') / ln x)).
  { assert (hq : 0 ≤ Rpower (ln x) (- (eps / 2)) * / (ln x * beta))
      by exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hphi0
                  (Rinv_pos _ (Rmult_lt_0_compat _ _ hL0 hbeta)))).
    pose proof (Rmult_le_compat_r _ _ _ hq hp5) as k13.
    assert (e9 : 3 * (2 * Rabs p * (Rpower (ln x) (- (1 + eps)) * / beta))
                 = 6 * Rabs p * Rpower (ln x) (- (eps / 2))
                   * (Rpower (ln x) (- (eps / 2)) * / (ln x * beta)))
      by (rewrite esig; cfield_paths; repeat split; apply Rlt_neq; assumption).
    assert (e10 : eps / 2 * - ln beta' * beta * (Rpower (ln x) (- (eps / 2)) * / (ln x * beta))
                  = Rpower (ln x) (- (eps / 2)) * ((eps / 2 * - ln beta') / ln x))
      by (cfield_paths; repeat split; apply Rlt_neq; assumption).
    linarith. }
  pose proof (Rpower_pos (ln (b * x + hx)) (- (eps / 2))) as hphiy0.
  pose proof (Rpower_pos (1 + t) p) as hP0.
  pose proof (Rmult_lt_0_compat _ _ (Rpower_pos b p) (Rpower_pos x p)) as hB0.
  assert (hs0 : 0 ≤ 2 * Rabs p * Rabs t)
    by exact (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ 2 * Rabs p) (Rabs_pos t)).
  rewrite ep.
  set (phiy := Rpower (ln (b * x + hx)) (- (eps / 2))) in *.
  set (P := Rpower (1 + t) p) in *.
  set (B := Rpower b p * Rpower x p) in *.
  set (Q := (eps / 2 * - ln beta') / ln x) in *.
  set (phi := Rpower (ln x) (- (eps / 2))) in *.
  set (s := 2 * Rabs p * Rabs t) in *.
  clearbody phiy P B Q phi s.
  assert (e11 : phi * (1 + Q) = phi + phi * Q) by cring_paths.
  clear - w1 w2 P1 P2 hp1 hs0 hs1 hs2 hs3 gap hphi0 hphiy0 hP0 hB0 e11.
  refine ((w1, w2), (_, _)).
  - pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ 1 + phiy) P1) as m1.
    pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ 1 - s)
      (ltac:(linarith) : 1 + phi + phi * Q ≤ 1 + phiy)) as m2.
    pose proof (Rmult_le_compat_l _ _ _ hs0 hp1) as m3.
    pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ phi * Q)
      (ltac:(linarith) : s ≤ 1 / 2)) as m4.
    assert (e12 : (1 - s) * (1 + phi + phi * Q)
                  = 1 + phi + phi * Q - s - s * phi - s * (phi * Q)) by cring_paths.
    assert (e13 : s * (1 / 2) = 1 / 2 * s) by cring_paths.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hB0)
      (ltac:(linarith) : 1 + phi ≤ P * (1 + phiy))) as m5.
    refine (Rle_trans _ _ _ m5 (Rle_of_eq _ _ _)). cring_paths.
  - pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hP0)
      (ltac:(linarith) : 1 - phiy ≤ 1 - phi - phi * Q)) as n1.
    pose proof (Rmult_le_pos _ _ hs0 (Rlt_le_incl _ _ hphi0)) as n0.
    assert (e14 : (1 - s) * (1 - phi) = 1 - phi - s + s * phi) by cring_paths.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hP0)
      (ltac:(linarith) : 1 - phi - phi * Q ≤ (1 - s) * (1 - phi))) as n2.
    pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ 1 - phi) P2) as n3.
    assert (e15 : P * ((1 - s) * (1 - phi)) = P * (1 - s) * (1 - phi)) by cring_paths.
    rewrite Rmult_1_l in n3.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hB0)
      (ltac:(linarith) : P * (1 - phiy) ≤ 1 - phi)) as n4.
    refine (Rle_trans _ _ _ (Rle_of_eq _ _ _) n4). cring_paths.
Qed.

(** * 5. The threshold *)

(** [φ x ≤ c] once [ln x ≥ c^(-2/ε)]. *)
Lemma ab_phi_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (eps c x : R) (heps : 0 < eps) (hc : 0 < c)
  (hx : Rpower c (- (2 / eps)) ≤ ln x) : ab_phi eps x ≤ c.
Proof.
  pose proof (Rpower_pos c (- (2 / eps))) as h0.
  pose proof (ln_le _ _ h0 hx) as k. rewrite ln_Rpower in k.
  pose proof (Rmult_le_compat_l _ _ _ (ltac:(linarith) : 0 ≤ eps / 2) k) as k2.
  assert (e : eps / 2 * (- (2 / eps) * ln c) = - ln c)
    by (cfield_paths; repeat split; apply Rlt_neq; first [assumption | exact Rlt_0_2]).
  unfold ab_phi. rewrite Rpower_unfold, <- (exp_ln c hc).
  refine (exp_le _ _ _).
  assert (e2 : - (eps / 2) * ln (ln x) = - (eps / 2 * ln (ln x))) by cring_paths.
  linarith.
Qed.

(** Leighton's footnote 2: past an explicit [X], the correction
    [φ = 1 / ln^(ε/2)] meets the conditions of
    [Complexity/AkraBazziPerturbed] for every [i < k]. *)
Theorem ab_phi_conditions `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) (b : nat -> R) (h : nat -> R -> R)
  (p eps beta beta' X0 : R) (heps : 0 < eps) (hbeta : 0 < beta) (hbeta' : beta' < 1)
  (hbb : beta < beta') (hb : forall i, (i < k)%nat -> prod (beta < b i) (b i < beta'))
  (hh : forall x i, X0 ≤ x -> (i < k)%nat -> Rabs (h i x) ≤ x * Rpower (ln x) (- (1 + eps)))
  : {X : R & prod (X0 ≤ X) (forall x, X ≤ x
      -> prod (prod (0 ≤ ab_phi eps x) (ab_phi eps x ≤ 1 / 2))
           (forall i, (i < k)%nat
              -> prod (prod (beta * x ≤ b i * x + h i x) (b i * x + h i x ≤ beta' * x))
                   (prod (Rpower (b i) p * Rpower x p * (1 + ab_phi eps x)
                          ≤ Rpower (b i * x + h i x) p * (1 + ab_phi eps (b i * x + h i x)))
                      (Rpower (b i * x + h i x) p * (1 - ab_phi eps (b i * x + h i x))
                       ≤ Rpower (b i) p * Rpower x p * (1 - ab_phi eps x)))))}.
Proof.
  assert (hpos : forall i, (i < k)%nat -> 0 < Rmin (b i - beta) (beta' - b i)).
  { intros i hi. destruct (hb i hi) as [l u].
    exact (Rmin_case (fun t => 0 < t) _ _ (ltac:(linarith) : 0 < b i - beta)
             (ltac:(linarith) : 0 < beta' - b i)). }
  destruct (range_bounds k _ hpos) as [m [M [[hm _] hmB]]].
  assert (hb'0 : 0 < beta') by linarith.
  pose proof (ln_lt_0 _ hb'0 hbeta') as hd.
  pose proof (Rabs_pos p) as hp0.
  pose proof Rlt_0_2 as h02.
  assert (hd' : 0 < eps / 2 * - ln beta' * beta)
    by exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ (ltac:(linarith) : 0 < eps / 2)
                (ltac:(linarith) : 0 < - ln beta')) hbeta).
  (* The constant [c] bounds [φ x] for every condition of [ab_phi_step]. *)
  pose (q4 := 4 * Rabs p + 1). pose (q6 := 6 * Rabs p + 1).
  assert (eq4 : q4 = 4 * Rabs p + 1) by reflexivity.
  assert (eq6 : q6 = 6 * Rabs p + 1) by reflexivity.
  clearbody q4 q6.
  assert (h4p : 0 < q4) by linarith.
  assert (h6p : 0 < q6) by linarith.
  pose (c4 := beta / q4).
  pose (c5 := eps / 2 * - ln beta' * beta / q6).
  assert (hc4 : 0 < c4) by exact (Rdiv_pos _ _ hbeta h4p).
  assert (hc5 : 0 < c5) by exact (Rdiv_pos _ _ hd' h6p).
  assert (e4 : q4 * c4 = beta)
    by (unfold c4; cfield_paths; repeat split; apply Rlt_neq;
        first [assumption | exact Rlt_0_2]).
  assert (e5 : q6 * c5 = eps / 2 * - ln beta' * beta)
    by (unfold c5; cfield_paths; repeat split; apply Rlt_neq;
        first [assumption | exact Rlt_0_2]).
  pose (c := Rmin (Rmin (1 / 2) m) (Rmin (beta / 2) (Rmin c4 c5))).
  assert (hc : 0 < c).
  { exact (Rmin_case (fun t => 0 < t) _ _
      (Rmin_case (fun t => 0 < t) _ _ (ltac:(linarith) : 0 < 1 / 2) hm)
      (Rmin_case (fun t => 0 < t) _ _ (ltac:(linarith) : 0 < beta / 2)
         (Rmin_case (fun t => 0 < t) _ _ hc4 hc5))). }
  assert (hc1 : c ≤ 1 / 2) by (unfold c; exact (Rle_trans _ _ _ (Rmin_l _ _) (Rmin_l _ _))).
  assert (hc2 : c ≤ m) by (unfold c; exact (Rle_trans _ _ _ (Rmin_l _ _) (Rmin_r _ _))).
  assert (hc3 : c ≤ beta / 2) by (unfold c; exact (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_l _ _))).
  assert (hc4' : c ≤ c4)
    by (unfold c; exact (Rle_trans _ _ _ (Rmin_r _ _) (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_l _ _)))).
  assert (hc5' : c ≤ c5)
    by (unfold c; exact (Rle_trans _ _ _ (Rmin_r _ _) (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_r _ _)))).
  clearbody c c4 c5.
  exists (Rmax (Rmax X0 (exp 1)) (Rmax (2 / beta) (exp (Rpower c (- (2 / eps)))))).
  split; [exact (Rle_trans _ _ _ (Rmax_l X0 (exp 1)) (Rmax_l _ _)) |].
  intros x hX.
  pose proof (Rle_trans _ _ _ (Rle_trans _ _ _ (Rmax_l X0 (exp 1)) (Rmax_l _ _)) hX) as hx0.
  pose proof (Rle_trans _ _ _ (Rle_trans _ _ _ (Rmax_r X0 (exp 1)) (Rmax_l _ _)) hX) as he.
  pose proof (Rle_trans _ _ _ (Rle_trans _ _ _ (Rmax_l (2 / beta) _) (Rmax_r _ _)) hX) as h2b.
  pose proof (Rle_trans _ _ _ (Rle_trans _ _ _ (Rmax_r (2 / beta) _) (Rmax_r _ _)) hX) as hLs.
  pose proof (ln_le _ _ (exp_pos 1) he) as hL. rewrite ln_exp in hL.
  pose proof (ln_le _ _ (exp_pos _) hLs) as hLs'. rewrite ln_exp in hLs'.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hbeta) h2b) as k1.
  assert (e1 : beta * (2 / beta) = 2)
    by (cfield_paths; repeat split; apply Rlt_neq; first [assumption | exact Rlt_0_2]).
  assert (hy : 1 < beta * x) by linarith.
  pose proof (ab_phi_le eps c x heps hc hLs') as hphi.
  assert (hphi0 : 0 ≤ ab_phi eps x) by exact (Rlt_le_incl _ _ (Rpower_pos _ _)).
  assert (hp4 : 4 * Rabs p * ab_phi eps x ≤ beta).
  { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ h4p)
      (Rle_trans _ _ _ hphi hc4')) as k2.
    assert (e2 : q4 * ab_phi eps x = 4 * Rabs p * ab_phi eps x + ab_phi eps x)
      by (rewrite eq4; cring_paths).
    linarith. }
  assert (hp5 : 6 * Rabs p * ab_phi eps x ≤ eps / 2 * - ln beta' * beta).
  { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ h6p)
      (Rle_trans _ _ _ hphi hc5')) as k2.
    assert (e2 : q6 * ab_phi eps x = 6 * Rabs p * ab_phi eps x + ab_phi eps x)
      by (rewrite eq6; cring_paths).
    linarith. }
  refine ((hphi0, Rle_trans _ _ _ hphi hc1), fun i hi => _).
  destruct (hmB i hi) as [mi _].
  exact (ab_phi_step (b i) p eps beta beta' m x (h i x) heps hbeta hbeta' (Rlt_le_incl _ _ hm)
           (Rle_trans _ _ _ mi (Rmin_l _ _)) (Rle_trans _ _ _ mi (Rmin_r _ _)) hL hy
           (Rle_trans _ _ _ hphi hc1) (Rle_trans _ _ _ hphi hc2) (Rle_trans _ _ _ hphi hc3)
           hp4 hp5 (hh x i hx0 hi)).
Qed.
