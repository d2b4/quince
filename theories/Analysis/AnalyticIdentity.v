(** The identity theorem for real analytic functions of several
    variables on a convex set. In one variable
    ([analytic_identity_interval]): a function with a power series about
    each point of [[0, 1]] that vanishes on [[0, ε)] vanishes at [1]. Let
    [m] be the least upper bound of the [t ≤ 1] with the function zero
    on [[0, t]]; it is zero on [[0, m)], so the coefficients of its
    series at [m] vanish ([PsIdentity.ps_identity_seq], with zeros
    accumulating at [m] from the left), so it is zero on a neighbourhood
    of [m], so [1 - m] lies inside that series' radius. In several
    variables ([analytic_identity_segment], [analytic_identity_convex]):
    a function real analytic on [U] that vanishes on a diamond about
    [b ∈ U] vanishes at each [x] whose segment from [b] lies in [U], by
    the one-variable theorem for [t ↦ f (b + t (x - b))], whose series
    about each [t_0] comes from [RealAnalytic.real_analytic_at_line].

    Original, written in docs/hints/05-analysis.md, Power series (e),
    form H4 and route step 3, following J. Lebl, Tasty Bits of Several
    Complex Variables, version 4.4, Exercise 3.1.1, p. 105 (a domain
    [U ⊂ R^n], [f] zero on a nonempty open subset), and T. Gantumur,
    MATH 580 Lecture Notes 2: The Cauchy-Kovalevskaya theorem (2011),
    Theorem 13, p. 7 (complex variables, a connected open set).
    Departures: convex in place of connected (the hint's H4: the
    segment from [b] to [x] lies in [U]); the open subset is a diamond
    about [b]; the proof runs along one segment by the least upper
    bound, where both sources show that the set where all derivatives
    vanish is open and closed. No excluded middle: the order of the
    axiomatic reals is decidable ([Rlt_trichotomy]).

    Contents:
    1. Series whose coefficients vanish
    2. One variable
    3. Several variables

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations FinSets.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow MinMax Completeness.
From Quince.Combinatorics Require Import ListSum.
From Quince.Hierarchy Require Import CRingTactic CFieldTactic.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Series LimitOrder MultiPowerSeries PsIdentity RealAnalytic.
Local Open Scope hierarchy_scope.

(** * 1. Series whose coefficients vanish *)

Lemma series_zero_coef `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : nat -> R) (s : R) (F : R -> R)
  (hF : forall t, Rabs t < s -> infinite_sum (fun k => c k * pow t k) (F t))
  (hc : forall k, c k = 0) (t : R) (ht : Rabs t < s)
  : F t = 0.
Proof.
  refine (infinite_sum_unique _ _ _ (hF t ht) (infinite_sum_ext _ _ _ _ infinite_sum_zero)).
  intro k. rewrite hc. cring_paths.
Qed.

Lemma inv_INR_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) : prod (0 < / INR k.+1) (/ INR k.+1 ≤ 1).
Proof.
  pose proof (INR_S_pos k) as h. pose proof (Rinv_pos _ h) as hq.
  refine (hq, _).
  assert (e : / INR k.+1 + / INR k.+1 * INR k = 1).
  { change (/ (1 + INR k) + / (1 + INR k) * INR k = 1).
    cfield_paths. exact (Rlt_neq _ h). }
  pose proof (Rmult_le_pos _ _ (inl hq) (INR_nonneg k)). linarith.
Qed.

(** A series about [m > 0] whose sum vanishes at the points of [[0, m)]
    has every coefficient zero: the points [m - w / (j + 1)] accumulate
    at [m]. *)
Lemma coef_zero_left `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : nat -> R) (s m : R) (φ : R -> R) (hs : 0 < s) (hm : 0 < m)
  (hF : forall t, Rabs t < s -> infinite_sum (fun k => c k * pow t k) (φ (m + t)))
  (hz : forall u, 0 ≤ u -> u < m -> φ u = 0)
  : forall k, c k = 0.
Proof.
  pose proof (Rmin_l s m) as h1. pose proof (Rmin_r s m) as h2.
  pose proof (Rmin_pos _ _ hs hm) as h3.
  set (w := Rmin s m / 2).
  assert (hw : 0 < w) by (unfold w; linarith).
  assert (hws : w < s) by (unfold w; linarith).
  assert (hwm : w < m) by (unfold w; linarith).
  clearbody w.
  assert (hu : forall j, prod (0 < / INR j.+1 * w) (/ INR j.+1 * w ≤ w)).
  { intro j. destruct (inv_INR_bounds j) as [q1 q2].
    refine (Rmult_lt_0_compat _ _ q1 hw, _).
    pose proof (Rmult_le_compat_r w _ _ (inl hw) q2) as h.
    assert (e : 1 * w = w) by cring_paths. rewrite e in h. exact h. }
  assert (he : forall j, / INR j.+1 * (- w) = - (/ INR j.+1 * w)) by (intro j; cring_paths).
  refine (ps_identity_seq c s (fun t => φ (m + t)) hF (fun j => / INR j.+1 * (- w))
            (Un_cv_inv_INR_mult (- w)) _ _ _).
  - intros j e. cbn beta in e. rewrite he in e. destruct (hu j) as [p1 _].
    assert (e2 : / INR j.+1 * w = 0) by (pose proof e; linarith).
    rewrite e2 in p1. exact (Rlt_irrefl _ p1).
  - intro j. cbn beta. rewrite he. destruct (hu j) as [p1 p2].
    apply Rabs_def1; linarith.
  - intro j. cbn beta. rewrite he. destruct (hu j) as [p1 p2].
    generalize (/ INR j.+1 * w) p1 p2. intros P q1 q2.
    apply hz.
    2: linarith.
    assert (hQ : 0 < m - P) by linarith.
    exact (inl hQ).
Qed.

(** * 2. One variable *)

(** Route step 3 for [φ]. *)
Theorem analytic_identity_interval `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (φ : R -> R)
  (hA : forall t0, 0 ≤ t0 -> t0 ≤ 1 -> merely {c : nat -> R & {s : R & prod (0 < s)
          (forall t, Rabs t < s -> infinite_sum (fun d => c d * pow t d) (φ (t0 + t)))}})
  (h0 : merely {ε : R & prod (0 < ε) (forall t, 0 ≤ t -> t < ε -> φ t = 0)})
  : φ 1 = 0.
Proof.
  strip_truncations. destruct h0 as [ε [hε hφε]].
  set (E := fun t : R => Build_HProp (prod (prod (0 ≤ t) (t ≤ 1))
                                       (forall u : R, 0 ≤ u -> u ≤ t -> φ u = 0))).
  assert (h01 : (0 : R) < 1) by exact Rlt_0_1.
  set (w := Rmin (ε / 2) 1).
  assert (hw : 0 < w) by (apply Rmin_pos; linarith).
  assert (Ew : E w).
  { refine (inl hw, Rmin_r _ _, _). intros u hu huw.
    apply hφε; [exact hu |]. pose proof (Rmin_l (ε / 2) 1).
    change (u ≤ w) in huw. unfold w in huw. linarith. }
  assert (hb : bound E) by exact (tr (1; fun t et => snd (fst et))).
  destruct (completeness E hb (tr (w; Ew))) as [m [ub least]].
  pose proof (ub w Ew) as hwm.
  pose proof (least 1 (fun t et => snd (fst et))) as hm1.
  assert (hm : 0 < m) by linarith.
  clearbody w.
  (* [φ] vanishes on [[0, m)]: a [u] with [φ u ≠ 0] bounds [E]. *)
  assert (below : forall u, 0 ≤ u -> u < m -> φ u = 0).
  { intros u hu0 hum.
    assert (ne : φ u <> 0 -> Empty).
    { intro nz. refine (Rlt_not_le _ _ hum (least u _)). intros t et.
      destruct (Rlt_trichotomy t u) as [[l' | e'] | g'].
      - exact (inl l').
      - exact (inr e').
      - exact (Empty_rec (nz (snd et u hu0 (inl g')))). }
    destruct (Rlt_trichotomy (φ u) 0) as [[l | e] | g].
    - refine (Empty_rec (ne _)). intro z. rewrite z in l. exact (Rlt_irrefl _ l).
    - exact e.
    - refine (Empty_rec (ne _)). intro z. rewrite z in g. exact (Rlt_irrefl _ g). }
  pose proof (hA m (inl hm) hm1) as hAm. strip_truncations.
  destruct hAm as [c [s [hs hc]]].
  pose proof (coef_zero_left c s m φ hs hm hc below) as hck.
  pose proof (series_zero_coef c s (fun t => φ (m + t)) hc hck) as near. cbn beta in near.
  assert (shift : forall u, Rabs (u - m) < s -> φ u = 0).
  { intros u hu. assert (e : m + (u - m) = u) by cring_paths.
    exact (transport (fun v => φ v = 0) e (near _ hu)). }
  (* [m + s / 2] would lie in [E] if [s ≤ 1 - m]. *)
  assert (Es : s ≤ 1 - m -> E (m + s / 2)).
  { intro hsm.
    assert (a1 : 0 < m + s / 2) by linarith.
    assert (a2 : m + s / 2 < 1) by linarith.
    refine (inl a1, inl a2, _). intros u hu0 hu.
    destruct (Rlt_trichotomy u m) as [[l' | e'] | g'].
    - exact (below u hu0 l').
    - apply shift. apply Rabs_def1; linarith.
    - apply shift. apply Rabs_def1; linarith. }
  assert (h1m : 1 - m < s).
  { destruct (Rlt_trichotomy (1 - m) s) as [[l | e] | g]; [exact l | |];
      assert (hsm : s ≤ 1 - m) by linarith;
      pose proof (ub _ (Es hsm)) as hle;
      assert (a5 : m < m + s / 2) by linarith;
      exact (Empty_rec (Rlt_not_le _ _ a5 hle)). }
  apply shift. apply Rabs_def1; linarith.
Qed.

(** * 3. Several variables *)

(** H4 along one segment: [f] real analytic at each point of the
    segment from [b] to [x] and zero on a diamond about [b] is zero at
    [x]. *)
Theorem analytic_identity_segment `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} {n : nat} (U : (Fin n -> R) -> Type)
  (f : (Fin n -> R) -> R) (hf : real_analytic_on U f) (b x : Fin n -> R)
  (hseg : forall t, 0 ≤ t -> t ≤ 1 -> U (fun i => b i + t * (x i - b i)))
  (ρ : R) (hρ : 0 < ρ)
  (hz : forall h, sum_fin n (fun i => Rabs (h i)) < ρ -> f (fun i => b i + h i) = 0)
  : f x = 0.
Proof.
  set (y := fun i => x i - b i).
  assert (e1 : (fun i => b i + 1 * y i) = x).
  { apply path_forall. intro i. unfold y. cring_paths. }
  rewrite <- e1.
  refine (analytic_identity_interval (fun t => f (fun i => b i + t * y i)) _ _).
  - intros t0 h0 h1.
    pose proof (real_analytic_at_line f _ (hf _ (hseg t0 h0 h1)) y) as hl.
    strip_truncations. destruct hl as [c [s [hs hc]]].
    refine (tr (c; (s; (hs, _)))). intros t ht.
    assert (e : (fun i => (b i + t0 * (x i - b i)) + t * y i) = (fun i => b i + (t0 + t) * y i)).
    { apply path_forall. intro i. unfold y. cring_paths. }
    exact (transport (fun v => infinite_sum _ (f v)) e (hc t ht)).
  - destruct (line_radius ρ (sum_fin n (fun i => Rabs (y i))) hρ
                (sum_fin_nonneg_R n _ (fun i => Rabs_pos (y i)))) as [ε [hε hεt]].
    refine (tr (ε; (hε, _))). intros t ht0 ht.
    apply hz.
    pose proof (sum_fin_abs_scal_le n t y).
    assert (ht' : Rabs t < ε) by (apply Rabs_def1; linarith).
    pose proof (hεt t ht'). linarith.
Qed.

(** H4: on a convex [U]. *)
Theorem analytic_identity_convex `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} {n : nat} (U : (Fin n -> R) -> Type)
  (hU : forall y z, U y -> U z -> forall t, 0 ≤ t -> t ≤ 1 -> U (fun i => y i + t * (z i - y i)))
  (f : (Fin n -> R) -> R) (hf : real_analytic_on U f) (b : Fin n -> R) (hb : U b)
  (ρ : R) (hρ : 0 < ρ)
  (hz : forall h, sum_fin n (fun i => Rabs (h i)) < ρ -> f (fun i => b i + h i) = 0)
  (x : Fin n -> R) (hx : U x)
  : f x = 0.
Proof.
  exact (analytic_identity_segment U f hf b x (hU b x hb hx) ρ hρ hz).
Qed.
