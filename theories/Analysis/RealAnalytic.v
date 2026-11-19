(** Real analytic functions of several variables. A function
    [f : (Fin n -> R) -> R] has an expansion at [p] with family [a] and
    radius [r > 0] ([expansion_at]) when [a] is bounded at radius [r]
    and [Σ_d mhom a d h = f (p + h)] for [|h_1| + … + |h_n| < r]; it is
    real analytic at [p] ([real_analytic_at]) when it merely has one,
    and real analytic on a set [U] ([real_analytic_on]) when it is so at
    each point of [U]. The sum of a family bounded at radius [r] is
    real analytic at each point of the diamond of radius [r]
    ([expansion_at_recentre], [real_analytic_at_sum],
    [real_analytic_on_diamond]), by the recentring of
    [Analysis/MultiRecentre]. Sums of real analytic functions are real
    analytic ([real_analytic_at_plus]), and along a line through [p] an
    expansion gives a power series in one variable
    ([expansion_at_line], [real_analytic_at_line]).

    Original, written in docs/hints/05-analysis.md, Power series (e),
    forms H2 and H3 and lemma 3, following J. Lebl, Tasty Bits of
    Several Complex Variables, version 4.4, Definition 3.1.1, p. 104
    (open [U ⊂ R^n], complex values, a power series converging
    absolutely to [f] near each point), and T. Gantumur, MATH 580
    Lecture Notes 2: The Cauchy-Kovalevskaya theorem (2011),
    Definition 12, p. 7 (complex variables). Departures: real values;
    the function is total, as elsewhere in section 5, and [U] is any
    family of points, not an open set; the neighbourhood is a diamond
    [|h_1| + … + |h_n| < r], and the family is asked to be bounded at
    [r], which absolute convergence on a larger diamond gives.

    Contents:
    1. Finite sums of absolute values
    2. Expansions and real analytic functions
    3. The sum of a bounded family is real analytic
    4. Sums of real analytic functions
    5. Along a line

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Notations FinSets.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow MinMax.
From Quince.Combinatorics Require Import ListSum.
From Quince.Hierarchy Require Import CRingTactic CFieldTactic.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Series MultiIndex MultiPowerSeries MultiPower
  MultiPowerSum MultiRecentre.
Local Open Scope hierarchy_scope.

(** * 1. Finite sums of absolute values *)

Lemma sum_fin_le_R `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (x z : Fin n -> R) (h : forall i, x i ≤ z i)
  : sum_fin n x ≤ sum_fin n z.
Proof.
  induction n as [| n IH].
  - change (0 ≤ 0). linarith.
  - change (sum_fin n (fun i => x (inl i)) + x (inr tt)
            ≤ sum_fin n (fun i => z (inl i)) + z (inr tt)).
    pose proof (IH (fun i => x (inl i)) (fun i => z (inl i)) (fun i => h _)).
    pose proof (h (inr tt)). linarith.
Qed.

Lemma sum_fin_const_R `{ua : Univalence} (n : nat) (s : R) : sum_fin n (fun _ => s) = INR n * s.
Proof.
  induction n as [| n IH].
  - change (0 = 0 * s). cring_paths.
  - change (sum_fin n (fun _ => s) + s = (1 + INR n) * s). rewrite IH. cring_paths.
Qed.

Lemma sum_fin_abs_plus_le `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (x z : Fin n -> R)
  : sum_fin n (fun i => Rabs (x i + z i))
    ≤ sum_fin n (fun i => Rabs (x i)) + sum_fin n (fun i => Rabs (z i)).
Proof.
  rewrite <- sum_fin_plus_R. apply sum_fin_le_R. intro i. apply Rabs_triang.
Qed.

Lemma sum_fin_abs_shift_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (x z : Fin n -> R) (hz : forall i, 0 ≤ z i)
  : sum_fin n (fun i => Rabs (Rabs (x i) + z i))
    ≤ sum_fin n (fun i => Rabs (x i)) + sum_fin n z.
Proof.
  rewrite <- sum_fin_plus_R. apply sum_fin_le_R. intro i.
  rewrite Rabs_right.
  - apply Rle_refl.
  - pose proof (Rabs_pos (x i)). pose proof (hz i). linarith.
Qed.

(** * 2. Expansions and real analytic functions *)

(** [f] has the expansion [a] of radius [r] at [p]. *)
Definition expansion_at `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (f : (Fin n -> R) -> R) (p : Fin n -> R)
  (a : (Fin n -> nat) -> R) (r : R) : Type
  := prod (prod (0 < r) (mps_bounded a r))
       (forall h : Fin n -> R, sum_fin n (fun i => Rabs (h i)) < r
          -> mps_sum a h (f (fun i => p i + h i))).

(** In no variables the diamond's condition [|h_1| + … + |h_n| < r] is
    [0 < r]. *)
Example expansion_at_zero_variables `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : (Fin 0 -> R) -> R) (p : Fin 0 -> R)
  (a : (Fin 0 -> nat) -> R) (r : R)
  : expansion_at f p a r
    = prod (prod (0 < r) (mps_bounded a r))
        (forall h : Fin 0 -> R, 0 < r -> mps_sum a h (f (fun i => p i + h i)))
  := idpath.

(** H2: [f] is real analytic at [p]. *)
Definition real_analytic_at `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (f : (Fin n -> R) -> R) (p : Fin n -> R) : Type
  := merely {a : (Fin n -> nat) -> R & {r : R & expansion_at f p a r}}.

(** H2: [f] is real analytic at each point of [U]. *)
Definition real_analytic_on `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (U : (Fin n -> R) -> Type) (f : (Fin n -> R) -> R)
  : Type
  := forall p, U p -> real_analytic_at f p.

(** The diamond of radius [r] about the origin. *)
Definition diamond `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (r : R) (x : Fin n -> R) : Type
  := sum_fin n (fun i => Rabs (x i)) < r.

(** In one variable the diamond is the interval [|x| < r]. *)
Example diamond_one_variable `{lem : ExcludedMiddle} `{ua : Univalence} (r : R) (x : Fin 1 -> R)
  : diamond r x = (0 + Rabs (x (inr tt)) < r)
  := idpath.

Example real_analytic_on_diamond_zero_variables `{lem : ExcludedMiddle} `{ua : Univalence}
  (r : R) (f : (Fin 0 -> R) -> R)
  : real_analytic_on (diamond r) f = (forall p, 0 < r -> real_analytic_at f p)
  := idpath.

(** A constant has the expansion [c · 1] of radius [1] at every
    point. *)
Lemma expansion_at_const `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (c : R) (p : Fin n -> R)
  : expansion_at (fun _ => c) p (fun α => c * mone α) 1.
Proof.
  refine (Rlt_0_1, _, _).
  - refine (tr (Rabs c; _)). intro α.
    rewrite pow_1_l, Rabs_mult. unfold mone.
    destruct (dec (mdeg α = 0%nat)).
    + rewrite Rabs_R1. assert (e : Rabs c * 1 * 1 = Rabs c) by cring_paths.
      rewrite e. apply Rle_refl.
    + rewrite Rabs_R0. pose proof (Rabs_pos c) as hc.
      assert (e : Rabs c * 0 * 1 = 0) by cring_paths. rewrite e. exact hc.
  - intros h _.
    assert (e : c * 1 = c) by cring_paths.
    exact (transport (mps_sum _ h) e (mps_sum_scal c mone h 1 (mps_sum_mone h))).
Qed.

Lemma real_analytic_at_const `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (c : R) (p : Fin n -> R)
  : real_analytic_at (fun _ => c) p.
Proof.
  exact (tr (_; (_; expansion_at_const c p))).
Qed.

(** * 3. The sum of a bounded family is real analytic *)

(** H3 with the data: at a point [p] of the diamond the recentred
    family is an expansion of radius [(r - Σ_i |p_i|) / (n + 1)]. *)
Theorem expansion_at_recentre `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (a : (Fin n -> nat) -> R) (r M : R) (hr : 0 < r)
  (hM : forall α, Rabs (a α) * pow r (mdeg α) ≤ M) (f : (Fin n -> R) -> R)
  (hf : forall x, sum_fin n (fun i => Rabs (x i)) < r -> mps_sum a x (f x))
  (p : Fin n -> R) (hp : sum_fin n (fun i => Rabs (p i)) < r)
  : {b : (Fin n -> nat) -> R & {s : R & expansion_at f p b s}}.
Proof.
  destruct (mps_recentre_cv a r M hr hM p hp) as [b hb].
  set (k := sum_fin n (fun i => Rabs (p i))) in *.
  set (s := (r - k) / (INR n + 1)).
  assert (hn : 0 < INR n + 1) by (pose proof (INR_nonneg n); linarith).
  assert (hs : 0 < s) by (apply Rdiv_pos; [linarith | exact hn]).
  assert (hse : INR n * s + s = r - k).
  { unfold s. cfield_paths. exact (Rlt_neq _ hn). }
  assert (hns : 0 ≤ INR n * s) by (apply Rmult_le_pos; [apply INR_nonneg | linarith]).
  exists b, s. refine (hs, _, _).
  - assert (hs0 : 0 ≤ s) by linarith.
    pose proof (sum_fin_abs_shift_le n p (fun _ => s) (fun _ => hs0)) as h1.
    rewrite sum_fin_const_R in h1.
    change (sum_fin n (fun i => Rabs (p i))) with k in h1. clearbody k s.
    assert (hyr : sum_fin n (fun i => Rabs (Rabs (p i) + s)) < r) by linarith.
    refine (tr (_; _)). intro β.
    pose proof (mps_recentre_bounded a r M hr hM p (fun _ => s) (fun _ => hs0) hyr b hb β)
      as hB.
    rewrite mpow_const in hB. exact hB.
  - intros h hh.
    pose proof (sum_fin_abs_shift_le n p (fun i => Rabs (h i)) (fun i => Rabs_pos (h i))) as h1.
    pose proof (sum_fin_abs_plus_le n p h) as h2.
    change (sum_fin n (fun i => Rabs (p i))) with k in h1, h2. clearbody k s.
    refine (mps_recentre_sum a r M hr hM p h _ b hb _ (hf _ _)); linarith.
Qed.

(** H3. *)
Theorem real_analytic_at_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (a : (Fin n -> nat) -> R) (r : R) (hr : 0 < r)
  (ha : mps_bounded a r) (f : (Fin n -> R) -> R)
  (hf : forall x, sum_fin n (fun i => Rabs (x i)) < r -> mps_sum a x (f x))
  (p : Fin n -> R) (hp : sum_fin n (fun i => Rabs (p i)) < r)
  : real_analytic_at f p.
Proof.
  strip_truncations. destruct ha as [M hM].
  destruct (expansion_at_recentre a r M hr hM f hf p hp) as [b [s e]].
  exact (tr (b; (s; e))).
Qed.

Theorem real_analytic_on_diamond `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (a : (Fin n -> nat) -> R) (r : R) (hr : 0 < r)
  (ha : mps_bounded a r) (f : (Fin n -> R) -> R)
  (hf : forall x, diamond r x -> mps_sum a x (f x))
  : real_analytic_on (diamond r) f.
Proof.
  intros p hp. exact (real_analytic_at_sum a r hr ha f hf p hp).
Qed.

(** * 4. Sums of real analytic functions *)

Lemma abs_plus_weight_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y m u v : R) (hm : 0 ≤ m) (hu : m ≤ u) (hv : m ≤ v)
  : Rabs (x + y) * m ≤ Rabs x * u + Rabs y * v.
Proof.
  pose proof (Rmult_le_compat_r m _ _ hm (Rabs_triang x y)) as h1.
  pose proof (Rmult_le_compat_l (Rabs x) _ _ (Rabs_pos x) hu) as h2.
  pose proof (Rmult_le_compat_l (Rabs y) _ _ (Rabs_pos y) hv) as h3.
  assert (he : (Rabs x + Rabs y) * m = Rabs x * m + Rabs y * m) by cring_paths.
  linarith.
Qed.

Theorem expansion_at_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (f g : (Fin n -> R) -> R) (p : Fin n -> R)
  (a b : (Fin n -> nat) -> R) (r r' : R)
  (ea : expansion_at f p a r) (eb : expansion_at g p b r')
  : expansion_at (fun x => f x + g x) p (fun α => a α + b α) (Rmin r r').
Proof.
  destruct ea as [[hr ha] hf], eb as [[hr' hb] hg].
  pose proof (Rmin_l r r') as hl. pose proof (Rmin_r r r') as hl'.
  pose proof (Rmin_pos _ _ hr hr') as hm.
  refine (hm, _, _).
  - strip_truncations. destruct ha as [M hM], hb as [M' hM'].
    refine (tr (M + M'; _)). intro α.
    assert (h0 : 0 ≤ Rmin r r') by linarith.
    pose proof (abs_plus_weight_le (a α) (b α) _ _ _ (pow_le _ (mdeg α) h0)
                  (pow_incr _ _ (mdeg α) h0 hl) (pow_incr _ _ (mdeg α) h0 hl')) as h1.
    pose proof (hM α). pose proof (hM' α). linarith.
  - intros h hh. apply mps_sum_plus; [apply hf | apply hg]; linarith.
Qed.

Theorem real_analytic_at_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (f g : (Fin n -> R) -> R) (p : Fin n -> R)
  (hf : real_analytic_at f p) (hg : real_analytic_at g p)
  : real_analytic_at (fun x => f x + g x) p.
Proof.
  strip_truncations. destruct hf as [a [r ea]], hg as [b [r' eb]].
  exact (tr (_; (_; expansion_at_plus f g p a b r r' ea eb))).
Qed.

(** * 5. Along a line *)

Lemma sum_fin_abs_scal_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (t : R) (x : Fin n -> R)
  : sum_fin n (fun i => Rabs (t * x i)) ≤ Rabs t * sum_fin n (fun i => Rabs (x i)).
Proof.
  rewrite <- sum_fin_scal_R. apply sum_fin_le_R. intro i. rewrite Rabs_mult. apply Rle_refl.
Qed.

(** For [|t| < r / (S + 1)] with [S ≥ 0], [|t| S < r]: the radius of
    the series along a line of direction [x], at [S = Σ_i |x_i|]. *)
Lemma line_radius `{lem : ExcludedMiddle} `{ua : Univalence} (r S : R) (hr : 0 < r) (hS : 0 ≤ S)
  : {s : R & prod (0 < s) (forall t, Rabs t < s -> Rabs t * S < r)}.
Proof.
  assert (hS1 : 0 < S + 1) by linarith.
  set (s := r / (S + 1)).
  assert (hs : 0 < s) by exact (Rdiv_pos _ _ hr hS1).
  assert (hse : s * (S + 1) = r) by (unfold s; cfield_paths; exact (Rlt_neq _ hS1)).
  clearbody s. exists s. refine (hs, _). intros t ht.
  pose proof (Rmult_lt_compat_r (S + 1) _ _ hS1 ht) as h1.
  assert (he : Rabs t * (S + 1) = Rabs t * S + Rabs t) by cring_paths.
  pose proof (Rabs_pos t). linarith.
Qed.

(** An expansion at [p] gives [f (p + t x)] as a power series in [t]
    with coefficients [mhom a d x], by [mhom_scal_x]. *)
Theorem expansion_at_line `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (f : (Fin n -> R) -> R) (p : Fin n -> R)
  (a : (Fin n -> nat) -> R) (r : R) (e : expansion_at f p a r) (x : Fin n -> R) (t : R)
  (ht : Rabs t * sum_fin n (fun i => Rabs (x i)) < r)
  : infinite_sum (fun d => mhom a d x * pow t d) (f (fun i => p i + t * x i)).
Proof.
  destruct e as [_ hf].
  assert (hh : sum_fin n (fun i => Rabs (t * x i)) < r).
  { pose proof (sum_fin_abs_scal_le n t x). linarith. }
  refine (infinite_sum_ext _ _ _ _ (hf _ hh)).
  intro d. rewrite mhom_scal_x. cring_paths.
Qed.

(** The function [t ↦ f (p + t x)] of a function real analytic at [p]
    is given by a power series near [0]. *)
Theorem real_analytic_at_line `{lem : ExcludedMiddle} `{ua : Univalence}
  {n : nat} (f : (Fin n -> R) -> R) (p : Fin n -> R)
  (hf : real_analytic_at f p) (x : Fin n -> R)
  : merely {c : nat -> R & {s : R & prod (0 < s)
      (forall t, Rabs t < s -> infinite_sum (fun d => c d * pow t d) (f (fun i => p i + t * x i)))}}.
Proof.
  strip_truncations. destruct hf as [a [r e]].
  destruct (line_radius r (sum_fin n (fun i => Rabs (x i))) (fst (fst e))
              (sum_fin_nonneg_R n _ (fun i => Rabs_pos (x i)))) as [s [hs hst]].
  refine (tr ((fun d => mhom a d x); (s; (hs, _)))).
  intros t ht. exact (expansion_at_line f p a r e x t (hst t ht)).
Qed.
