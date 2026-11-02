(** Equal characteristic functions give equal expectations of every
    polynomial in [cos (ω x + β)] ([char_fn_eq_polyfun_cos]), the first
    step of Lévy's uniqueness theorem by trigonometric approximation.

    A list of pairs [(a, k)] stands for the cosine sum
    [Σ a cos (k y)] ([cosine_sum]). Cosine sums are closed under products
    ([cosine_sum_mult]), by [cos u cos v = (cos (u + v) + cos (u - v)) / 2]
    ([cos_mult_cos]), so a polynomial in [cos y] is a cosine sum
    ([polyfun_cosine_sum]), by induction on [IsPolyFun]. The expectation of
    [cos (k (ω x + β))] is [cos (k β) Re φ(k ω) - sin (k β) Im φ(k ω)]
    by the addition formula ([expectation_cos_affine]), so the
    expectation of a cosine sum in [ω x + β] is a sum of values of [φ]
    ([expectation_cosine_sum]), and two laws with the same [φ] give it the
    same value.

    Original. The uniqueness theorem it begins is stated in Avigad,
    Hölzl and Serafin, "A formally verified proof of the central limit
    theorem", arXiv 1405.7012v3, section 4.3, pp. 29–30
    ([Levy_uniqueness]), who prove it by the inversion formula; the
    route through trigonometric approximation is this library's.

    Contents:
    1. Cosine sums
    2. Products of cosine sums
    3. Expectations of cosine sums
    4. Equal characteristic functions
    5. Examples

    Layer: Statistics.
    Dependencies: Statistics CharacteristicFunction; Probability
    LebesgueExpectation, ProbabilityMeasure; Measure Integrable,
    MeasurableReal, Borel, MeasurableMap, SigmaAlgebra; Analysis PolyFun,
    TrigBounds, TrigDerivative, TrigIdentities, TrigSeries, Complex, Continuity; Numbers Linarith;
    Reals Axioms, Derived, Ring, Order, Inequalities; Hierarchy List,
    Operations, Notations; HoTT Basics, Types, Truncations.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Complex TrigSeries TrigIdentities TrigDerivative
  TrigBounds PolyFun.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation.
From Quince.Statistics Require Import CharacteristicFunction.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Cosine sums *)

(** [(a, k) :: l] stands for [a cos (k y) + Σ l]. *)
Fixpoint cosine_sum (l : list (R * R)) (y : R) : R
  := match l with
     | nil => 0
     | (a, k) :: l' => a * cos (k * y) + cosine_sum l' y
     end.

Lemma cosine_sum_app (l1 l2 : list (R * R)) (y : R)
  : cosine_sum (l1 ++ l2) y = cosine_sum l1 y + cosine_sum l2 y.
Proof.
  induction l1 as [|[a k] l1 IH]; cbn.
  - ring_paths.
  - rewrite IH. ring_paths.
Qed.

(** Each term of [l] multiplied by [a cos (k y)], as two terms. *)
Fixpoint cos_scale (a k : R) (l : list (R * R)) : list (R * R)
  := match l with
     | nil => nil
     | (a', k') :: l' => (/ 2 * (a * a'), k + k') :: (/ 2 * (a * a'), k - k') :: cos_scale a k l'
     end.

Fixpoint cos_pairs (l1 l2 : list (R * R)) : list (R * R)
  := match l1 with
     | nil => nil
     | (a, k) :: l1' => cos_scale a k l2 ++ cos_pairs l1' l2
     end.

(** * 2. Products of cosine sums *)

Section Products.

  Context `{ExcludedMiddle}.

  Lemma cos_mult_cos (u v : R) : cos u * cos v = / 2 * cos (u + v) + / 2 * cos (u - v).
  Proof.
    pose proof (snd (sin_cos_plus u v)) as p. pose proof (snd (sin_cos_plus u (- v))) as m.
    rewrite (fst (sin_cos_neg v)), (snd (sin_cos_neg v)) in m.
    change (u - v) with (u + - v). rewrite p, m.
    field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
  Qed.

  Lemma cosine_sum_scale (a k : R) (l : list (R * R)) (y : R)
    : cosine_sum (cos_scale a k l) y = a * cos (k * y) * cosine_sum l y.
  Proof.
    induction l as [|[a' k'] l IH]; cbn.
    - ring_paths.
    - rewrite IH.
      assert (e1 : (k + k') * y = k * y + k' * y) by ring_paths.
      assert (e2 : (k - k') * y = k * y - k' * y) by ring_paths.
      rewrite e1, e2.
      transitivity (a * a' * (cos (k * y) * cos (k' * y)) + a * cos (k * y) * cosine_sum l y).
      + rewrite cos_mult_cos. ring_paths.
      + ring_paths.
  Qed.

  Lemma cosine_sum_mult (l1 l2 : list (R * R)) (y : R)
    : cosine_sum l1 y * cosine_sum l2 y = cosine_sum (cos_pairs l1 l2) y.
  Proof.
    induction l1 as [|[a k] l1 IH]; cbn.
    - ring_paths.
    - rewrite cosine_sum_app, cosine_sum_scale, <- IH. ring_paths.
  Qed.

  (** A polynomial in [cos y] is a cosine sum. *)
  Lemma polyfun_cosine_sum (q : R -> R) (hq : IsPolyFun q)
    : {l : list (R * R) & forall y, q (cos y) = cosine_sum l y}.
  Proof.
    induction hq as [c | | f g _ [l1 e1] _ [l2 e2] | f g _ [l1 e1] _ [l2 e2]].
    - exists ((c, 0) :: nil). intro y. cbn. assert (z : 0 * y = 0) by ring_paths.
      rewrite z, cos_0. ring_paths.
    - exists ((1, 1) :: nil). intro y. cbn. assert (z : 1 * y = y) by ring_paths.
      rewrite z. ring_paths.
    - exists (l1 ++ l2). intro y. rewrite cosine_sum_app, e1, e2. reflexivity.
    - exists (cos_pairs l1 l2). intro y. rewrite <- cosine_sum_mult, e1, e2. reflexivity.
  Qed.

End Products.

(** * 3. Expectations of cosine sums *)

Section Expectations.

  Context `{Univalence} `{ExcludedMiddle}.

  (** [E cos (k (ω x + β))], read off [φ(k ω)]. *)
  Definition char_cos (Q : (R -> HProp) -> R) (k w b : R) : R
    := cos (k * b) * Re (char_fn Q (k * w)) - sin (k * b) * Im (char_fn Q (k * w)).

  Fixpoint char_cosine_sum (Q : (R -> HProp) -> R) (l : list (R * R)) (w b : R) : R
    := match l with
       | nil => 0
       | (a, k) :: l' => a * char_cos Q k w b + char_cosine_sum Q l' w b
       end.

  Lemma measurable_cos_affine (k w b : R)
    : IsMeasurableMap (fun x : R => cos (k * (w * x + b))).
  Proof.
    refine (borel_continuous_R _ (IsContinuous0 := iscontinuous_of_pt _ _)).
    intro x. refine (continuity_pt_comp (fun x => k * (w * x + b)) cos x _ (continuity_pt_cos _)).
    refine (continuity_pt_mult (fun _ => k) _ x (continuity_pt_const k x) _).
    refine (continuity_pt_plus _ (fun _ => b) x _ (continuity_pt_const b x)).
    exact (continuity_pt_mult (fun _ => w) idmap x (continuity_pt_const w x)
             (continuity_pt_id x)).
  Qed.

  Context (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q}.

  Lemma expectation_cos_affine (k w b : R)
    : expectation Q (fun x => cos (k * (w * x + b))) = char_cos Q k w b.
  Proof.
    assert (e : (fun x => cos (k * (w * x + b)))
                = (fun x => cos (k * b) * cos ((k * w) * x)
                            + - (sin (k * b) * sin ((k * w) * x)))).
    { apply path_forall; intro x.
      assert (z : k * (w * x + b) = (k * w) * x + k * b) by ring_paths.
      rewrite z, (snd (sin_cos_plus _ _)). ring_paths. }
    rewrite e.
    pose proof (measurable_cos_scale (k * w)). pose proof (measurable_sin_scale (k * w)).
    pose proof (integrable_scal_bounded Q (cos (k * b)) (fun x => cos ((k * w) * x))
                  (fun x => cos_abs_le _)) as i1.
    pose proof (integrable_scal_bounded Q (sin (k * b)) (fun x => sin ((k * w) * x))
                  (fun x => sin_abs_le _)) as i2.
    pose proof (integrable_opp (pmeasure Q) (fun x => sin (k * b) * sin ((k * w) * x))) as i3.
    rewrite (expectation_plus Q _ _ (IsIntegrable0 := i1) (IsIntegrable1 := i3)),
      expectation_opp, !expectation_scal.
    1: reflexivity. all: exact _.
  Qed.

  Lemma integrable_cosine_sum (l : list (R * R)) (w b : R)
    : IsIntegrable (pmeasure Q) (fun x => cosine_sum l (w * x + b)).
  Proof.
    induction l as [|[a k] l IH]; cbn.
    - exact (integrable_const Q 0).
    - pose proof (integrable_scal_bounded Q a (fun x => cos (k * (w * x + b)))
                    (IsMeasurableMap0 := measurable_cos_affine k w b) (fun x => cos_abs_le _)).
      exact (integrable_plus (pmeasure Q) (fun x => a * cos (k * (w * x + b)))
               (fun x => cosine_sum l (w * x + b))).
  Qed.

  Lemma expectation_cosine_sum (l : list (R * R)) (w b : R)
    : expectation Q (fun x => cosine_sum l (w * x + b)) = char_cosine_sum Q l w b.
  Proof.
    induction l as [|[a k] l IH]; cbn.
    - exact (expectation_const Q 0).
    - pose proof (integrable_scal_bounded Q a (fun x => cos (k * (w * x + b)))
                    (IsMeasurableMap0 := measurable_cos_affine k w b) (fun x => cos_abs_le _)).
      pose proof (integrable_cosine_sum l w b).
      rewrite (expectation_plus Q (fun x => a * cos (k * (w * x + b)))
                 (fun x => cosine_sum l (w * x + b))),
        (expectation_scal Q a _ (IsMeasurableMap0 := measurable_cos_affine k w b)),
        expectation_cos_affine, IH.
      1: reflexivity. all: exact _.
  Qed.

End Expectations.

(** * 4. Equal characteristic functions *)

Section Equal.

  Context `{Univalence} `{ExcludedMiddle} (Q1 Q2 : (R -> HProp) -> R)
    `{!IsProbabilityMeasure Q1} `{!IsProbabilityMeasure Q2}
    (hphi : forall t, char_fn Q1 t = char_fn Q2 t).

  Lemma char_cosine_sum_eq (l : list (R * R)) (w b : R)
    : char_cosine_sum Q1 l w b = char_cosine_sum Q2 l w b.
  Proof.
    induction l as [|[a k] l IH]; cbn.
    - reflexivity.
    - unfold char_cos. rewrite hphi, IH. reflexivity.
  Qed.

  (** Two laws with the same characteristic function give every
      polynomial in [cos (ω x + β)] the same expectation. *)
  Theorem char_fn_eq_polyfun_cos (q : R -> R) (hq : IsPolyFun q) (w b : R)
    : expectation Q1 (fun x => q (cos (w * x + b)))
      = expectation Q2 (fun x => q (cos (w * x + b))).
  Proof.
    destruct (polyfun_cosine_sum q hq) as [l e].
    assert (ef : (fun x => q (cos (w * x + b))) = (fun x => cosine_sum l (w * x + b)))
      by (apply path_forall; intro x; exact (e _)).
    rewrite ef, !expectation_cosine_sum. 1: exact (char_cosine_sum_eq l w b). all: exact _.
  Qed.

End Equal.

(** * 5. Examples *)

(** A one-term cosine sum is its term. *)
Example cosine_sum_one (a k y : R) : cosine_sum ((a, k) :: nil) y = a * cos (k * y) + 0
  := idpath.

(** [cos_scale] makes two terms of each, with the sum and difference
    of the frequencies. *)
Example cos_scale_one (a k a' k' : R)
  : cos_scale a k ((a', k') :: nil)
    = (/ 2 * (a * a'), k + k') :: (/ 2 * (a * a'), k - k') :: nil
  := idpath.

Example cos_pairs_nil (l : list (R * R)) : cos_pairs nil l = nil := idpath.

Section ExamplesE.

  Context `{Univalence} `{ExcludedMiddle} (Q : (R -> HProp) -> R).

  Example char_cos_at (k w b : R)
    : char_cos Q k w b
      = cos (k * b) * expectation Q (fun x => cos ((k * w) * x))
        - sin (k * b) * expectation Q (fun x => sin ((k * w) * x))
    := idpath.

  Example char_cosine_sum_one (a k w b : R)
    : char_cosine_sum Q ((a, k) :: nil) w b = a * char_cos Q k w b + 0
    := idpath.

End ExamplesE.
