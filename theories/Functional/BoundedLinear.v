(** Bounded linear maps between normed modules. A linear map [A] is
    bounded when [nF (A v) ≤ c * nE v] for some [c ≥ 0]
    ([IsBoundedLinear]). The bounded linear maps contain the identity and
    the zero map and are closed under sums, negatives and composites, and
    under scalars when these commute.

    A bounded linear map is continuous over any scalars. A continuous one
    is bounded when the absolute value takes every positive value
    ([IsAbsSurjective], which [R] and [C] satisfy), and not in general.
    Take the field with two elements, [abs] being [1] off [0], and the
    finitely supported sequences, with [h v] the number of nonzero terms.
    From the norm that is [1] off [0] to the norm [h], the identity is
    continuous, both metrics being discrete, and not bounded.

    A bounded linear functional on an inner product space is
    [IsBounded] of Topology/LinearFunctional ([isbounded_iff]). The
    operator norm is in OperatorNorm.

    Original; Axler, *Measure, Integration & Real Analysis*, Springer
    GTM 282 (2020), author's PDF dated 12 June 2026, 6.42 (p. 167) and
    6.48 (p. 169), for the statements, which are over [R] and [C]. His
    6.43 calls a linear map bounded when the supremum of [nF (A v)] over
    [nE v ≤ 1] is finite; that is [IsBoundedLinear] when the absolute
    value takes every positive value ([bound_of_scaled]).

    Contents:
    1. Bounded linear maps
    2. Operations
    3. Rescaling
    4. Continuity
    5. Linear functionals
    6. Examples

    Layer: Functional.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring OrderedRing CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space FilterLimit Metric MetricLimit InnerNorm LinearFunctional.
From Quince.Functional Require Import Normed.

Local Open Scope hierarchy_scope.

(** * 1. Bounded linear maps *)

Class IsBoundedLinear {K E F : Type} `{Plus E, Scalar K E} `{Plus F, Scalar K F}
  (nE : E -> R) (nF : F -> R) (A : E -> F) := {
  bounded_hom :: IsModuleHom (R := K) A ;
  bounded_const : merely {c : R & prod (0 ≤ c) (forall v : E, nF (A v) ≤ c * nE v)} }.

#[global] Arguments bounded_const {K E F _ _ _ _} nE nF A {_}.

(** * 2. Operations *)

Section Operations.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}.

  Global Instance isboundedlinear_idmap `{ua : Univalence} : IsBoundedLinear (K := K) nE nE idmap.
  Proof.
    refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ _).
    refine (tr (1; (Rlt_le_incl _ _ Rlt_0_1, fun v => Rle_rewrite_r _ (Rle_refl _)))).
    cring_paths.
  Qed.

  Global Instance isboundedlinear_zero `{ua : Univalence}
      : IsBoundedLinear (K := K) nE nF (fun _ => 0).
  Proof.
    refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ _).
    - constructor.
      + intros _ _. exact (monoid_unit_l (op := plus) 0)^.
      + intros r _. exact (scalar_zero_r r)^.
    - refine (tr (0; (Rle_refl 0, fun v => _))).
      rewrite (normed_norm_zero abs nF).
      refine (Rle_rewrite_r _ (Rle_refl 0)). cring_paths.
  Qed.

  Context (A B : E -> F) `{!IsBoundedLinear (K := K) nE nF A} `{!IsBoundedLinear (K := K) nE nF B}.

  Global Instance isboundedlinear_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsBoundedLinear (K := K) nE nF (fun v => A v + B v).
  Proof.
    refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ _).
    - constructor.
      + intros m m'. rewrite (modulehom_plus A), (modulehom_plus B). exact (abgroup_interchange (op := plus) _ _ _ _).
      + intros r m. rewrite (modulehom_scalar A), (modulehom_scalar B). exact (scalar_plus_r _ _ _)^.
    - pose proof (bounded_const nE nF A) as a. pose proof (bounded_const nE nF B) as b.
      strip_truncations. destruct a as [c [hc ha]], b as [d [hd hb]].
      refine (tr (c + d; (_, fun v => _))).
      + linarith.
      + pose proof (normed_triangle (abs := abs) (nrm := nF) (A v) (B v)) as t.
        pose proof (ha v). pose proof (hb v).
        refine (Rle_rewrite_r (_ : c * nE v + d * nE v = _) _); [cring_paths | linarith].
  Qed.

  Global Instance isboundedlinear_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsBoundedLinear (K := K) nE nF (fun v => - A v).
  Proof.
    refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ _).
    - constructor.
      + intros m m'. rewrite (modulehom_plus A). refine (group_inv_op (op := plus) _ _ @ _).
        exact (abgroup_comm (op := plus) _ _).
      + intros r m. rewrite (modulehom_scalar A). exact (scalar_neg_r _ _)^.
    - pose proof (bounded_const nE nF A) as a. strip_truncations. destruct a as [c [hc ha]].
      refine (tr (c; (hc, fun v => _))). rewrite (normed_neg abs nF). exact (ha v).
  Qed.

End Operations.

Global Instance isboundedlinear_scalar `{ua : Univalence}
    {K : Type} `{IsCommutativeRing K} (abs : K -> R)
  `{!IsAbsValue abs} {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E}
  `{Plus F, Zero F, Neg F, Scalar K F} (nE : E -> R) (nF : F -> R)
  `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF} (k : K) (A : E -> F)
  `{!IsBoundedLinear (K := K) nE nF A}
  : IsBoundedLinear (K := K) nE nF (fun v => scalar k (A v)).
Proof.
  refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ _).
  pose proof (bounded_const nE nF A) as a. strip_truncations. destruct a as [c [hc ha]].
  pose proof (absval_nonneg (abs := abs) k).
  refine (tr (abs k * c; (Rmult_le_pos _ _ _ hc, fun v => _))); [assumption |].
  rewrite (normed_scalar (abs := abs) (nrm := nF)).
  refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ _ (ha v))); [cring_paths | assumption].
Qed.

Section Compose.

  Context {K : Type} {E F G : Type} `{Plus E, Scalar K E} `{Plus F, Scalar K F} `{Plus G, Scalar K G}
    (nE : E -> R) (nF : F -> R) (nG : G -> R) (A : E -> F) (B : F -> G)
    `{!IsBoundedLinear (K := K) nE nF A} `{!IsBoundedLinear (K := K) nF nG B}.

  Global Instance isboundedlinear_compose `{ua : Univalence}
      : IsBoundedLinear (K := K) nE nG (fun v => B (A v)).
  Proof.
    refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ _).
    pose proof (bounded_const nE nF A) as a. pose proof (bounded_const nF nG B) as b.
    strip_truncations. destruct a as [c [hc ha]], b as [d [hd hb]].
    refine (tr (d * c; (Rmult_le_pos _ _ hd hc, fun v => _))).
    refine (Rle_trans _ _ _ (hb (A v)) (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ hd (ha v)))).
    cring_paths.
  Qed.

End Compose.

(** * 3. Rescaling *)

Section Rescaling.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}.

  (** A vector of norm [0] is [0], and its image has norm [0]. *)
  Lemma norm_image_of_norm_zero `{ua : Univalence}
      (A : E -> F) `{!IsModuleHom (R := K) A} (v : E) (e : nE v = 0)
    : nF (A v) = 0.
  Proof.
    rewrite (normed_zero (abs := abs) (nrm := nE) v e), (modulehom_zero (R := K) A).
    exact (normed_norm_zero abs nF).
  Qed.

  (** A bound on the vectors of norm [s] is a bound on all of them,
      rescaled by [s]. *)
  Lemma bound_of_scaled `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsAbsSurjective abs} (A : E -> F) `{!IsModuleHom (R := K) A} (s b : R) (hs : 0 < s)
    (h : forall v : E, nE v = s -> nF (A v) ≤ b) (v : E)
    : nF (A v) ≤ b / s * nE v.
  Proof.
    destruct (ordered_field_trichotomy 0 (nE v)) as [[l | e] | g].
    - pose (t := s / nE v).
      assert (ht : 0 < t) by exact (Rdiv_pos _ _ hs l).
      pose proof (absval_surjective (abs := abs) t ht) as c.
      strip_truncations. destruct c as [c ec].
      assert (e1 : nE (scalar c v) = s).
      { rewrite (normed_scalar (abs := abs) (nrm := nE)), ec.
        unfold t. cfield_paths. repeat split; positivity. }
      pose proof (h _ e1) as h1.
      rewrite (modulehom_scalar (R := K) A), (normed_scalar (abs := abs) (nrm := nF)), ec in h1.
      assert (hp : 0 ≤ nE v / s) by exact (Rlt_le_incl _ _ (Rdiv_pos _ _ l hs)).
      refine (Rle_rewrite_l (_ : nE v / s * (t * nF (A v)) = _)
                (Rle_rewrite_r (_ : nE v / s * b = _) (Rmult_le_compat_l _ _ _ hp h1))).
      + unfold t. cfield_paths. repeat split; first [exact (Rlt_neq _ hs) | exact (Rlt_neq _ l)].
      + cfield_paths. repeat split; positivity.
    - rewrite (norm_image_of_norm_zero A v e^), <- e.
      refine (Rle_rewrite_r _ (Rle_refl 0)). cring_paths.
    - elim (Rlt_not_le _ _ g (normed_nonneg (abs := abs) (nrm := nE) v)).
  Qed.

  (** * 4. Continuity *)

  Context `{Funext}.

  (** Axler's 6.48, one direction: this one needs no rescaling. *)
  Theorem continuous_of_bounded_linear `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : E -> F) `{!IsBoundedLinear (K := K) nE nF A}
    : @IsContinuous E F (open_metric (norm_dist nE)) (open_metric (norm_dist nF)) A.
  Proof.
    apply (continuous_of_continuous_at (norm_dist nE) A). intro x.
    apply (snd (continuous_at_metric_iff (norm_dist nE) (norm_dist nF) A x)). intros e he.
    pose proof (bounded_const nE nF A) as b.
    strip_truncations. destruct b as [c [hc hb]].
    refine (tr (e / (c + 1); (Rdiv_pos _ _ he (ltac:(linarith) : 0 < c + 1), fun y hy => _))).
    assert (d : norm_dist nF (A x) (A y) ≤ c * norm_dist nE x y).
    { unfold norm_dist. rewrite <- (modulehom_minus (R := K) A). exact (hb _). }
    exact (Rle_lt_trans _ _ _ d (mult_lt_of_lt_div c e _ hc he hy)).
  Qed.

  (** Axler's 6.48, the other, under [IsAbsSurjective], which [R] and
      [C] satisfy: continuity at [0] bounds the vectors of norm [r / 2],
      and [bound_of_scaled] does the rest. *)
  Theorem bounded_linear_of_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsAbsSurjective abs} (A : E -> F) `{!IsModuleHom (R := K) A}
    (cA : @IsContinuous E F (open_metric (norm_dist nE)) (open_metric (norm_dist nF)) A)
    : IsBoundedLinear (K := K) nE nF A.
  Proof.
    pose proof (fst (continuous_at_metric_iff (norm_dist nE) (norm_dist nF) A 0)
                  (@continuous_at_of_continuous _ _ (open_metric _) (open_metric _) A cA 0)
                  1 Rlt_0_1) as h.
    refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ _).
    strip_truncations. destruct h as [r [hr h]].
    assert (hs : 0 < r / 2) by exact (Rdiv_pos _ _ hr Rlt_0_2).
    refine (tr (1 / (r / 2); (Rlt_le_incl _ _ (Rdiv_pos _ _ Rlt_0_1 hs),
                              bound_of_scaled A (r / 2) 1 hs _))).
    intros y ey.
    assert (hy : norm_dist nE 0 y < r).
    { unfold norm_dist. rewrite (monoid_unit_l (op := plus) (- y)), (normed_neg abs nE), ey.
      pose proof (Rdiv_pos _ _ hr Rlt_0_2). linarith. }
    pose proof (h y hy) as hv.
    unfold norm_dist in hv.
    rewrite (modulehom_zero (R := K) A), (monoid_unit_l (op := plus) (- A y)), (normed_neg abs nF) in hv.
    exact (Rlt_le_incl _ _ hv).
  Qed.

End Rescaling.

(** * 5. Linear functionals *)

Lemma isbounded_iff `{lem : ExcludedMiddle} `{ua : Univalence}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
  `{!IsInnerProduct V ip} (f : V -> R) `{!IsModuleHom (R := R) f}
  : IsBounded ip f <-> IsBoundedLinear (K := R) (inner_norm ip) Rabs f.
Proof.
  split.
  - intro b. exact (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ b).
  - intro b. exact (bounded_const _ _ f).
Qed.

(** * 6. Examples *)

(** The identity of [R] is bounded, by the instance at [IsNormed R Rabs]. *)
Example isboundedlinear_idmap_R `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsBoundedLinear (K := R) Rabs Rabs (idmap : R -> R) := _.
