(** Linear forms of independent standard normals are normal
    ([linear_form_normal]): if [Z₀, Z₁, …] are independent with law
    [N(0, 1)], then [m + Σ_{k<n} aₖ Zₖ] has the distribution function of
    [N(m, s²)] for [s² = Σ_{k<n} aₖ²] with [s > 0]. This is the one-dimensional face
    of the multivariate normal [μ + A Z]: each coordinate, and each
    linear combination of coordinates, is such a form.

    The characteristic function of [aₖ Zₖ] is [e^{-aₖ²t²/2}]
    ([char_fn_scaled_normal], by Statistics/CharFnAffine's
    [char_fn_scale]). The partial sum [Σ_{k<n} aₖ Zₖ] is independent of
    [aₙ Zₙ] (Probability/IndependentLeaveOut, leaving out the index [n]
    among the first [n + 1]), so by [char_fn_add] and induction the
    characteristic function of the form is [e^{-(Σ aₖ²) t²/2}]
    ([char_fn_linear_form]). With [char_fn_shift] it is that of
    [N(m, s²)] (Statistics/NormalSum's [char_fn_normal_affine]), and
    Lévy's uniqueness theorem gives the distribution functions.

    Original; following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), (1.132)–(1.133), p. 60, and Table 1.1, p. 59. The
    conclusion is the distribution function, for [s > 0]; the law itself
    and the point mass at [m] when [s = 0] are map row (d1b).

    Contents:
    1. Linear forms
    2. Their characteristic functions
    3. Linear forms are normal
    4. Examples

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Exp Complex TrigSeries.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation
  Independence DistributionFunction Density NormalDensity DensityMeasure NormalAffine
  IndependentLeaveOut.
From Quince.Statistics Require Import CharacteristicFunction CharFnNormal LevyUniqueness
  CharFnAffine NormalSum.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Linear forms *)

(** [Σ_{k<n} aₖ Zₖ]. *)
Definition linear_form {X : Type} (a : nat -> R) (Z : nat -> X -> R) (n : nat) (x : X) : R
  := sum_range (fun k => a k * Z k x) n.

Example linear_form_0 {X : Type} (a : nat -> R) (Z : nat -> X -> R) (x : X)
  : linear_form a Z 0 x = 0 := idpath.

Section GaussianLinear.

  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) (Z : nat -> X -> R).

  Lemma linear_form_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
      (hm : forall k, IsMeasurableMap (Z k))
      (a : nat -> R) (n : nat) : IsMeasurableMap (linear_form a Z n).
  Proof.
    induction n as [| n IH].
    - exact (measurable_real_const 0).
    - exact (measurable_real_plus (linear_form a Z n) (fun x => a n * Z n x)
               (IsMeasurableMap1 := measurable_real_scal (a n) (Z n))).
  Qed.

  (** The partial sum [Σ_{k<n} aₖ Zₖ] is independent of [aₙ Zₙ]: it is
      the sum over the first [n + 1] indices with [n] left out. *)
  Lemma indep_next `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (Z k))
      (hi : IndependentRVSeq P Z) (a : nat -> R) (n : nat)
    : IndependentRV P (linear_form a Z n) (fun x => a n * Z n x).
  Proof.
    pose proof (leave_out_sum_independent P Z (S n) n (fun k y => a k * y) hm hi
                  (fun k => measurable_real_scal (a k) idmap) idmap (fun y => a n * y)
                  measurable_idmap (IsMeasurableMap0 := measurable_real_scal (a n) idmap)) as ind.
    assert (cancel : forall u v w : R, u + w = v + w -> v = u).
    { intros u v w p. refine ((_ : v = v + w - w) @ ap (fun r => r - w) p^ @ _); cring_paths. }
    assert (e : (fun x => idmap (leave_out_hsum Z (S n) n (fun k y => a k * y) x))
                = linear_form a Z n).
    { apply path_forall; intro x. unfold leave_out_hsum, linear_form.
      exact (cancel _ _ _ (leave_out_split (fun k => a k * Z k x) (S n) n (leq_refl _))). }
    rewrite e in ind. exact ind.
  Qed.

  (** * 2. Their characteristic functions *)

  (** [φ_{c Zₖ}(t) = e^{-c²t²/2}]. *)
  Lemma char_fn_scaled_normal `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (Z k))
      (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1)) (c : R) (k : nat) (t : R)
    : char_fn (law P (fun x => c * Z k x)) t = Build_C (normal_damp c t) 0.
  Proof.
    rewrite (char_fn_scale P (Z k) c t), (hZ k), (char_fn_normal (t * c)).
    unfold normal_damp. apply path_C; cbn [Re Im]; [apply ap; cring_paths | reflexivity].
  Qed.

  (** [φ(t) = e^{-(Σ aₖ²) t²/2}] for [Σ_{k<n} aₖ Zₖ]. *)
  Theorem char_fn_linear_form `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (Z k))
      (hi : IndependentRVSeq P Z) (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1))
      (a : nat -> R) (n : nat) (t : R)
    : char_fn (law P (linear_form a Z n)) t
      = Build_C (exp (- (sum_range (fun k => a k * a k) n * (t * t) / 2))) 0.
  Proof.
    induction n as [| n IH].
    - (** The empty form is [0 Z₀]. *)
      pose proof (char_fn_scale P (Z 0) 0 t) as e0.
      assert (z : (fun x => 0 * Z 0%nat x) = linear_form a Z 0)
        by (apply path_forall; intro x; cbn; cring_paths).
      rewrite z in e0. rewrite e0, (hZ 0%nat), (char_fn_normal (t * 0)).
      apply path_C; cbn [Re Im]; [apply ap; cbn; cring_paths | reflexivity].
    - change (linear_form a Z (S n)) with (fun x => linear_form a Z n x + a n * Z n x).
      pose proof (linear_form_measurable hm a n).
      rewrite (char_fn_add P (linear_form a Z n) (fun x => a n * Z n x)
                 (IsMeasurableMap1 := measurable_real_scal (a n) (Z n)) (indep_next hm hi a n) t),
        IH, (char_fn_scaled_normal hm hZ).
      unfold normal_damp. apply path_C; cbn [Re Im mult C_mult].
      + change (sum_range (fun k => a k * a k) n.+1)
          with (sum_range (fun k => a k * a k) n + a n * a n).
        assert (ex : - ((sum_range (fun k => a k * a k) n + a n * a n) * (t * t) / 2)
                     = - (sum_range (fun k => a k * a k) n * (t * t) / 2)
                       + - (a n * t * (a n * t) / 2)) by cring_paths.
        rewrite ex, exp_plus. cring_paths.
      + cring_paths.
  Qed.

  (** * 3. Linear forms are normal *)

  (** [m + Σ_{k<n} aₖ Zₖ] has the distribution function of [N(m, s²)]
      for [s² = Σ_{k<n} aₖ²]. *)
  Theorem linear_form_normal `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (Z k))
      (hi : IndependentRVSeq P Z) (hZ : forall k, law P (Z k) = dprob (normal_density 0 1 Rlt_0_1))
      (a : nat -> R) (n : nat) (m s : R) (hs : 0 < s)
    (hs2 : s * s = sum_range (fun k => a k * a k) n) (t : R)
    : distribution_function (law P (fun x => m + linear_form a Z n x)) t
      = distribution_function (dprob (normal_density m s hs)) t.
  Proof.
    pose proof (linear_form_measurable hm a n).
    apply levy_uniqueness.
    1: exact (isprobabilitymeasure_law P _).
    1: exact _.
    intro u.
    rewrite (char_fn_shift P (linear_form a Z n) m u), (char_fn_linear_form hm hi hZ), char_fn_normal_affine.
    unfold phase, normal_damp.
    assert (ex : s * u * (s * u) = s * s * (u * u)) by cring_paths.
    rewrite ex, hs2.
    apply path_C; cbn [Re Im mult C_mult]; cring_paths.
  Qed.

End GaussianLinear.

(** * 4. Examples *)

(** A form over [n + 1] terms adds the last term to the form over [n]. *)
Example linear_form_succ {X : Type} (a : nat -> R) (Z : nat -> X -> R) (n : nat) (x : X)
  : linear_form a Z (S n) x = linear_form a Z n x + a n * Z n x := idpath.
