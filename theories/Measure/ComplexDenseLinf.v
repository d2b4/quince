(** Simple functions are dense in complex [L∞]. For [f : X -> C] in
    [L∞ (μ)], SimpleDenseLinf puts a difference of two simple functions
    within [ε/2] of each part of [f] in [‖·‖∞]; the complex function
    with those parts is then within [ε] of [f], since [‖g‖∞] is below
    [ε] once both parts' norms are below [ε/2]
    ([LinfComplex.clinf_norm_lt_of_parts]).

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026), Exercise
    7A.17 (p. 200), at [p = ∞] and [F = C], read on the rendered page.
    Differences: the approximant's real and imaginary parts are each a
    difference of two non-negative simple functions, as in
    SimpleDenseLinf, rather than one complex simple function; the bound
    is stated for every proof that the difference is in [L∞], which is
    a proposition.

    Contents:
    1. Density in complex [L∞]

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms.
From Quince.Analysis Require Import Sequences Complex.
From Quince.Measure Require Import SigmaAlgebra Borel ExtendedReal Measure SimpleFunction
  EssentialSup LinfIntegrable SimpleDenseLinf LinfComplex.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

#[local] Existing Instance measurable_R.

(** * 1. Density in complex [L∞] *)

Section DenseCLinf.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}.

  (** Axler's Exercise 7A.17 at [p = ∞], for complex [f]: a complex
      function whose parts are differences of simple functions in [L∞]
      lies within [ε] of [f]. *)
  Theorem simple_dense_clinf (f : X -> C) `{!IsCLinf mu f} (eps : R) (he : 0 < eps)
    : merely {s1 : X -> R & {t1 : X -> R & {s2 : X -> R & {t2 : X -> R &
        (IsSimple s1 * IsSimple t1 * IsSimple s2 * IsSimple t2
        * IsLinf mu s1 * IsLinf mu t1 * IsLinf mu s2 * IsLinf mu t2
        * IsCLinf mu (fun x => f x - Build_C (s1 x - t1 x) (s2 x - t2 x))
        * (forall h : IsCLinf mu (fun x => f x - Build_C (s1 x - t1 x) (s2 x - t2 x)),
             clinf_norm mu (fun x => f x - Build_C (s1 x - t1 x) (s2 x - t2 x)) < eps))%type}}}}.
  Proof.
    pose proof (Rhalf_pos eps he) as hd.
    pose proof (simple_dense_linf mu (fun x => Re (f x)) _ hd) as a.
    pose proof (simple_dense_linf mu (fun x => Im (f x)) _ hd) as b.
    strip_truncations.
    destruct a as [s1 [t1 [[[[ss1 st1] ls1] lt1] n1]]].
    destruct b as [s2 [t2 [[[[ss2 st2] ls2] lt2] n2]]].
    apply tr. exists s1, t1, s2, t2.
    assert (c : IsCLinf mu (fun x => f x - Build_C (s1 x - t1 x) (s2 x - t2 x)))
      by (split; exact _).
    refine (ss1, st1, ss2, st2, ls1, lt1, ls2, lt2, c, _).
    intro h. refine (clinf_norm_lt_of_parts mu eps _ _ _); [exact (n1 _) | exact (n2 _)].
  Qed.

End DenseCLinf.

End Classical.
