(** Simple functions, and continuous functions zero off a bounded set,
    are dense in complex [Lᵖ], [0 < p < ∞]. For [f] in complex [Lᵖ (μ)]
    its parts are in real [Lᵖ]; SimpleDense puts a difference of two
    simple functions within [δ] of each part, and [δ] the radius of
    [LpComplex.clp_norm_lt_of_parts] puts the complex function they
    make within [ε] of [f] ([simple_dense_clp]). On [R] with Lebesgue
    measure, ContinuousDense does the same with continuous parts zero
    off a bounded set ([continuous_dense_clp]).
    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026), Exercise
    7A.17 (p. 200) and Exercise 7A.19 (p. 201), read on the rendered
    pages, for [F = C]. Differences: 7A.17 allows [p = ∞], not treated
    here; Axler's simple [g] is a function with finitely many values,
    here a function whose real and imaginary parts are each a
    difference of two simple functions, as in SimpleDense; a
    continuous [g : R → C] is one with continuous parts.
    Contents:
    1. Simple functions
    2. Continuous functions
    Layer: Measure.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective.
From Quince.Reals Require Import Axioms Derived Abs MinMax.
From Quince.Analysis Require Import Continuity Complex.
From Quince.Measure Require Import SigmaAlgebra Borel ExtendedReal Measure LebesgueBorel
  SimpleFunction LpIntegrable SimpleDense ContinuousDense LpComplex LpComplexOps.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Simple functions *)

Section Simple.

  (** The complex function with parts [u] and [v], within [ε] of [f] once each part is
      within the radius of [clp_norm_lt_of_parts] of [f]'s. *)
  Lemma clp_near_of_parts `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (p : R) (hp : 0 < p) (eps : R) (he : 0 < eps) (f : X -> C)
    (u v : X -> R) `{!IsLp mu p (fun x => Re (f x) - u x)} `{!IsLp mu p (fun x => Im (f x) - v x)}
    (hu : lp_norm mu p (fun x => Re (f x) - u x) < clp_parts_radius p eps)
    (hv : lp_norm mu p (fun x => Im (f x) - v x) < clp_parts_radius p eps)
    : (IsCLp mu p (fun x => f x - Build_C (u x) (v x))
      * (clp_norm mu p (fun x => f x - Build_C (u x) (v x)) < eps))%type.
  Proof.
    assert (c : IsCLp mu p (fun x => f x - Build_C (u x) (v x))) by (split; assumption).
    exact (c, clp_norm_lt_of_parts mu p hp eps he _ hu hv).
  Qed.

  Theorem simple_dense_clp `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (p : R) (hp : 0 < p) (f : X -> C) `{!IsCLp mu p f}
    (eps : R) (he : 0 < eps)
    : merely {s1 : X -> R & {t1 : X -> R & {s2 : X -> R & {t2 : X -> R &
        (IsSimple s1 * IsSimple t1 * IsSimple s2 * IsSimple t2
        * IsLp mu p s1 * IsLp mu p t1 * IsLp mu p s2 * IsLp mu p t2
        * IsCLp mu p (fun x => f x - Build_C (s1 x - t1 x) (s2 x - t2 x))
        * (clp_norm mu p (fun x => f x - Build_C (s1 x - t1 x) (s2 x - t2 x)) < eps))%type}}}}.
  Proof.
    pose proof (clp_parts_radius_pos p eps he) as hd.
    pose proof (simple_dense_lp mu p hp (fun x => Re (f x)) _ hd) as a.
    pose proof (simple_dense_lp mu p hp (fun x => Im (f x)) _ hd) as b.
    strip_truncations.
    destruct a as [s1 [t1 [[[[ss1 st1] ls1] lt1] n1]]].
    destruct b as [s2 [t2 [[[[ss2 st2] ls2] lt2] n2]]].
    apply tr. exists s1, t1, s2, t2.
    pose proof (islp_plus_pos mu p hp s1 (fun x => - t1 x)).
    pose proof (islp_plus_pos mu p hp s2 (fun x => - t2 x)).
    pose proof (islp_plus_pos mu p hp (fun x => Re (f x)) (fun x => - (s1 x - t1 x))).
    pose proof (islp_plus_pos mu p hp (fun x => Im (f x)) (fun x => - (s2 x - t2 x))).
    destruct (clp_near_of_parts mu p hp eps he f _ _ n1 n2) as [c n].
    exact (ss1, st1, ss2, st2, ls1, lt1, ls2, lt2, c, n).
  Qed.

End Simple.

(** * 2. Continuous functions *)

Section Continuous.

  Context `{HasTrChoice 0 nat}.

  Theorem continuous_dense_clp `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : R) (hp : 0 < p) (f : R -> C) `{!IsCLp lebesgue p f}
    (eps : R) (he : 0 < eps)
    : merely {g : R -> C &
        ((forall x, continuity_pt (fun y => Re (g y)) x)
        * (forall x, continuity_pt (fun y => Im (g y)) x)
        * {M : R & forall x, M ≤ Rabs x -> g x = 0}
        * IsCLp lebesgue p (fun x => f x - g x)
        * (clp_norm lebesgue p (fun x => f x - g x) < eps))%type}.
  Proof.
    pose proof (clp_parts_radius_pos p eps he) as hd.
    pose proof (continuous_dense_lp p hp (fun x => Re (f x)) _ hd) as a.
    pose proof (continuous_dense_lp p hp (fun x => Im (f x)) _ hd) as b.
    strip_truncations.
    destruct a as [u [[[cu [M1 zu]] lu] n1]].
    destruct b as [v [[[cv [M2 zv]] lv] n2]].
    apply tr. exists (fun x => Build_C (u x) (v x)).
    destruct (clp_near_of_parts lebesgue p hp eps he f u v n1 n2) as [c n].
    refine (cu, cv, (Rmax M1 M2; _), c, n).
    intros x hx. apply path_C; cbn.
    - exact (zu x (Rle_trans _ _ _ (Rmax_l M1 M2) hx)).
    - exact (zv x (Rle_trans _ _ _ (Rmax_r M1 M2) hx)).
  Qed.

End Continuous.
