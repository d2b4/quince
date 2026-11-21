(** A compact linear map between normed spaces is bounded
    ([isboundedlinear_compact]).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), 10.68 and its proof, p. 312. Axler argues from a
    bounded sequence whose images grow without bound; picking that
    sequence is a countable choice, taken here from dependent choice at
    [nat * E], with excluded middle for the contradiction and a
    surjective absolute value to rescale to the unit sphere
    ([BoundedLinear.bound_of_scaled]). Axler's operators act on one
    Hilbert space; here they go between two normed modules over a ring
    with an absolute value.

    Contents:
    1. A bound on the unit sphere
    2. The theorem

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import OrderedRing.
From Quince.Hierarchy Require Import DependentChoice.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Laws.
From Quince.Reals Require Import Archimedean.
From Quince.Reals Require Import Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import MetricLimit.
From Quince.Analysis Require Import MonotoneSubsequence.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import BoundedLinear.
From Quince.Functional Require Import CompactOperator.

Local Open Scope hierarchy_scope.

Section Bounded.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}.

  #[local] Instance open_bounded_F : Open F := open_metric (norm_dist nF).

  (** * 1. A bound on the unit sphere *)

  (** Unless some [k] bounds [T] on the unit sphere, there is a vector
      of norm [1] with image of norm above [k], for every [k]. *)
  Lemma sphere_unbounded_witness `{lem : ExcludedMiddle} `{ua : Univalence} (T : E -> F)
      (np : ~ merely {k : nat & forall v, nE v = 1 -> nF (T v) ≤ INR k}) (k : nat)
    : merely {v : E & prod (nE v = 1) (INR k < nF (T v))}.
  Proof.
    destruct (LEM (merely {v : E & prod (nE v = 1) (INR k < nF (T v))}) _) as [q | nq];
      [exact q |].
    apply Empty_rec, np. refine (tr (k; fun v hv => _)).
    destruct (ordered_field_trichotomy (nF (T v)) (INR k)) as [[l | e] | g].
    - exact (Rlt_le_incl _ _ l).
    - exact (Rle_rewrite_l e^ (Rle_refl _)).
    - elim (nq (tr (v; (hv, g)))).
  Qed.

  (** Axler's proof of 10.68: images of norm above [k] at a vector of
      norm [1], for every [k], leave no convergent subsequence. *)
  Lemma compact_sphere_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasDependentChoice (nat * E)} (T : E -> F) (cT : IsCompactOperator nE nF T)
    : merely {k : nat & forall v, nE v = 1 -> nF (T v) ≤ INR k}.
  Proof.
    destruct (LEM (merely {k : nat & forall v, nE v = 1 -> nF (T v) ≤ INR k}) _) as [p | np];
      [exact p |].
    pose proof (nat_choice_of_dependent_choice
                  (fun k v => Build_HProp (prod (nE v = 1) (INR k < nF (T v))))
                  (sphere_unbounded_witness T np)) as c.
    strip_truncations.
    pose proof (cT (fun k => (c k).1) (tr (1; fun k => Rle_rewrite_l (fst (c k).2)^ (Rle_refl 1))))
      as s.
    strip_truncations. destruct s as [phi [hphi [l hl]]].
    pose proof (fst (is_lim_sequence_metric_iff (norm_dist nF) _ l) hl 1 Rlt_0_1) as hN.
    pose proof (archimedes (nF l + 1)) as a.
    strip_truncations. destruct hN as [N hN], a as [m hm].
    pose (n := (N + m)%nat).
    pose proof (hN n (leq_add_r N m)) as h1.
    pose proof (snd (c (phi n)).2) as h2.
    pose proof (INR_le m (phi n) (leq_trans (leq_add_l m N) (increasing_index_ge phi hphi n)))
      as h3.
    pose proof (normed_triangle_inv abs nF (T (c (phi n)).1) l) as h4.
    pose proof (Rle_abs (nF (T (c (phi n)).1) - nF l)) as h5.
    rewrite (normed_minus_sym abs nF) in h4. unfold norm_dist in h1. linarith.
  Qed.

  (** * 2. The theorem *)

  (** Axler's 10.68. *)
  Theorem isboundedlinear_compact `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsAbsSurjective abs} `{HasDependentChoice (nat * E)} (T : E -> F)
      `{!IsModuleHom (R := K) T} (cT : IsCompactOperator nE nF T)
    : IsBoundedLinear (K := K) nE nF T.
  Proof.
    refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ _).
    refine (Trunc_functor (-1) _ (compact_sphere_bound T cT)). intros [k hk].
    pose proof (INR_nonneg k) as h0.
    refine (INR k / 1; (_, bound_of_scaled abs nE nF T 1 (INR k) Rlt_0_1 hk)). positivity.
  Qed.

End Bounded.
