(** The first normed spaces. The absolute value of [R] and the modulus
    of [C] are absolute values ([IsAbsValue]). [R] with [Rabs] is a real
    Banach space. Every real inner product space is normed by
    [inner_norm], with [norm_dist] the distance [inner_dist], so section
    12's Hilbert spaces, [R]ⁿ with [dot] and [L²] among them, are
    Banach spaces. [C] with [Cmod] is a Banach space over [R], through
    [scalar_R_C], and over itself, through [scalar_self].

    Original; Axler, *Measure, Integration & Real Analysis*, Springer
    GTM 282 (2020), author's PDF dated 12 June 2026, 6.33 and 6.37, for
    the statements.

    Contents:
    1. Absolute values
    2. The reals
    3. Inner product spaces
    4. The complex numbers, over the reals and over themselves
    5. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Analysis Require Import Complex ComplexModulus ComplexCauchy.
From Quince.Topology Require Import MetricLimit CompleteMetric InnerNorm Hilbert.
From Quince.Functional Require Import Normed.

Local Open Scope hierarchy_scope.

(** * 1. Absolute values *)

Global Instance isabsvalue_Rabs `{lem : ExcludedMiddle} `{ua : Univalence} : IsAbsValue Rabs.
Proof.
  split.
  - exact Rabs_pos.
  - exact Rabs_R0.
  - exact Rabs_eq_0.
  - exact Rabs_mult.
  - exact Rabs_triang.
Qed.

Global Instance isabsvalue_Cmod `{lem : ExcludedMiddle} `{ua : Univalence} : IsAbsValue Cmod.
Proof.
  split.
  - exact Cmod_nonneg.
  - exact Cmod_0.
  - exact Cmod_zero_eq.
  - exact Cmod_mult.
  - exact Cmod_triangle.
Qed.

Global Instance isabssurjective_Rabs `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsAbsSurjective Rabs
  := fun t ht => tr (t; Rabs_pos_eq t (Rlt_le_incl _ _ ht)).

Global Instance isabssurjective_Cmod `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsAbsSurjective Cmod
  := fun t ht => tr (C_of_R t; Cmod_C_of_R t @ Rabs_pos_eq t (Rlt_le_incl _ _ ht)).

(** * 2. The reals *)

Global Instance isnormed_Rabs `{lem : ExcludedMiddle} `{ua : Univalence} : IsNormed R Rabs.
Proof.
  split.
  - exact isleftmodule_self.
  - exact Rabs_pos.
  - exact Rabs_eq_0.
  - exact Rabs_mult.
  - exact Rabs_triang.
Qed.

Global Instance isbanach_Rabs `{lem : ExcludedMiddle} `{ua : Univalence} : IsBanach R Rabs.
Proof. split; [exact _ | exact iscomplete_R]. Qed.

(** * 3. Inner product spaces *)

Section Inner.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R).

  Global Instance isnormed_inner `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsInnerProduct V ip} : IsNormed V (inner_norm ip).
  Proof.
    split.
    - exact inner_module.
    - exact (inner_norm_nonneg ip).
    - exact (inner_norm_zero_eq ip).
    - exact (inner_norm_scalar ip).
    - exact (inner_norm_triangle ip).
  Qed.

  Example norm_dist_inner `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : V) : norm_dist (inner_norm ip) u v = inner_dist ip u v := idpath.

  Global Instance isbanach_hilbert `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsHilbert V ip} : IsBanach V (inner_norm ip).
  Proof. split; [exact _ | exact hilbert_complete]. Qed.

End Inner.

(** * 4. The complex numbers, over the reals and over themselves *)

Global Instance scalar_R_C : Scalar R C := fun r z => C_of_R r * z.

Global Instance isleftmodule_R_C `{lem : ExcludedMiddle} `{ua : Univalence} : IsLeftModule R C.
Proof.
  split.
  - exact _.
  - intros r s z. unfold scalar, scalar_R_C. rewrite C_of_R_plus.
    exact (ring_distr_r _ _ _).
  - intros r z w. exact (ring_distr_l _ _ _).
  - intros r s z. unfold scalar, scalar_R_C. rewrite C_of_R_mult.
    exact (sg_assoc (op := mult) _ _ _)^.
  - intro z. exact (monoid_unit_l (op := mult) z).
Qed.

Global Instance isnormed_C `{lem : ExcludedMiddle} `{ua : Univalence} : IsNormed C Cmod.
Proof.
  split.
  - exact _.
  - exact Cmod_nonneg.
  - exact Cmod_zero_eq.
  - intros c z. refine (Cmod_mult _ _ @ ap (fun x => x * Cmod z) (Cmod_C_of_R c)).
  - exact Cmod_triangle.
Qed.

Global Instance isnormedmodule_C_self `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsNormedModule (K := C) C Cmod Cmod.
Proof.
  split.
  - exact isleftmodule_self.
  - exact Cmod_nonneg.
  - exact Cmod_zero_eq.
  - exact Cmod_mult.
  - exact Cmod_triangle.
Qed.

(** The Cauchy condition of [norm_dist Cmod] is [C_Cauchy_crit], and [C_cv] measures the distance
    in the other order. *)
Global Instance iscomplete_Cmod `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsComplete (norm_dist Cmod).
Proof.
  intros u c. destruct (C_complete u c) as [l h]. refine (tr (l; _)).
  apply (snd (is_lim_sequence_metric_iff (norm_dist Cmod) u l)).
  intros e p. refine (Trunc_functor (-1) _ (h e p)). intros [N hN].
  exists N. intros n hn.
  exact (Rlt_rewrite_l (normed_minus_sym (K := R) Rabs Cmod _ _) (hN n hn)).
Qed.

Global Instance isbanach_C `{lem : ExcludedMiddle} `{ua : Univalence} : IsBanach C Cmod.
Proof. split; exact _. Qed.

Global Instance isbanachmodule_C_self `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsBanachModule (K := C) C Cmod Cmod.
Proof. split; exact _. Qed.

(** * 5. Examples *)

Example scalar_R_C_at (r : R) (z : C) : scalar r z = C_of_R r * z := idpath.

Example norm_dist_C_i `{lem : ExcludedMiddle} `{ua : Univalence} : norm_dist Cmod Ci 0 = 1.
Proof.
  refine (ap Cmod (path_C _ Ci _ _) @ _).
  - cbn. cring_paths.
  - cbn. cring_paths.
  - exact Cmod_Ci.
Qed.

(** [Rabs] takes the value [2]. *)
Example absval_surjective_two `{lem : ExcludedMiddle} `{ua : Univalence}
    : merely {c : R & Rabs c = 2} := absval_surjective 2 Rlt_0_2.
