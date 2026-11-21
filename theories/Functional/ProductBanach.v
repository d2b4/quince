(** The max-norm product of two Banach spaces is a Banach space
    ([isbanach_prod]). A Cauchy sequence in [E * F] has Cauchy components,
    since each component's norm is at most the max norm; the pair of their
    limits is its limit. The implicit function theorem
    (Differential/ImplicitFunction) applies the inverse function theorem
    on [E * F].

    The results take [ExcludedMiddle] but no choice.

    Original; step 7 of the mean value hint in docs/hints/23-calculus.md.

    Contents:
    1. Completeness of the product
    2. Example

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived MinMax Abs.
From Quince.Algebra Require Import Module ProductRing ProductModule.
From Quince.Topology Require Import Metric MetricLimit CompleteMetric.
From Quince.Functional Require Import Normed NormedInstances ProductNorm.

Local Open Scope hierarchy_scope.

(** * 1. Completeness of the product *)

Section ProductBanach.

  (** Searched without [Rabs], this instance does not terminate: the scalar
      ring of [ismetric_norm_dist] is left open. *)
  #[local] Instance ismetric_prod_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      {E F : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} `{H3 : Plus F}
      `{H4 : Zero F} `{H5 : Neg F} `{H6 : Scalar R F} (nE : E -> R) (nF : F -> R)
      `{IsBanach0 : !IsBanach E nE} `{IsBanach1 : !IsBanach F nF}
      : IsMetric (norm_dist (prod_norm nE nF))
    := ismetric_norm_dist Rabs (prod_norm nE nF).

  Lemma iscauchy_fst `{lem : ExcludedMiddle} `{ua : Univalence}
      {E F : Type} `{H : !Plus E} {H1 : Neg E} `{H3 : !Plus F} {H5 : Neg F} (nE : E -> R)
      (nF : F -> R) (u : nat -> E * F) (c : IsCauchy (norm_dist (prod_norm nE nF)) u)
    : IsCauchy (norm_dist nE) (fun n => fst (u n)).
  Proof.
    intros e pe. refine (Trunc_functor (-1) _ (c e pe)). intros [N h].
    exact (N; fun m n hm hn => Rle_lt_trans _ _ _ (Rmax_l _ _) (h m n hm hn)).
  Qed.

  Lemma iscauchy_snd `{lem : ExcludedMiddle} `{ua : Univalence}
      {E F : Type} `{H : !Plus E} {H1 : Neg E} `{H3 : !Plus F} {H5 : Neg F} (nE : E -> R)
      (nF : F -> R) (u : nat -> E * F) (c : IsCauchy (norm_dist (prod_norm nE nF)) u)
    : IsCauchy (norm_dist nF) (fun n => snd (u n)).
  Proof.
    intros e pe. refine (Trunc_functor (-1) _ (c e pe)). intros [N h].
    exact (N; fun m n hm hn => Rle_lt_trans _ _ _ (Rmax_r _ _) (h m n hm hn)).
  Qed.

  Global Instance iscomplete_prod `{lem : ExcludedMiddle} `{ua : Univalence}
      {E F : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} `{H3 : Plus F}
      `{H4 : Zero F} `{H5 : Neg F} `{H6 : Scalar R F} (nE : E -> R) (nF : F -> R)
      `{IsBanach0 : !IsBanach E nE} `{IsBanach1 : !IsBanach F nF}
      : IsComplete (norm_dist (prod_norm nE nF)).
  Proof.
    intros u c.
    pose proof (banach_complete (fun n => fst (u n)) (iscauchy_fst nE nF u c)) as a.
    pose proof (banach_complete (fun n => snd (u n)) (iscauchy_snd nE nF u c)) as b.
    strip_truncations. destruct a as [y ly], b as [z lz]. refine (tr ((y, z); _)).
    apply (snd (is_lim_sequence_metric_iff (norm_dist (prod_norm nE nF)) u (y, z))). intros e pe.
    pose proof (fst (is_lim_sequence_metric_iff (norm_dist nE) (IsMetric0 := ismetric_norm_dist Rabs nE) _ y) ly e pe) as hy.
    pose proof (fst (is_lim_sequence_metric_iff (norm_dist nF) (IsMetric0 := ismetric_norm_dist Rabs nF) _ z) lz e pe) as hz.
    strip_truncations. destruct hy as [N hy], hz as [M hz].
    refine (tr (nat_max N M; fun n hn => Rmax_lub_lt _ _ _ _ _)).
    - exact (hy n (leq_trans (leq_nat_max_l N M) hn)).
    - exact (hz n (leq_trans (leq_nat_max_r N M) hn)).
  Qed.

  Global Instance isbanach_prod `{lem : ExcludedMiddle} `{ua : Univalence}
      {E F : Type} `{H : Plus E} `{H0 : Zero E} `{H1 : Neg E} `{H2 : Scalar R E} `{H3 : Plus F}
      `{H4 : Zero F} `{H5 : Neg F} `{H6 : Scalar R F} (nE : E -> R) (nF : F -> R)
      `{IsBanach0 : !IsBanach E nE} `{IsBanach1 : !IsBanach F nF}
      : IsBanach (E * F) (prod_norm nE nF)
    := {| banach_normed := isnormedmodule_prod Rabs nE nF ; banach_complete := iscomplete_prod nE nF |}.

End ProductBanach.

(** * 2. Example *)

Example norm_dist_prod_pair `{lem : ExcludedMiddle} `{ua : Univalence}
    {E F : Type} `{Plus E, Neg E} `{Plus F, Neg F} (nE : E -> R)
  (nF : F -> R) (u u' : E) (v v' : F)
  : norm_dist (prod_norm nE nF) (u, v) (u', v') = Rmax (nE (u - u')) (nF (v - v'))
  := idpath.
