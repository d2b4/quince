(** A subset [K] of a metric space [(X, d)] is a metric space as the
    subtype [{x : X & K x}], with [d] read on the first components
    ([sub_dist]); when [K] is compact in [X], the whole subtype is
    compact in its own metric topology ([compact_subspace]). An open
    cover of the subtype is pulled back to [X]: each member [U i] gives
    the union [V i] of the balls of [X] about points of [K] whose trace
    on [K] lies in [U i]. These are open in [X] and cover [K], a finite
    subcover of [K] gives finitely many [U i] covering the subtype.

    Original. The subspace metric is the restriction of the metric, as
    in Lebl, *Basic Analysis I*, version 6.3, Proposition 7.1.10 and
    Definition 7.1.11, p. 261; the subspace topology is Proposition
    7.2.11, p. 267, and that a compact set is compact in its own subspace
    metric is said in the text of section 7.4, p. 282. Nothing is
    copied.

    Contents:
    1. The subspace metric
    2. Compactness

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Metric Compact.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The subspace metric *)

Section Subspace.

  Context {X : Type} (d : X -> X -> R) `{!IsMetric d} (K : X -> HProp).

  Definition sub_dist (p q : {x : X & K x}) : R := d p.1 q.1.

  Example sub_dist_at (x y : X) (hx : K x) (hy : K y) : sub_dist (x; hx) (y; hy) = d x y
    := idpath.

  Global Instance ismetric_sub_dist : IsMetric sub_dist.
  Proof.
    constructor.
    - intro p. exact (dist_self p.1).
    - intros p q e. exact (path_sigma_hprop p q (dist_eq p.1 q.1 e)).
    - intros p q. exact (dist_sym p.1 q.1).
    - intros p q r. exact (dist_tri p.1 q.1 r.1).
  Qed.

  (** * 2. Compactness *)

  Theorem compact_subspace (cK : @IsCompact X (open_metric d) K)
    : @IsCompact {x : X & K x} (open_metric sub_dist) ⊤.
  Proof.
    intros I U hU hcov.
    pose proof (fun i => transport idmap (open_metric_at sub_dist (U i)) (hU i)) as hU'.
    (* The balls of [X] about points of [K] whose trace lies in [U i]. *)
    set (V := fun i (y : X) => Build_HProp (merely {j : {x : X & K x} * R &
                prod (d (fst j).1 y < snd j) (subset (balls sub_dist j) (U i))})).
    assert (hV : forall i, @is_open X (open_metric d) (V i)).
    { intro i. refine (transport idmap (open_metric_at d (V i))^ _).
      intros y hy. strip_truncations. destruct hy as [[p r] [hpy hsub]]. cbn in hpy, hsub.
      apply tr. exists (y, r - d p.1 y). split.
      - cbn. rewrite (dist_self y). linarith.
      - intros z hz. cbn in hz. apply tr. exists (p, r). split; [|exact hsub].
        cbn. pose proof (dist_tri p.1 y z). linarith. }
    assert (hcovV : covers V K).
    { intros y hy. pose proof (hcov (y; hy) tt) as hi. strip_truncations.
      destruct hi as [i hi]. pose proof (hU' i (y; hy) hi) as hj. strip_truncations.
      destruct hj as [j [hj hsub]]. exact (tr (i; tr (j; (hj, hsub)))). }
    pose proof (cK I V hV hcovV) as hl. strip_truncations. destruct hl as [l hl].
    apply tr. exists l. intros q _.
    pose proof (hl q.1 q.2) as hi. strip_truncations. destruct hi as [i [hin hi]].
    strip_truncations. destruct hi as [j [hj hsub]].
    exact (tr (i; (hin, hsub q hj))).
  Qed.

End Subspace.

End Classical.
