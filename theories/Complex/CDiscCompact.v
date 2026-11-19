(** A closed disc in [C] is compact: a cover of it by balls has a finite subcover
    ([Cdisc_cover]).

    Original. [C] is read through [R * R] with the max metric, a closed disc is the
    meet of a product of intervals with a closed subset, and
    Topology/CompactProduct and Topology/CompactInterval give compactness.

    Layer: Complex/ (above Analysis/ and Topology/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations HPropLattice Subsets
  CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle MinMax Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Complex ComplexModulus.
From Quince.Topology Require Import Space Metric RealMetric Compact CompactInterval
  ProductTopology CompactProduct.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Definition C_of_pair (p : R * R) : C := Build_C (fst p) (snd p).

Example C_of_pair_at (x y : R) : C_of_pair (x, y) = Build_C x y := idpath.

(** The modulus is at most twice the max metric. *)
Lemma Cmod_pair_le `{lem : ExcludedMiddle} `{ua : Univalence} (p q : R * R)
  : Cmod (C_of_pair p - C_of_pair q) ≤ 2 * max_dist Rdist Rdist p q.
Proof.
  pose proof (Cmod_le_parts (C_of_pair p - C_of_pair q)) as P.
  pose proof (Rmax_l (Rdist (fst p) (fst q)) (Rdist (snd p) (snd q))) as M1.
  pose proof (Rmax_r (Rdist (fst p) (fst q)) (Rdist (snd p) (snd q))) as M2.
  change (Rabs (Re (C_of_pair p - C_of_pair q))) with (Rdist (fst p) (fst q)) in P.
  change (Rabs (Im (C_of_pair p - C_of_pair q))) with (Rdist (snd p) (snd q)) in P.
  unfold max_dist. linarith.
Qed.

Section DiscCompact.

  #[local] Existing Instance open_R.
  #[local] Instance open_RR `{lem : ExcludedMiddle} `{ua : Univalence}
      : Open (R * R) := open_metric (max_dist Rdist Rdist).
  #[local] Existing Instance ismetric_max_dist.

  (** A point [q] whose max distance from [p] is below half of [e] moves the modulus
      by less than [e]. *)
  Lemma pair_move `{lem : ExcludedMiddle} `{ua : Univalence} (p q : R * R) (a : C) (e : R)
    (h : max_dist Rdist Rdist p q < e / 2)
    : (Cmod (C_of_pair q - a) < Cmod (C_of_pair p - a) + e)
      * (Cmod (C_of_pair p - a) < Cmod (C_of_pair q - a) + e).
  Proof.
    pose proof (Rhalf_sum e) as hs.
    pose proof (Cmod_pair_le p q) as Lpq.
    pose proof (Cmod_triang_inv (C_of_pair p - a) (C_of_pair q - a)) as T1.
    pose proof (Cmod_triang_inv (C_of_pair q - a) (C_of_pair p - a)) as T2.
    assert (e1 : C_of_pair p - a - (C_of_pair q - a) = C_of_pair p - C_of_pair q) by cring_paths.
    assert (e2 : Cmod (C_of_pair q - a - (C_of_pair p - a)) = Cmod (C_of_pair p - C_of_pair q)).
    { assert (e3 : C_of_pair q - a - (C_of_pair p - a) = - (C_of_pair p - C_of_pair q))
        by cring_paths.
      rewrite e3. exact (Cmod_neg _). }
    rewrite e1 in T1. rewrite e2 in T2.
    split; linarith.
  Qed.

  Lemma open_pair_ball `{lem : ExcludedMiddle} `{ua : Univalence} (a : C) (e : R)
    : is_open (fun p : R * R => Build_HProp (Cmod (C_of_pair p - a) < e)).
  Proof.
    apply (snd (open_metric_iff _ _)). intros p hp.
    assert (pd : 0 < e - Cmod (C_of_pair p - a)) by (cbn in hp; linarith).
    refine (tr ((e - Cmod (C_of_pair p - a)) / 2; (Rhalf_pos _ pd, fun q hq => _))).
    pose proof (fst (pair_move p q a _ hq)) as M. cbn. linarith.
  Qed.

  Lemma closed_pair_disc `{lem : ExcludedMiddle} `{ua : Univalence} `{H : Funext} (c : C) (r : R)
    : closed (fun p : R * R => Build_HProp (Cmod (C_of_pair p - c) ≤ r)).
  Proof.
    apply (snd (open_metric_iff _ _)). intros p hp.
    destruct (Rle_lt_dec (Cmod (C_of_pair p - c)) r) as [l | l].
    - destruct (hp l).
    - assert (pd : 0 < Cmod (C_of_pair p - c) - r) by linarith.
      refine (tr ((Cmod (C_of_pair p - c) - r) / 2; (Rhalf_pos _ pd, fun q hq l2 => _))).
      pose proof (snd (pair_move p q c _ hq)) as M. cbn in l2.
      assert (Q : Cmod (C_of_pair p - c) < Cmod (C_of_pair p - c)) by linarith.
      exact (Rlt_irrefl _ Q).
  Qed.

  (** A cover of a closed disc by balls has a finite subcover. *)
  Theorem Cdisc_cover `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (c : C) (r : R) (I : Type) (cen : I -> C) (rad : I -> R)
    (cov : forall z, Cmod (z - c) ≤ r -> merely {i : I & Cmod (z - cen i) < rad i})
    : merely {l : list I & forall z, Cmod (z - c) ≤ r
                           -> merely {i : I & (InList i l * (Cmod (z - cen i) < rad i))%type}}.
  Proof.
    pose proof (compact_meet_closed _ _
                  (compact_prod Rdist Rdist _ _
                     (compact_interval (Re c - r) (Re c + r))
                     (compact_interval (Im c - r) (Im c + r)))
                  (closed_pair_disc c r)) as K.
    pose proof (K I (fun i p => Build_HProp (Cmod (C_of_pair p - cen i) < rad i))
                  (fun i => open_pair_ball (cen i) (rad i))
                  (fun p hp => cov (C_of_pair p) (snd hp))) as S.
    strip_truncations. destruct S as [l hl].
    refine (tr (l; fun z hz => _)).
    assert (ez : C_of_pair (Re z, Im z) = z) by (destruct z; reflexivity).
    pose proof (Rle_trans _ _ _ (Rabs_Re_le (z - c)) hz) as R1.
    pose proof (Rle_trans _ _ _ (Rabs_Im_le (z - c)) hz) as R2.
    pose proof (Rle_abs (Re z - Re c)) as A1. pose proof (Rabs_opp_le (Re z - Re c)) as A2.
    pose proof (Rle_abs (Im z - Im c)) as A3. pose proof (Rabs_opp_le (Im z - Im c)) as A4.
    change (Rabs (Re (z - c))) with (Rabs (Re z - Re c)) in R1.
    change (Rabs (Im (z - c))) with (Rabs (Im z - Im c)) in R2.
    assert (hp : prod_subset (closed_interval (Re c - r) (Re c + r))
                   (closed_interval (Im c - r) (Im c + r)) (Re z, Im z)).
    { refine ((_, _), (_, _)); cbn; linarith. }
    pose proof (hl (Re z, Im z) (hp, transport (fun w => Cmod (w - c) ≤ r) ez^ hz)) as W.
    strip_truncations. destruct W as [i [ii hi]].
    refine (tr (i; (ii, _))). cbn in hi. rewrite ez in hi. exact hi.
  Qed.

End DiscCompact.
