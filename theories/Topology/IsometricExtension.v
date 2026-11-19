(** An isometry on a dense part of a metric space, into a complete metric space, extends to the
    whole space, as an isometry ([isometric_extension_map], [isometric_extension_at],
    [isometric_extension_iso]). The part is a map [i : D -> X] with a
    dense image, and the isometry a map [F : D -> Y] with [d (F a) (F b) = d (i a) (i b)].

    The value at [u] is the [y] with [F a] close to [y] whenever [i a] is close to [u]
    ([IsExtensionValue]). There is at most one such [y], so one exists as data once one exists
    merely: a sequence [i a_n → u] is chosen, [F a_n] is Cauchy, and its limit is [y].

    Original, following Axler, *Measure, Integration & Real Analysis* (Springer GTM 282, 2020;
    author's PDF dated 12 June 2026), Exercise 14 of section 6C, which extends a bounded linear
    map from a subspace to its closure, in the form his 11.86 uses.

    Contents:
    1. The value at a point
    2. The extension
    3. Examples

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Projective.
From Quince.Reals Require Import Axioms Derived Inequalities Dist Archimedean.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Metric MetricLimit RealMetric CompleteMetric.

Local Open Scope hierarchy_scope.

Section IsometricExtension.

  Context `{Funext} {D X Y : Type} (dX : X -> X -> R) (dY : Y -> Y -> R)
    `{!IsMetric dX} `{!IsMetric dY}
    (i : D -> X) (F : D -> Y) (iso : forall a b, dY (F a) (F b) = dX (i a) (i b)).

  (** * 1. The value at a point *)

  Definition IsExtensionValue (u : X) (y : Y) : Type
    := forall e : R, 0 < e -> merely {a : D & prod (dX u (i a) < e) (dY y (F a) < e)}.

  Local Lemma quarter_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (e : R) : e / 2 / 2 + e / 2 / 2 + (e / 2 / 2 + e / 2 / 2) = e.
  Proof. rewrite !Rhalf_sum. reflexivity. Qed.

  Local Lemma quarter_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (e : R) (p : 0 < e) : 0 < e / 2 / 2.
  Proof. exact (Rhalf_pos _ (Rhalf_pos e p)). Qed.

  (** Two near points of the part have near values. *)
  Local Lemma image_close `{ua : Univalence}
      (u : X) (a b : D) (e : R) (ha : dX u (i a) < e) (hb : dX u (i b) < e)
    : dY (F a) (F b) < e + e.
  Proof.
    rewrite iso.
    refine (Rle_lt_trans _ _ _ (dist_tri (i a) u (i b)) (Rplus_lt_compat _ _ _ _ _ hb)).
    exact (Rlt_rewrite_l (dist_sym u (i a)) ha).
  Qed.

  Lemma extension_value_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : X) (y z : Y) (hy : IsExtensionValue u y)
    (hz : IsExtensionValue u z)
    : y = z.
  Proof.
    apply (dist_eq_small dY). intros e p.
    pose proof (quarter_pos e p) as q.
    pose proof (hy _ q) as a. pose proof (hz _ q) as b.
    strip_truncations. destruct a as [a [a1 a2]], b as [b [b1 b2]].
    pose proof (image_close u a b _ a1 b1) as c.
    pose proof (dist_tri y (F a) z) as t1.
    pose proof (dist_tri (F a) (F b) z) as t2.
    pose proof (dist_sym z (F b)) as s.
    rewrite <- (quarter_sum e). linarith.
  Qed.

  Global Instance ishprop_extension_value `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : X) : IsHProp {y : Y & IsExtensionValue u y}.
  Proof.
    apply hprop_allpath. intros [y hy] [z hz].
    apply path_sigma_hprop. exact (extension_value_unique u y z hy hz).
  Qed.

  Context (dense : forall (u : X) (e : R), 0 < e -> merely {a : D & dX u (i a) < e}).

  (** Choice picks points, not elements of [D], which need not be a set. *)
  Local Definition near_point `{lem : ExcludedMiddle} `{ua : Univalence} (u : X) (n : nat) : Type
    := {p : prod X Y & merely {a : D & prod (prod (fst p = i a) (snd p = F a))
                                      (dX u (i a) < / INR (S n))}}.

  Local Lemma near_point_merely `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : X) (n : nat) : merely (near_point u n).
  Proof.
    pose proof (dense u _ (Rinv_pos _ (INR_S_pos n))) as k.
    strip_truncations. destruct k as [a h].
    exact (tr ((i a, F a); tr (a; (idpath, idpath, h)))).
  Qed.

  Local Lemma near_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : X) (p : forall n, near_point u n)
    : IsCauchy dY (fun n => snd (p n).1).
  Proof.
    intros e he.
    pose proof (Rinv_INR_lt (e / 2) (Rhalf_pos e he)) as k.
    strip_truncations. destruct k as [N k].
    refine (tr (N; fun m n hm hn => _)).
    pose proof (p m).2 as a. pose proof (p n).2 as b. cbn beta in a, b.
    strip_truncations. destruct a as [a [[_ a2] a3]], b as [b [[_ b2] b3]].
    rewrite a2, b2, <- (Rhalf_sum e).
    pose proof (Rlt_trans _ _ _ a3 (k m hm)) as a4.
    pose proof (Rlt_trans _ _ _ b3 (k n hn)) as b4.
    exact (image_close u a b _ a4 b4).
  Qed.

  Lemma extension_value_merely `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} `{!IsComplete dY} (u : X)
    : merely {y : Y & IsExtensionValue u y}.
  Proof.
    pose proof (ishset_metric dX) as sx.
    pose proof (ishset_metric dY) as sy.
    pose proof (hasochoice (near_point u) _ (near_point_merely u)) as c.
    strip_truncations.
    pose proof (complete dY _ (near_cauchy u c)) as l.
    strip_truncations. destruct l as [y l].
    refine (tr (y; fun e he => _)).
    pose proof (fst (is_lim_sequence_metric_iff dY _ y) l e he) as a.
    pose proof (Rinv_INR_lt e he) as b.
    strip_truncations. destruct a as [N a], b as [M b].
    pose (n := nat_max N M).
    pose proof (c n).2 as q. cbn beta in q.
    strip_truncations. destruct q as [q [[_ q2] q3]].
    refine (tr (q; (Rlt_trans _ _ _ q3 (b n (leq_nat_max_r N M)), _))).
    exact (Rlt_rewrite_l (ap (dY y) q2) (a n (leq_nat_max_l N M))).
  Qed.

  (** * 2. The extension *)

  Context `{HasTrChoice 0 nat} `{!IsComplete dY}.

  Definition isometric_extension_map `{lem : ExcludedMiddle} `{ua : Univalence} (u : X) : Y
    := (Trunc_rec idmap (extension_value_merely u)).1.

  Local Lemma extension_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : X) : IsExtensionValue u (isometric_extension_map u).
  Proof. exact (Trunc_rec idmap (extension_value_merely u)).2. Qed.

  Local Lemma value_of_part (a : D) : IsExtensionValue (i a) (F a).
  Proof.
    intros e p. refine (tr (a; (_, _))).
    - exact (Rlt_rewrite_l (dist_self _)^ p).
    - exact (Rlt_rewrite_l (dist_self _)^ p).
  Qed.

  Theorem isometric_extension_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : D) : isometric_extension_map (i a) = F a.
  Proof. exact (extension_value_unique _ _ _ (extension_spec _) (value_of_part a)). Qed.

  Theorem isometric_extension_iso `{lem : ExcludedMiddle} `{ua : Univalence} (u v : X)
    : dY (isometric_extension_map u) (isometric_extension_map v) = dX u v.
  Proof.
    apply (dist_eq_small Rdist). intros e p.
    pose proof (quarter_pos e p) as q.
    pose proof (extension_spec u _ q) as a. pose proof (extension_spec v _ q) as b.
    strip_truncations. destruct a as [a [a1 a2]], b as [b [b1 b2]].
    pose proof (dist_tri (isometric_extension_map u) (F a) (isometric_extension_map v)) as t1.
    pose proof (dist_tri (F a) (F b) (isometric_extension_map v)) as t2.
    pose proof (dist_tri (F a) (isometric_extension_map u) (F b)) as t3.
    pose proof (dist_tri (isometric_extension_map u) (isometric_extension_map v) (F b)) as t4.
    pose proof (dist_tri (i a) u (i b)) as t5.
    pose proof (dist_tri u v (i b)) as t6.
    pose proof (dist_tri u (i a) v) as t7.
    pose proof (dist_tri (i a) (i b) v) as t8.
    pose proof (dist_sym (isometric_extension_map v) (F b)) as s1.
    pose proof (dist_sym (F a) (isometric_extension_map u)) as s2.
    pose proof (dist_sym u (i a)) as s3.
    pose proof (dist_sym v (i b)) as s4.
    pose proof (iso a b) as s5.
    pose proof (quarter_sum e) as s6.
    refine (Rdist_lt_of_bounds _ _ _ _ _); linarith.
  Qed.

  (** * 3. Examples *)

  Example isextensionvalue_at (u : X) (y : Y)
    : IsExtensionValue u y
      = forall e : R, 0 < e -> merely {a : D & prod (dX u (i a) < e) (dY y (F a) < e)}
    := idpath.

  Example near_point_at `{lem : ExcludedMiddle} `{ua : Univalence} (u : X) (n : nat)
    : near_point u n
      = {p : prod X Y & merely {a : D & prod (prod (fst p = i a) (snd p = F a))
                                      (dX u (i a) < / INR (S n))}}
    := idpath.

End IsometricExtension.

(** The extension of the identity is the identity. *)
Example isometric_extension_id `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}
  `{HasTrChoice 0 nat} `{!IsComplete d} (u : X)
  : isometric_extension_map d d idmap idmap (fun _ _ => idpath)
      (fun v e p => tr (v; Rlt_rewrite_l (dist_self _)^ p)) u = u
  := isometric_extension_at d d idmap idmap (fun _ _ => idpath) _ u.
