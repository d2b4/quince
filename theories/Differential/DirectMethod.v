(** The direct method of the calculus of variations in a separable
    Hilbert space: a weakly lower semicontinuous, coercive functional
    [J] has a minimiser. A sequence in a sublevel set [{J ≤ t}] is
    bounded, by coercivity, so a subsequence converges weakly
    ([weak_compact]), and [J] at the limit is at most the values along
    it, up to any [eps] ([sublevel_cluster]). This gives first a lower
    bound for [J] ([coercive_bounded_below]): otherwise points with
    [J < -n] below a fixed value would have a weak limit at which [J]
    is below every [-n]. Then [J] has an infimum ([fun_inf]); a
    minimising sequence, chosen by countable choice, has a weak limit at
    which [J] is at most the infimum ([direct_method]).

    Original, following T. Schmidt, "Calculus of Variations", lecture
    notes, Universität Hamburg, version of 2020-03-09, section 2.1,
    pp. 15–16, the abstract existence theorem, sequential statement
    (II), and Garguichevich, Gariboldi, Marangunic and Pallara, "Direct
    Methods in the Calculus of Variations", MAT Serie A 13 (2006),
    section 1, p. 6: Definition 1.3 (sequential lower semicontinuity),
    Definition 1.5 (coercive) and Theorem 1.6 (Weierstrass–Fréchet),
    whose proof remarks that the infimum is then finite. Here the
    topology is the weak one, [J] is real-valued where Schmidt's [F] takes
    values in the extended reals and Garguichevich's in [(-∞, +∞]], and
    coercive means bounded sublevel sets, Schmidt's coercivity by his
    remark on p. 29, which weak compactness makes relatively weakly
    sequentially compact (Schmidt, section 2.3, p. 30). Under
    [ExcludedMiddle] and [HasTrChoice 0 nat], so the minimiser is
    [merely] given.

    Contents:
    1. Weak lower semicontinuity and coercivity
    2. Sublevel sequences
    3. A lower bound
    4. The minimiser

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Projective CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Analysis Require Import MonotoneSubsequence.
From Quince.Topology Require Import InnerNorm Hilbert CompleteMetric ClosedLimit DistSet
  Dense.
From Quince.Differential Require Import WeakLimit WeakCompact.

Local Open Scope hierarchy_scope.

(** * 1. Weak lower semicontinuity and coercivity *)

Section Definitions.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    (J : V -> R).

  (** Along a weakly convergent sequence, [J] is eventually above its
      value at the limit, up to any [eps]: [J x ≤ liminf J (u n)]. *)
  Definition IsWeaklyLSC `{lem : ExcludedMiddle} `{ua : Univalence} : Type
    := forall (u : nat -> V) (x : V), weak_lim ip u x
       -> forall eps : R, 0 < eps
       -> merely {N : nat & forall n, (N <= n)%nat -> J x - eps ≤ J (u n)}.

  (** Every sublevel set [{J ≤ M}] is bounded. *)
  Definition IsCoerciveFunctional `{lem : ExcludedMiddle} `{ua : Univalence} : Type
    := forall M : R, merely {r : R & forall x, J x ≤ M -> inner_norm ip x ≤ r}.

End Definitions.

(** A constant functional is weakly lower semicontinuous. *)
Example isweaklylsc_const `{lem : ExcludedMiddle} `{ua : Univalence}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V}
  (ip : V -> V -> R) (c : R) : IsWeaklyLSC ip (fun _ => c).
Proof.
  intros u x _ eps heps. apply tr. exists 0%nat. intros n _. linarith.
Qed.

(** The norm is coercive. *)
Example iscoercivefunctional_norm `{lem : ExcludedMiddle} `{ua : Univalence}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V}
  (ip : V -> V -> R) : IsCoerciveFunctional ip (inner_norm ip).
Proof. intro M. exact (tr (M; fun x hx => hx)). Qed.

Section DirectMethod.

  (** * 2. Sublevel sequences *)

  (** A sequence in a sublevel set has a subsequence and a point at
      which [J] is at most the values along it, up to any [eps]. *)
  Lemma sublevel_cluster `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (e : nat -> V) (he : IsDenseSeq (inner_dist ip) e) (J : V -> R) (hl : IsWeaklyLSC ip J)
      (hc : IsCoerciveFunctional ip J) (u : nat -> V) (t : R) (hu : forall n, J (u n) ≤ t)
    : merely {φ : nat -> nat & (increasing_index φ
        * {x : V & forall eps : R, 0 < eps
             -> merely {N : nat & forall j, (N <= j)%nat -> J x - eps ≤ J (u (φ j))}})%type}.
  Proof.
    pose proof (hc t) as hr; strip_truncations; destruct hr as [r hr].
    destruct (weak_compact ip e he u r (fun n => hr _ (hu n))) as [φ [hφ [x hx]]].
    exact (tr (φ; (hφ, (x; hl _ x hx)))).
  Qed.

  (** * 3. A lower bound *)

  (** Otherwise, for each [n] some [x] has [J x ≤ J x₀] and [J x < -n]
      (by excluded middle); countable choice makes them a sequence, in
      the sublevel set of [J x₀], and at a cluster point [x],
      [J x - 1 ≤ J (u (φ j)) < -j] for all large [j]. *)
  Lemma coercive_bounded_below `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (e : nat -> V) (he : IsDenseSeq (inner_dist ip) e) (J : V -> R) (hl : IsWeaklyLSC ip J)
      (hc : IsCoerciveFunctional ip J) (x0 : V) : merely {m : R & forall x, m ≤ J x}.
  Proof.
    destruct (LEM (merely {m : R & forall x, m ≤ J x}) _) as [p | np]; [exact p|].
    assert (low : forall n : nat, merely {x : V & ((J x ≤ J x0) * (J x < - INR n))%type}).
    { intro n.
      destruct (LEM (merely {x : V & ((J x ≤ J x0) * (J x < - INR n))%type}) _)
        as [q | nq]; [exact q|].
      apply Empty_rec, np, tr. exists (- Rabs (J x0) - INR n). intro x.
      pose proof (Rle_abs (- J x0)) as ha; rewrite Rabs_Ropp in ha.
      pose proof (INR_nonneg n). pose proof (Rabs_pos (J x0)).
      destruct (Rle_lt_dec (J x) (J x0)) as [a | a]; [|linarith].
      destruct (Rle_lt_dec (- INR n) (J x)) as [b | b]; [linarith|].
      exact (Empty_rec (nq (tr (x; (a, b))))). }
    pose (B := fun n : nat => {x : V & ((J x ≤ J x0) * (J x < - INR n))%type}).
    pose proof (ishset_metric (inner_dist ip)).
    assert (hB : forall n, IsHSet (B n)) by (intro n; exact _).
    pose proof (hasochoice B hB low) as f; strip_truncations.
    pose proof (sublevel_cluster ip e he J hl hc (fun n => (f n).1) (J x0) (fun n => fst (f n).2)) as c.
    strip_truncations. destruct c as [φ [hφ [x hx]]].
    pose proof (hx 1 Rlt_0_1) as hN; strip_truncations; destruct hN as [N hN].
    pose proof (archimedes (1 - J x)) as hk; strip_truncations; destruct hk as [k hk].
    apply Empty_rec.
    pose proof (hN (N + k)%nat (leq_add_r _ _)) as h1.
    pose proof (snd (f (φ (N + k)%nat)).2) as h2.
    pose proof (INR_le _ _ (leq_trans (leq_add_l k N)
                              (increasing_index_ge φ hφ (N + k)%nat))) as h3.
    cbn in h1, h2. linarith.
  Qed.

  (** * 4. The minimiser *)

  (** [J] has an infimum [m]; points [u n] with [J (u n) < m + 1/(n+1)],
      chosen by countable choice, lie in the sublevel set of [m + 1],
      and at their cluster point [x], [J x ≤ m]: were [m < J x], then
      with [eps = (J x - m)/2], [J x - eps ≤ J (u (φ j)) < m + eps] for
      large [j]. *)
  Theorem direct_method `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (e : nat -> V) (he : IsDenseSeq (inner_dist ip) e) (J : V -> R) (hl : IsWeaklyLSC ip J)
      (hc : IsCoerciveFunctional ip J) (x0 : V) : merely {x : V & forall z, J x ≤ J z}.
  Proof.
    pose proof (coercive_bounded_below ip e he J hl hc x0) as lb.
    destruct (fun_inf J (tr x0) lb) as [m [lbm approx]].
    pose (B := fun n : nat => {x : V & J x < m + / INR (S n)}).
    pose proof (ishset_metric (inner_dist ip)).
    assert (hB : forall n, IsHSet (B n)) by (intro n; exact _).
    pose proof (hasochoice B hB (fun n => approx _ (Rinv_INR_S_pos n))) as f.
    strip_truncations.
    assert (hu : forall n, J (f n).1 ≤ m + 1).
    { intro n. pose proof ((f n).2) as a. pose proof (Rinv_INR_S_le_1 n).
      cbn in a. linarith. }
    pose proof (sublevel_cluster ip e he J hl hc (fun n => (f n).1) (m + 1) hu) as c.
    strip_truncations. destruct c as [φ [hφ [x hx]]].
    apply tr; exists x; intro z. refine (Rle_trans _ _ _ _ (lbm z)).
    destruct (Rle_lt_dec (J x) m) as [ok | bad]; [exact ok|].
    apply Empty_rec.
    assert (heps : 0 < (J x - m) / 2)
      by exact (Rdiv_pos _ _ (Rlt_minus_pos _ _ bad) Rlt_0_2).
    assert (e2 : (J x - m) / 2 + (J x - m) / 2 = J x - m)
      by (cfield_paths; repeat split; positivity).
    pose proof (hx _ heps) as hN; strip_truncations; destruct hN as [N hN].
    pose proof (archimedes_inv _ heps) as hK; strip_truncations; destruct hK as [K hK].
    pose proof (hN (N + K)%nat (leq_add_r _ _)) as h1.
    pose proof ((f (φ (N + K)%nat)).2) as h2.
    pose proof (Rinv_le_contravar _ _ (INR_S_pos K)
                  (INR_le _ _ (leq_succ (leq_trans (leq_add_l K N)
                                           (increasing_index_ge φ hφ (N + K)%nat)))))
      as h3.
    cbn in h1, h2. linarith.
  Qed.

End DirectMethod.
