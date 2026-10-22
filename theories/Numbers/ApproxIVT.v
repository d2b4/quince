(** The approximate intermediate value theorem in an Archimedean
    constructive ordered field. If [f] is uniformly continuous on
    [[a, b]], [f a < 0 < f b], and [ε] is a positive rational, there
    merely is an [x] in [[a, b]] with [f x] [ε]-close to [0], that is
    [|f x| < ε]. Neither completeness nor decidable trichotomy is used,
    and no choice beyond a finite walk.

    The proof follows the Book's hint. A modulus [δ] for [ε] is
    halved, and the Archimedean property gives [m] with
    [b < a + m (δ / 2)]. The points [(a + i (δ / 2)) ⊓ b] for
    [i ≤ m] lie in [[a, b]], start at [a], end at [b], rise, and are
    [δ]-close in turn, so the values of [f] at them rise by less than
    [ε] at each step; ApproxIVTSteps.v's discrete step finds one.

    Original. HoTT Book (first edition, current online build) Exercise
    11.13, page 424, statement only, there on [[0, 1]].

    Contents:
    1. Intervals and uniform continuity
    2. The partition
    3. The approximate intermediate value theorem

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic,
    RationalsArchimedean, RationalsMinMax, RationalsConstructive,
    OfQConstructive, ConstructiveReals, ApproxIVTSteps; Hierarchy
    Operations, Notations, Orders, Apartness, Monoid, Ring, ApartRing,
    Field, PseudoOrder, PseudoOrderedRing, LatticeOfOrder,
    ConstructiveOrderedField, OrderedRing, OrderedField; HoTT Basics,
    Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Ring ApartRing
  Field PseudoOrder PseudoOrderedRing LatticeOfOrder ConstructiveOrderedField OrderedRing
  OrderedField.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsArchimedean RationalsMinMax
  RationalsConstructive OfQConstructive ConstructiveReals ApproxIVTSteps.
Local Open Scope hierarchy_scope.

(** * 1. Intervals and uniform continuity *)

Section Interval.

  Context {F : Type} `{IsConstructiveOrderedField F}.

  Definition InInterval (a b x : F) : Type := prod (a ≤ x) (x ≤ b).

  Definition IsUniformlyContinuousOn (a b : F) (f : F -> F) : Type
    := forall e : Qpos, merely { d : Qpos & forall x y : F,
         InInterval a b x -> InInterval a b y -> close d.1 x y -> close e.1 (f x) (f y) }.

  Lemma isuniformlycontinuouson_id (a b : F) : IsUniformlyContinuousOn a b idmap.
  Proof. intro e. exact (tr (e; fun x y _ _ c => c)). Qed.

  (** * 2. The partition *)

  Definition partition_point (a b : F) (d : Q) (i : nat) : F
    := (a + cof_of_Q (of_nat i * d)) ⊓ b.

  Context `{Funext}.

  Lemma partition_point_zero (a b : F) (d : Q) (hab : a ≤ b) : partition_point a b d O = a.
  Proof.
    unfold partition_point.
    refine (ap (fun w => (a + w) ⊓ b) (ap cof_of_Q (ring_mult_0_l d) @ cof_of_Q_zero) @ _).
    refine (ap (fun w => w ⊓ b) (monoid_unit_r (op := plus) a) @ _).
    exact (fst (lo_le_iff_meet a b) hab).
  Qed.

  Lemma partition_point_end (a b : F) (d : Q) (m : nat) (p : b ≤ a + cof_of_Q (of_nat m * d))
    : partition_point a b d m = b.
  Proof. exact (lo_meet_comm _ _ @ fst (lo_le_iff_meet _ _) p). Qed.

  Lemma partition_point_in (a b : F) (d : Q) (hab : a ≤ b) (hd : 0 ≤ d) (i : nat)
    : InInterval a b (partition_point a b d i).
  Proof.
    split; [| exact (meet_lb_r _ _)].
    apply meet_glb; [| exact hab].
    refine (transport (fun w => w ≤ a + _) (monoid_unit_r (op := plus) a) _).
    apply pseudo_plus_le_l.
    refine (transport (fun w => w ≤ _) cof_of_Q_zero (cof_of_Q_le _ _ _)).
    exact (Q_mult_nonneg _ _ (of_nat_nonneg i) hd).
  Qed.

  Local Lemma of_nat_succ_mult (i : nat) (d : Q) : of_nat (S i) * d = d + of_nat i * d.
  Proof.
    refine (ring_distr_r _ _ _ @ _).
    exact (ap (fun w => w + _) (monoid_unit_l (op := mult) d)).
  Qed.

  Lemma partition_point_rise (a b : F) (d : Q) (hd : 0 ≤ d) (i : nat)
    : partition_point a b d i ≤ partition_point a b d (S i).
  Proof.
    apply meet_le_mono, pseudo_plus_le_l, cof_of_Q_le.
    rewrite of_nat_succ_mult.
    refine (transport (fun w => w ≤ _) (monoid_unit_l (op := plus) (of_nat i * d)) _).
    exact (ordered_ring_plus_le_r 0 d _ hd).
  Qed.

  Lemma cof_of_Q_nonneg (d : Q) (hd : 0 ≤ d) : 0 ≤ cof_of_Q (F := F) d.
  Proof. exact (transport (fun w => w ≤ _) cof_of_Q_zero (cof_of_Q_le _ _ hd)). Qed.

  Lemma partition_point_step (a b : F) (d : Q) (hd : 0 ≤ d) (i : nat)
    : partition_point a b d (S i) ≤ partition_point a b d i + cof_of_Q d.
  Proof.
    unfold partition_point. rewrite of_nat_succ_mult, cof_of_Q_plus.
    refine (transport (fun w => w ⊓ b ≤ _) _ (meet_plus_le _ _ b (cof_of_Q_nonneg d hd))).
    exact ((sg_assoc (op := plus) _ _ _)^ @ ap (plus a) (abgroup_comm _ _)).
  Qed.

End Interval.

(** * 3. The approximate intermediate value theorem *)

Section ApproxIVT.

  Context `{Funext} {F : Type} `{IsConstructiveOrderedField F}.

  (** Some [m] puts the end of the partition at [b]. *)
  Lemma partition_reaches (arch : IsCofArchimedean F) (a b : F) (d : Q) (hd : 0 < d)
    : merely { m : nat & b ≤ a + cof_of_Q (of_nat m * d) }.
  Proof.
    refine (Trunc_rec _ (arch (b - a) (b - a + 1) (pseudo_lt_plus_pos _ _ cof_zero_lt_one))).
    intros [r [p _]].
    refine (Trunc_functor (-1) _ (Q_archimedean_scaled r d hd)). intros [m q].
    exists m. apply lt_le.
    refine (transport (fun w => w < _) (plus_sub_cancel a b) _).
    apply pseudo_ordered_ring_plus_lt_l.
    exact (HoTT.Basics.Overture.transitivity p (cof_of_Q_lt _ _ q)).
  Qed.

  Theorem approx_ivt (arch : IsCofArchimedean F) (a b : F) (f : F -> F) (hab : a ≤ b)
    (hf : IsUniformlyContinuousOn a b f) (ha : f a < 0) (hb : 0 < f b) (e : Qpos)
    : merely { x : F & prod (InInterval a b x) (close e.1 (f x) 0) }.
  Proof.
    refine (Trunc_rec _ (hf e)). intros [d hd].
    pose (h := d.1 / Q_two).
    assert (ph : 0 < h) by exact (strict_ordered_ring_mult_pos _ _ d.2 Q_half_pos).
    pose proof (strict_ordered_ring_lt_le _ _ ph) as hh.
    assert (hlt : h < d.1).
    { pose proof (Q_mid_lt_r 0 d.1 d.2) as m. unfold Q_mid in m.
      exact (transport (fun w => w / Q_two < d.1) (monoid_unit_l (op := plus) d.1) m). }
    refine (Trunc_rec _ (partition_reaches arch a b h ph)). intros [m pm].
    set (p := partition_point a b h).
    refine (Trunc_functor (-1) _ (approx_zero_steps (cof_of_Q e.1) (cof_of_Q_pos _ e.2) m
                                    (fun i => f (p i)) _ _ _)).
    - intros [i [q1 q2]]. exists (p i). split; [exact (partition_point_in a b h hab hh i) |].
      exact (transport (fun w => f (p i) < w) (monoid_unit_l (op := plus) _)^ q1, q2).
    - cbn. unfold p. rewrite (partition_point_zero a b h hab).
      exact (HoTT.Basics.Overture.transitivity ha (cof_of_Q_pos _ e.2)).
    - cbn. unfold p. rewrite (partition_point_end a b h m pm). exact hb.
    - intro i. refine (snd (hd (p i) (p (S i)) (partition_point_in a b h hab hh i)
                               (partition_point_in a b h hab hh (S i)) (_, _))).
      + exact (pseudo_le_lt_trans _ _ _ (partition_point_rise a b h hh i)
                 (pseudo_lt_plus_pos _ _ (cof_of_Q_pos _ d.2))).
      + exact (pseudo_le_lt_trans _ _ _ (partition_point_step a b h hh i)
                 (pseudo_ordered_ring_plus_lt_l _ _ _ (cof_of_Q_lt _ _ hlt))).
  Qed.

End ApproxIVT.

(** The identity on [[-1, 1]] at [Q]: for each [ε] some point is
    within [ε] of zero. *)
Example approx_ivt_Q `{Funext} (e : Qpos)
  : merely { x : Q & prod (InInterval (F := Q) (neg 1) 1 x)
      (@close Q _ _ _ _ _ apart_Q recip_Q _ _ Q_meet Q_join isconstructiveorderedfield_Q e.1 x 0) }.
Proof.
  exact (@approx_ivt _ Q _ _ _ _ _ apart_Q recip_Q _ _ Q_meet Q_join isconstructiveorderedfield_Q
           iscofarchimedean_Q (neg 1) 1 idmap idpath (isuniformlycontinuouson_id _ _) idpath
           idpath e).
Qed.
