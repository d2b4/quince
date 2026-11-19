(** The approximate intermediate value theorem as the HoTT Book's
    Exercise 11.13 states it: for [f] defined only on the unit interval
    [[0, 1]], uniformly continuous there, with [f 0 < 0 < f 1], and a
    positive rational [ε], there merely is an [x] in [[0, 1]] with
    [|f x| < ε]. The unit interval is the subtype [{x & 0 ≤ x ≤ 1}] of
    an Archimedean constructive ordered field [F], and [|f x| < ε] is
    [close ε (f x) 0], that is [-ε < f x < ε].

    The proof extends [f] to all of [F] by the clamp
    [x ↦ (x ⊔ 0) ⊓ 1], which lands in [[0, 1]] and fixes its points,
    and applies ApproxIVT.v's [approx_ivt] on [[0, 1]] to the extension.

    Original. HoTT Book (first edition, current online build) Exercise
    11.13, page 424, statement only, there for [f : [0, 1] → ℝ]; here
    over any Archimedean constructive ordered field [F], and at the
    Dedekind cuts under [PropExt] and [Funext] ([approx_ivt_unit_cut]), the
    Book's [ℝ_d]. The Book's hint (a piecewise linear approximation of
    [f]) is not followed; ApproxIVT.v walks a finite partition.

    Contents:
    1. The unit interval and the clamp
    2. The theorem, and at the Dedekind cuts
    3. Examples at the rationals

    Layer: Numbers.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import PropExt.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring ApartRing
 PseudoOrder PseudoOrderedRing LatticeOfOrder ConstructiveOrderedField.
From Quince.Numbers Require Import Rationals RationalsConstructive
 RationalsOrderedField RationalsMinMax RationalsTactic OfQConstructive QPos
 ConstructiveReals ApproxIVT Cuts CutsRing CutsApart CutsMinMax CutsConstructiveField
 CutsConstructiveReals.
Local Open Scope hierarchy_scope.

(** * 1. The unit interval and the clamp *)

Section UnitInterval.

  Context {F : Type} `{IsConstructiveOrderedField F}.

  Definition UnitInterval : Type := { x : F & InInterval 0 1 x }.

  Lemma cof_zero_le_one : (0 : F) ≤ 1.
  Proof. apply lt_le. exact cof_zero_lt_one. Qed.

  Definition unit_interval_zero : UnitInterval
    := (0; (HoTT.Basics.Overture.reflexivity 0, cof_zero_le_one)).

  Definition unit_interval_one : UnitInterval
    := (1; (cof_zero_le_one, HoTT.Basics.Overture.reflexivity 1)).

  (** Uniform continuity of a map defined on the unit interval only. *)
  Definition IsUniformlyContinuousUnit (f : UnitInterval -> F) : Type
    := forall e : Qpos, merely { d : Qpos & forall x y : UnitInterval,
         close d.1 x.1 y.1 -> close e.1 (f x) (f y) }.

  Definition clamp_unit (x : F) : F := (x ⊔ 0) ⊓ 1.

  Lemma clamp_unit_in (x : F) : InInterval 0 1 (clamp_unit x).
  Proof.
    split; [| exact (meet_lb_r _ _)].
    exact (meet_glb _ _ _ (join_ub_r _ _) cof_zero_le_one).
  Qed.

  Lemma clamp_unit_fix (x : F) (hx : InInterval 0 1 x) : clamp_unit x = x.
  Proof.
    unfold clamp_unit.
    refine (ap (fun w => w ⊓ 1) (lo_join_comm _ _ @ fst (lo_le_iff_join _ _) (fst hx)) @ _).
    exact (fst (lo_le_iff_meet _ _) (snd hx)).
  Qed.

  (** The extension of [f] to [F]. *)
  Definition unit_extend (f : UnitInterval -> F) (x : F) : F
    := f (clamp_unit x; clamp_unit_in x).

  Lemma unit_extend_at (f : UnitInterval -> F) (x : UnitInterval)
    : unit_extend f x.1 = f x.
  Proof.
    apply (ap f). apply path_sigma_hprop. exact (clamp_unit_fix x.1 x.2).
  Qed.

  Lemma unit_extend_continuous (f : UnitInterval -> F) (hf : IsUniformlyContinuousUnit f)
    : IsUniformlyContinuousOn 0 1 (unit_extend f).
  Proof.
    intro e. refine (Trunc_functor (-1) _ (hf e)). intros [d hd].
    exists d. intros x y hx hy c. apply hd. cbn.
    rewrite (clamp_unit_fix x hx), (clamp_unit_fix y hy). exact c.
  Qed.

  (** Translation preserves closeness, so translates of the inclusion
      are uniformly continuous. *)
  Lemma close_plus_const (c : F) (e : Q) (x y : F)
    : close e x y -> close e (x + c) (y + c).
  Proof.
    intros [p q]. split.
    all: assert (hs : forall b : F, b + c + cof_of_Q e = b + cof_of_Q e + c)
      by (intro b; exact ((sg_assoc (op := plus) _ _ _)^ @ ap (plus b) (abgroup_comm _ _)
                          @ sg_assoc (op := plus) _ _ _)).
    - rewrite hs. exact (pseudo_plus_lt_r _ _ _ p).
    - rewrite hs. exact (pseudo_plus_lt_r _ _ _ q).
  Qed.

  Lemma isuniformlycontinuousunit_translate (c : F)
    : IsUniformlyContinuousUnit (fun x : UnitInterval => x.1 + c).
  Proof. intro e. exact (tr (e; fun x y h => close_plus_const c e.1 x.1 y.1 h)). Qed.

End UnitInterval.

(** * 2. The theorem, and at the Dedekind cuts *)

Section ApproxIVTUnit.

  Context `{Funext} {F : Type} `{IsConstructiveOrderedField F}.

  Theorem approx_ivt_unit (arch : IsCofArchimedean F) (f : UnitInterval (F := F) -> F)
    (hf : IsUniformlyContinuousUnit f) (h0 : f unit_interval_zero < 0)
    (h1 : 0 < f unit_interval_one) (e : Qpos)
    : merely { x : UnitInterval (F := F) & close e.1 (f x) 0 }.
  Proof.
    refine (Trunc_functor (-1) _
              (approx_ivt arch 0 1 (unit_extend f) cof_zero_le_one
                 (unit_extend_continuous f hf) _ _ e)).
    - intros [x [_ c]]. exact ((clamp_unit x; clamp_unit_in x); c).
    - exact (transport (fun w => w < 0) (unit_extend_at f unit_interval_zero)^ h0).
    - exact (transport (fun w => 0 < w) (unit_extend_at f unit_interval_one)^ h1).
  Qed.

End ApproxIVTUnit.

(** The Book's statement, at the Dedekind reals. *)
Theorem approx_ivt_unit_cut `{PropExt} `{Funext} (f : UnitInterval (F := Cut) -> Cut)
  (hf : IsUniformlyContinuousUnit f) (h0 : f unit_interval_zero < 0)
  (h1 : 0 < f unit_interval_one) (e : Qpos)
  : merely { x : UnitInterval (F := Cut) & close e.1 (f x) 0 }.
Proof. exact (approx_ivt_unit iscofarchimedean_cut f hf h0 h1 e). Qed.

(** * 3. Examples at the rationals *)

Section Examples.

  Context `{Funext}.

  Local Existing Instances Q_meet Q_join apart_Q recip_Q isconstructiveorderedfield_Q.

  (** The end points of the unit interval. *)
  Example unit_interval_one_Q : (unit_interval_one (F := Q)).1 = 1.
  Proof. reflexivity. Qed.

  Example unit_interval_zero_Q : (unit_interval_zero (F := Q)).1 = 0.
  Proof. reflexivity. Qed.

  (** The clamp fixes [1] and sends [2] into [[0, 1]]. *)
  Example clamp_unit_Q : clamp_unit (F := Q) 1 = 1.
  Proof. exact (clamp_unit_fix 1 unit_interval_one.2). Qed.

  Example clamp_unit_two_Q : InInterval (F := Q) 0 1 (clamp_unit (1 + 1)).
  Proof. exact (clamp_unit_in _). Qed.

  (** The extension of the inclusion agrees with it at [1]. *)
  Example unit_extend_Q : unit_extend (F := Q) (fun x => x.1) 1 = 1.
  Proof. exact (unit_extend_at (fun x => x.1) unit_interval_one). Qed.

  (** [x ↦ x - 1/2] on [[0, 1]]: for each [ε] some point of [[0, 1]]
      has [|x - 1/2| < ε]. *)
  Example approx_ivt_unit_Q (e : Qpos)
    : merely { x : UnitInterval (F := Q) & close e.1 (x.1 + neg (1 / Q_two)) 0 }.
  Proof.
    exact (approx_ivt_unit iscofarchimedean_Q (fun x => x.1 + neg (1 / Q_two))
             (isuniformlycontinuousunit_translate _) idpath idpath e).
  Qed.

End Examples.
