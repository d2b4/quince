(** Picard–Lindelöf on a box, Teschl's Theorem 2.2, second paragraph. Let [f] be continuous,
    bounded by [M] and [L]-Lipschitz in [x] on the box [[c, d] × B̄_δ(x₀)], and
    [M (d - t₀) ≤ δ], [M (t₀ - c) ≤ δ] for some [t₀ ∈ [c, d]]. Then a solution through
    [(t₀, x₀)] exists on all of [[c, d]], before and after [t₀], and stays in [B̄_δ(x₀)]
    ([picard_lindelof_box]). With [c = t₀] and [d = t₀ + T₀], [T₀ = min {T, δ/M}], this is
    Teschl's statement ([picard_lindelof_teschl]); with [d = t₀] and [c = t₀ - T₀] it is his
    "analogous result" for [[t₀ - T₀, t₀]] ([picard_lindelof_teschl_back]).

    The proof reads [f] on the box only. The box field
    [f̃(t, y) = f(clamp c d t, ρ y)] ([box_field]), with Differential/BallRetract's radial
    retraction [ρ], is jointly continuous everywhere ([box_field_continuous]), bounded by [M]
    and [2L]-Lipschitz in [y], and equals [f] on the box ([box_field_eq]).
    Differential/PicardGlobal's [picard_global] solves [x' = f̃(t, x)] on [[c, d]];
    since [‖f̃‖ ≤ M], Differential/CurveNormBound gives [‖X t - x₀‖ ≤ M |t - t₀| ≤ δ], so [X]
    stays in the box, where [f̃ = f].

    Written here, following G. Teschl, *Ordinary Differential Equations and Dynamical
    Systems*, the author's preliminary version of the AMS book (preface dated April 2012),
    Theorem 2.2, p. 38 (second paragraph): [M] is any bound of [|f|] on the box, not its
    maximum, and continuity of [f] is asked at the points of the box ([IsContinuousFieldAt]).
    Teschl proves it with [T₀ < 1/L] and removes that condition in section 2.3; here
    section 2.3's global existence (Corollary 2.6) is applied to the box field.

    Contents:
    1. Continuity at a point
    2. The box field
    3. The solution on the box
    4. Teschl's time
    5. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist MinMax Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Differential Require Import PicardMap PicardGlobal CurveNormBound BallRetract.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. Continuity at a point *)

(** [f] is jointly continuous at [(t, y)]. *)
Definition IsContinuousFieldAt `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (f : R -> fvec (R := R) n -> fvec (R := R) n) (t : R) (y : fvec (R := R) n) : Type
  := forall e : R, 0 < e
     -> merely {r : R & (0 < r) * (forall (s : R) (z : fvec (R := R) n), Rdist t s < r
                                     -> inner_norm dot (y - z) < r
                                     -> inner_norm dot (f t y - f s z) < e)}%type.

(** * 2. The box field *)

Section Box.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}.

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  (** [f̃(t, y) = f(clamp c d t, ρ y)]. *)
  Definition box_field (f : R -> V -> V) (c d : R) (x0 : V) (delta : R) (t : R) (y : V) : V
    := f (clamp c d t) (ball_retract x0 delta y).

  Context (f : R -> V -> V) (c d : R) (hcd : c ≤ d) (x0 : V) (delta : R) (delta0 : 0 < delta).

  Local Notation g := (box_field f c d x0 delta).

  Lemma box_field_eq (t : R) (y : V) (t1 : c ≤ t) (t2 : t ≤ d) (hy : nV (y - x0) ≤ delta)
    : g t y = f t y.
  Proof. unfold box_field. rewrite (clamp_id c d t t1 t2), (ball_retract_id x0 delta delta0 y hy).
    reflexivity. Qed.

  Lemma box_field_continuous
      (cf : forall t y, c ≤ t -> t ≤ d -> nV (y - x0) ≤ delta -> IsContinuousFieldAt f t y)
    : IsContinuousField g.
  Proof.
    intros t y e pe.
    pose proof (cf (clamp c d t) (ball_retract x0 delta y) (clamp_lo c d t) (clamp_hi c d t hcd)
                  (ball_retract_in x0 delta delta0 y) e pe) as h.
    strip_truncations. destruct h as [r [pr hr]].
    assert (pr2 : 0 < r / 2) by exact (Rdiv_pos r 2 pr Rlt_0_2).
    refine (tr (r / 2; (pr2, fun s z hs hz => hr _ _ _ _))).
    - refine (Rle_lt_trans _ _ _ (clamp_dist c d t s) _).
      pose proof (Rhalf_lt_self r pr). linarith.
    - refine (Rle_lt_trans _ _ _ (ball_retract_lipschitz x0 delta delta0 y z) _).
      assert (e2 : 2 * (r / 2) = r) by (cfield_paths; exact (Rlt_neq 2 Rlt_0_2)).
      pose proof (Rmult_lt_compat_l 2 _ _ Rlt_0_2 hz) as k. rewrite e2 in k. exact k.
  Qed.

  Lemma box_field_bound (M : R)
      (hM : forall t y, c ≤ t -> t ≤ d -> nV (y - x0) ≤ delta -> nV (f t y) ≤ M)
      (t : R) (y : V)
    : nV (g t y) ≤ M.
  Proof.
    exact (hM _ _ (clamp_lo c d t) (clamp_hi c d t hcd) (ball_retract_in x0 delta delta0 y)).
  Qed.

  Lemma box_field_lipschitz (L : R) (L0 : 0 ≤ L)
      (hL : forall t y z, c ≤ t -> t ≤ d -> nV (y - x0) ≤ delta -> nV (z - x0) ≤ delta
            -> nV (f t y - f t z) ≤ L * nV (y - z))
      (t : R) (y z : V)
    : nV (g t y - g t z) ≤ 2 * L * nV (y - z).
  Proof.
    refine (Rle_trans _ _ _ (hL _ _ _ (clamp_lo c d t) (clamp_hi c d t hcd)
                               (ball_retract_in x0 delta delta0 y)
                               (ball_retract_in x0 delta delta0 z)) _).
    pose proof (Rmult_le_compat_l L _ _ L0 (ball_retract_lipschitz x0 delta delta0 y z)) as k.
    assert (e : L * (2 * nV (y - z)) = 2 * L * nV (y - z)) by cring_paths.
    rewrite e in k. exact k.
  Qed.

End Box.

(** * 3. The solution on the box *)

Theorem picard_lindelof_box `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (f : R -> fvec (R := R) n -> fvec (R := R) n) (c d t0 : R) (x0 : fvec (R := R) n)
    (delta M L : R) (ct : c ≤ t0) (td : t0 ≤ d) (delta0 : 0 < delta) (M0 : 0 ≤ M) (L0 : 0 ≤ L)
    (cf : forall t y, c ≤ t -> t ≤ d -> inner_norm dot (y - x0) ≤ delta
          -> IsContinuousFieldAt f t y)
    (hM : forall t y, c ≤ t -> t ≤ d -> inner_norm dot (y - x0) ≤ delta
          -> inner_norm dot (f t y) ≤ M)
    (hL : forall t y z, c ≤ t -> t ≤ d -> inner_norm dot (y - x0) ≤ delta
          -> inner_norm dot (z - x0) ≤ delta
          -> inner_norm dot (f t y - f t z) ≤ L * inner_norm dot (y - z))
    (hd : M * (d - t0) ≤ delta) (hc : M * (t0 - c) ≤ delta)
  : {X : R -> fvec (R := R) n
     & solves_ivp_on f c d t0 x0 X
       * (forall t, c ≤ t -> t ≤ d -> inner_norm dot (X t - x0) ≤ delta)}%type.
Proof.
  assert (hcd : c ≤ d) by linarith.
  set (g := box_field f c d x0 delta).
  assert (L2 : 0 ≤ 2 * L) by (apply Rmult_le_pos; [linarith | exact L0]).
  destruct (picard_global c d hcd g (box_field_continuous f c d hcd x0 delta delta0 cf)
              (t0; (ct, td)) x0 (2 * L) L2
              (fun t y z _ _ => box_field_lipschitz f c d hcd x0 delta delta0 L L0 hL t y z))
    as [X [X0 hX]].
  assert (inbox : forall t, c ≤ t -> t ≤ d -> inner_norm dot (X t - x0) ≤ delta).
  { intros t t1 t2.
    pose proof (curve_norm_lipschitz X (fun s => g s (X s)) M c d
                  (fun s i s1 s2 => hX s i s1 s2)
                  (fun s _ _ => box_field_bound f c d hcd x0 delta delta0 M hM s (X s))
                  t0 t ct td t1 t2) as k.
    cbn in X0. rewrite X0 in k. refine (Rle_trans _ _ _ k _).
    destruct (Rle_lt_dec t0 t) as [h | h].
    - assert (p : 0 ≤ t - t0) by linarith. rewrite (Rabs_pos_eq _ p).
      refine (Rle_trans _ _ _ (Rmult_le_compat_l M _ _ M0 _) hd). linarith.
    - assert (p : t - t0 ≤ 0) by linarith. rewrite (Rabs_left1 _ p).
      refine (Rle_trans _ _ _ (Rmult_le_compat_l M _ _ M0 _) hc). linarith. }
  refine (X; ((X0, fun t i t1 t2 => _), inbox)).
  rewrite <- (box_field_eq f c d x0 delta delta0 t (X t) t1 t2 (inbox t t1 t2)).
  exact (hX t i t1 t2).
Qed.

(** * 4. Teschl's time *)

(** [M min {T, δ/M} ≤ δ]. *)
Lemma teschl_time_ball `{lem : ExcludedMiddle} `{ua : Univalence} (T delta M : R) (M0 : 0 < M)
  : M * Rmin T (delta / M) ≤ delta.
Proof.
  refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ M0) (Rmin_r T (delta / M))) _).
  assert (e : M * (delta / M) = delta) by (cfield_paths; exact (Rlt_neq _ M0)).
  rewrite e. exact (Rle_refl _).
Qed.

(** Teschl's Theorem 2.2, second paragraph: on [[t₀, t₀ + T] × B̄_δ(x₀)], with [‖f‖ ≤ M],
    a solution on [[t₀, t₀ + T₀]], [T₀ = min {T, δ/M}], staying in [B̄_δ(x₀)]. *)
Corollary picard_lindelof_teschl `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (f : R -> fvec (R := R) n -> fvec (R := R) n) (t0 : R) (x0 : fvec (R := R) n)
    (T delta M L : R) (T0 : 0 < T) (delta0 : 0 < delta) (M0 : 0 < M) (L0 : 0 ≤ L)
    (cf : forall t y, t0 ≤ t -> t ≤ t0 + T -> inner_norm dot (y - x0) ≤ delta
          -> IsContinuousFieldAt f t y)
    (hM : forall t y, t0 ≤ t -> t ≤ t0 + T -> inner_norm dot (y - x0) ≤ delta
          -> inner_norm dot (f t y) ≤ M)
    (hL : forall t y z, t0 ≤ t -> t ≤ t0 + T -> inner_norm dot (y - x0) ≤ delta
          -> inner_norm dot (z - x0) ≤ delta
          -> inner_norm dot (f t y - f t z) ≤ L * inner_norm dot (y - z))
  : {X : R -> fvec (R := R) n
     & solves_ivp_on f t0 (t0 + Rmin T (delta / M)) t0 x0 X
       * (forall t, t0 ≤ t -> t ≤ t0 + Rmin T (delta / M)
          -> inner_norm dot (X t - x0) ≤ delta)}%type.
Proof.
  pose proof (Rmin_l T (delta / M)) as m1.
  pose proof (Rmin_pos T (delta / M) T0 (Rdiv_pos _ _ delta0 M0)) as m0.
  refine (picard_lindelof_box f t0 (t0 + Rmin T (delta / M)) t0 x0 delta M L (Rle_refl _)
            ltac:(linarith) delta0 (Rlt_le_incl _ _ M0) L0
            (fun t y t1 t2 => cf t y t1 ltac:(linarith))
            (fun t y t1 t2 => hM t y t1 ltac:(linarith))
            (fun t y z t1 t2 => hL t y z t1 ltac:(linarith)) _ _).
  - assert (e : t0 + Rmin T (delta / M) - t0 = Rmin T (delta / M)) by cring_paths.
    rewrite e. exact (teschl_time_ball T delta M M0).
  - assert (e : M * (t0 - t0) = 0) by cring_paths.
    rewrite e. exact (Rlt_le_incl _ _ delta0).
Qed.

(** The analogous result on [[t₀ - T₀, t₀]]. *)
Corollary picard_lindelof_teschl_back `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (f : R -> fvec (R := R) n -> fvec (R := R) n) (t0 : R) (x0 : fvec (R := R) n)
    (T delta M L : R) (T0 : 0 < T) (delta0 : 0 < delta) (M0 : 0 < M) (L0 : 0 ≤ L)
    (cf : forall t y, t0 - T ≤ t -> t ≤ t0 -> inner_norm dot (y - x0) ≤ delta
          -> IsContinuousFieldAt f t y)
    (hM : forall t y, t0 - T ≤ t -> t ≤ t0 -> inner_norm dot (y - x0) ≤ delta
          -> inner_norm dot (f t y) ≤ M)
    (hL : forall t y z, t0 - T ≤ t -> t ≤ t0 -> inner_norm dot (y - x0) ≤ delta
          -> inner_norm dot (z - x0) ≤ delta
          -> inner_norm dot (f t y - f t z) ≤ L * inner_norm dot (y - z))
  : {X : R -> fvec (R := R) n
     & solves_ivp_on f (t0 - Rmin T (delta / M)) t0 t0 x0 X
       * (forall t, t0 - Rmin T (delta / M) ≤ t -> t ≤ t0
          -> inner_norm dot (X t - x0) ≤ delta)}%type.
Proof.
  pose proof (Rmin_l T (delta / M)) as m1.
  pose proof (Rmin_pos T (delta / M) T0 (Rdiv_pos _ _ delta0 M0)) as m0.
  refine (picard_lindelof_box f (t0 - Rmin T (delta / M)) t0 t0 x0 delta M L
            ltac:(linarith) (Rle_refl _) delta0 (Rlt_le_incl _ _ M0) L0
            (fun t y t1 t2 => cf t y ltac:(linarith) t2)
            (fun t y t1 t2 => hM t y ltac:(linarith) t2)
            (fun t y z t1 t2 => hL t y z ltac:(linarith) t2) _ _).
  - assert (e : M * (t0 - t0) = 0) by cring_paths.
    rewrite e. exact (Rlt_le_incl _ _ delta0).
  - assert (e : t0 - (t0 - Rmin T (delta / M)) = Rmin T (delta / M)) by cring_paths.
    rewrite e. exact (teschl_time_ball T delta M M0).
Qed.

(** * 5. Examples *)

(** [IsContinuousField] is [IsContinuousFieldAt] at every point. *)
Example iscontinuousfield_at `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (f : R -> fvec (R := R) n -> fvec (R := R) n)
  : IsContinuousField f = forall t y, IsContinuousFieldAt f t y
  := idpath.

(** On the box the box field is the field itself. *)
Example box_field_at `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (f : R -> fvec (R := R) n -> fvec (R := R) n) (c d : R) (x0 : fvec (R := R) n)
    (delta t : R) (y : fvec (R := R) n)
  : box_field f c d x0 delta t y = f (clamp c d t) (ball_retract x0 delta y)
  := idpath.

(** At the centre the box field reads [f] at [x₀]. *)
Example box_field_center `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (f : R -> fvec (R := R) n -> fvec (R := R) n) (c d : R) (x0 : fvec (R := R) n)
    (delta t : R) (t1 : c ≤ t) (t2 : t ≤ d)
  : box_field f c d x0 delta t x0 = f t x0.
Proof.
  unfold box_field. rewrite (clamp_id c d t t1 t2), ball_retract_center. reflexivity.
Qed.
