(** The radial retraction of [Rⁿ] onto the closed ball [B̄_δ(x₀)]:
    [ρ y = x₀ + (δ / max(δ, ‖y - x₀‖)) (y - x₀)] ([ball_retract]). It lands in the ball
    ([ball_retract_in]), fixes the ball ([ball_retract_id]) and is [2]-Lipschitz
    ([ball_retract_lipschitz]). With [λ(a) = δ / max(δ, a)] ([retract_scale]) and
    [‖w‖ ≤ ‖u‖], [λ(‖u‖) u - λ(‖w‖) w = λ(‖w‖) (u - w) + (λ(‖u‖) - λ(‖w‖)) u], whose first
    term is at most [‖u - w‖] since [λ ≤ 1], and whose second is
    [λ(‖w‖) ‖u‖ - λ(‖u‖) ‖u‖ ≤ ‖u‖ - ‖w‖ ≤ ‖u - w‖] ([retract_scale_diff], by cases on
    [‖w‖, ‖u‖] against [δ]). The constant [1] holds too (the metric projection onto a convex
    set) but needs more; [2] is what is proved here.

    Original, for G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the
    author's preliminary version of the AMS book (preface dated April 2012), Theorem 2.2,
    p. 38, whose field is given only on [[t₀, t₀ + T] × B̄_δ(x₀)].

    Contents:
    1. The scale
    2. The retraction
    3. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Differential Require Import CurveNormBound.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. The scale *)

Section Scale.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} (delta : R) (delta0 : 0 < delta).

  (** [λ(a) = δ / max(δ, a)]: [1] for [a ≤ δ], [δ / a] beyond. *)
  Definition retract_scale (a : R) : R := delta / Rmax delta a.

  Lemma retract_scale_mul (a : R) : retract_scale a * Rmax delta a = delta.
  Proof.
    assert (p : 0 < Rmax delta a) by exact (Rlt_le_trans _ _ _ delta0 (Rmax_l _ _)).
    unfold retract_scale. cfield_paths. exact (Rlt_neq _ p).
  Qed.

  Lemma retract_scale_pos (a : R) : 0 < retract_scale a.
  Proof. exact (Rdiv_pos _ _ delta0 (Rlt_le_trans _ _ _ delta0 (Rmax_l _ _))). Qed.

  Lemma retract_scale_le_one (a : R) : retract_scale a ≤ 1.
  Proof.
    apply div_le_of_le_mult; [exact (Rlt_le_trans _ _ _ delta0 (Rmax_l _ _)) |].
    rewrite Rmult_1_l. exact (Rmax_l _ _).
  Qed.

  Lemma retract_scale_one (a : R) (h : a ≤ delta) : retract_scale a = 1.
  Proof.
    unfold retract_scale. rewrite (Rmax_left _ _ h). exact (Rinv_l _ (Rlt_neq _ delta0)).
  Qed.

  Lemma retract_scale_mul_le (a : R) : retract_scale a * a ≤ delta.
  Proof.
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (retract_scale_pos a))
                               (Rmax_r delta a)) _).
    rewrite (retract_scale_mul a). exact (Rle_refl _).
  Qed.

  Lemma retract_scale_far (a : R) (h : delta < a) : retract_scale a * a = delta.
  Proof.
    pose proof (retract_scale_mul a) as e. rewrite (Rmax_right _ _ (Rlt_le_incl _ _ h)) in e.
    exact e.
  Qed.

  Lemma retract_scale_anti (a b : R) (ba : b ≤ a) : retract_scale a ≤ retract_scale b.
  Proof.
    apply div_le_of_le_mult; [exact (Rlt_le_trans _ _ _ delta0 (Rmax_l _ _)) |].
    refine (Rle_trans _ _ _ (Rle_of_eq _ _ (retract_scale_mul b)^) _).
    exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (retract_scale_pos b))
             (Rmax_lub _ _ _ (Rmax_l _ _) (Rle_trans _ _ _ ba (Rmax_r _ _)))).
  Qed.

  (** [λ(b) a - λ(a) a ≤ a - b] for [b ≤ a]. *)
  Lemma retract_scale_diff (a b : R) (ba : b ≤ a)
    : retract_scale b * a - retract_scale a * a ≤ a - b.
  Proof.
    pose proof (retract_scale_le_one b) as l1.
    assert (k : retract_scale b * (a - b) ≤ a - b).
    { pose proof (Rmult_le_compat_r (a - b) _ _ ltac:(linarith) l1) as k.
      rewrite Rmult_1_l in k. exact k. }
    destruct (Rle_lt_dec a delta) as [ha | ha].
    - assert (hb : b ≤ delta) by linarith.
      rewrite (retract_scale_one a ha), (retract_scale_one b hb). linarith.
    - rewrite (retract_scale_far a ha).
      destruct (Rle_lt_dec b delta) as [hb | hb].
      + rewrite (retract_scale_one b hb). linarith.
      + pose proof (retract_scale_far b hb) as eb.
        assert (e : retract_scale b * a - delta = retract_scale b * (a - b))
          by (rewrite <- eb; cring_paths).
        rewrite e. exact k.
  Qed.

End Scale.

(** * 2. The retraction *)

Section Retract.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}.

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  Definition ball_retract (x0 : V) (delta : R) (y : V) : V
    := x0 + scalar (retract_scale delta (nV (y - x0))) (y - x0).

  Context (x0 : V) (delta : R) (delta0 : 0 < delta).

  Lemma ball_retract_sub (y : V)
    : ball_retract x0 delta y - x0 = scalar (retract_scale delta (nV (y - x0))) (y - x0).
  Proof.
    apply path_forall. intro i. unfold ball_retract.
    change (x0 i + retract_scale delta (nV (y - x0)) * (y i - x0 i) - x0 i
            = retract_scale delta (nV (y - x0)) * (y i - x0 i)).
    cring_paths.
  Qed.

  Lemma ball_retract_in (y : V) : nV (ball_retract x0 delta y - x0) ≤ delta.
  Proof.
    rewrite ball_retract_sub, (inner_norm_scalar dot), Rabs_pos_eq.
    - exact (retract_scale_mul_le delta delta0 _).
    - exact (Rlt_le_incl _ _ (retract_scale_pos delta delta0 _)).
  Qed.

  Lemma ball_retract_id (y : V) (hy : nV (y - x0) ≤ delta) : ball_retract x0 delta y = y.
  Proof.
    unfold ball_retract. rewrite (retract_scale_one delta delta0 _ hy).
    apply path_forall. intro i. change (x0 i + 1 * (y i - x0 i) = y i). cring_paths.
  Qed.

  (** The core estimate, for [‖w‖ ≤ ‖u‖]. *)
  Lemma retract_core (u w : V) (h : nV w ≤ nV u)
    : nV (scalar (retract_scale delta (nV u)) u - scalar (retract_scale delta (nV w)) w)
      ≤ 2 * nV (u - w).
  Proof.
    pose proof (retract_scale_le_one delta delta0 (nV w)) as l1.
    pose proof (retract_scale_pos delta delta0 (nV w)) as l0.
    pose proof (retract_scale_anti delta delta0 _ _ h) as la.
    pose proof (retract_scale_diff delta delta0 _ _ h) as ld.
    pose proof (inner_norm_nonneg dot (u - w)) as n0.
    set (lu := retract_scale delta (nV u)) in *. set (lw := retract_scale delta (nV w)) in *.
    assert (e : scalar lu u - scalar lw w = scalar lw (u - w) + scalar (lu - lw) u).
    { apply path_forall. intro i.
      change (lu * u i - lw * w i = lw * (u i - w i) + (lu - lw) * u i). cring_paths. }
    rewrite e. refine (Rle_trans _ _ _ (inner_norm_triangle dot _ _) _).
    rewrite !(inner_norm_scalar dot).
    assert (rev : nV u - nV w ≤ nV (u - w)).
    { assert (eu : u = (u - w) + w)
        by (apply path_forall; intro i; change (u i = u i - w i + w i); cring_paths).
      pose proof (inner_norm_triangle dot (u - w) w) as t. rewrite <- eu in t. linarith. }
    assert (nl : lu - lw ≤ 0) by linarith.
    rewrite (Rabs_pos_eq lw (Rlt_le_incl _ _ l0)), (Rabs_left1 _ nl).
    assert (k1 : lw * nV (u - w) ≤ nV (u - w)).
    { pose proof (Rmult_le_compat_r _ _ _ n0 l1) as k. rewrite Rmult_1_l in k. exact k. }
    assert (e2 : - (lu - lw) * nV u = lw * nV u - lu * nV u) by cring_paths.
    rewrite e2. linarith.
  Qed.

  Theorem ball_retract_lipschitz (y z : V)
    : nV (ball_retract x0 delta y - ball_retract x0 delta z) ≤ 2 * nV (y - z).
  Proof.
    assert (e : ball_retract x0 delta y - ball_retract x0 delta z
                = scalar (retract_scale delta (nV (y - x0))) (y - x0)
                  - scalar (retract_scale delta (nV (z - x0))) (z - x0)).
    { rewrite <- !ball_retract_sub. apply path_forall. intro i.
      change (ball_retract x0 delta y i - ball_retract x0 delta z i
              = ball_retract x0 delta y i - x0 i - (ball_retract x0 delta z i - x0 i)).
      cring_paths. }
    assert (e2 : y - z = (y - x0) - (z - x0))
      by (apply path_forall; intro i; change (y i - z i = y i - x0 i - (z i - x0 i)); cring_paths).
    rewrite e, e2.
    destruct (Rle_lt_dec (nV (z - x0)) (nV (y - x0))) as [h | h].
    - exact (retract_core _ _ h).
    - rewrite norm_minus_sym, (norm_minus_sym (y - x0)).
      exact (retract_core _ _ (Rlt_le_incl _ _ h)).
  Qed.

End Retract.

(** * 3. Examples *)

(** The retraction fixes the centre. *)
Example ball_retract_center `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (x0 : fvec (R := R) n) (delta : R)
  : ball_retract x0 delta x0 = x0.
Proof.
  apply path_forall. intro i. unfold ball_retract.
  change (x0 i + retract_scale delta (inner_norm dot (x0 - x0)) * (x0 i - x0 i) = x0 i).
  cring_paths.
Qed.

(** A point at distance [2δ] is pulled to distance [δ]: [λ(2δ) 2δ = δ]. *)
Example retract_scale_twice `{lem : ExcludedMiddle} `{ua : Univalence} (delta : R)
    (delta0 : 0 < delta)
  : retract_scale delta (delta + delta) * (delta + delta) = delta.
Proof. apply (retract_scale_far delta delta0). linarith. Qed.
