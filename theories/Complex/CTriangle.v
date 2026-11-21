(** Triangles in [C]: the integral round a triangle, its split at the midpoints
    into four, and one step of Goursat's descent: one of the four parts carries
    at least a quarter of the integral, chosen by comparing reals, so no choice
    principle is used.

    Original. T. Tao, Math 246A, Notes 3 (2016-10-02), Theorem 8, read in the
    page's text, for the argument.

    Contents:
    1. Triangles
    2. Splitting a triangle at its midpoints
    3. One step down

    Layer: Complex.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Complex ComplexModulus.
From Quince.Complex Require Import CLimit CSegment CSegmentSplit.
Local Open Scope hierarchy_scope.

(** * 1. Triangles *)

(** [I] is the integral of [f] round the triangle [a], [b], [c]. *)
Definition has_triangle_integral `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : C -> C) (a b c I : C) : Type
  := {I1 : C & {I2 : C & {I3 : C & prod (prod (prod
       (has_segment_integral f a b I1) (has_segment_integral f b c I2))
       (has_segment_integral f c a I3)) (I = I1 + I2 + I3)}}}.

Definition Cmid `{lem : ExcludedMiddle} `{ua : Univalence} (a b : C) : C := Csegment a b (1 / 2).

Example Cmid_self `{lem : ExcludedMiddle} `{ua : Univalence} (a : C) : Cmid a a = a.
Proof. apply path_C; cbn; cring_paths. Qed.

(** All three sides at most [e]. *)
Definition sides_le `{lem : ExcludedMiddle} `{ua : Univalence} (a b c : C) (e : R) : Type
  := prod (prod (Cmod (a - b) ≤ e) (Cmod (b - c) ≤ e)) (Cmod (c - a) ≤ e).

Example sides_le_self `{lem : ExcludedMiddle} `{ua : Univalence} (a : C) : sides_le a a a 0.
Proof.
  unfold sides_le. rewrite Cmod_sub_self.
  exact (Rle_refl 0, Rle_refl 0, Rle_refl 0).
Qed.

Lemma half_mod `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y z : C) (e : R) (p : z = C_of_R (1 / 2) * (x - y)) (h : Cmod (x - y) ≤ e)
  : Cmod z ≤ e / 2.
Proof.
  rewrite p, Cmod_mult, Cmod_C_of_R, Rabs_pos_eq.
  - assert (e1 : e / 2 = 1 / 2 * e) by cring_paths.
    rewrite e1. refine (Rmult_le_compat_l _ _ _ _ h).
    exact (Rlt_le_incl _ _ (Rdiv_pos _ _ Rlt_0_1 Rlt_0_2)).
  - exact (Rlt_le_incl _ _ (Rdiv_pos _ _ Rlt_0_1 Rlt_0_2)).
Qed.

Section Quarter.
  Context (f : C -> C) (X : C -> Type).

  Lemma half_le_1 `{lem : ExcludedMiddle} `{ua : Univalence} : (0 ≤ 1 / 2) * (1 / 2 ≤ 1).
  Proof.
    pose proof (Rdiv_pos _ _ Rlt_0_1 Rlt_0_2) as P. pose proof (Rhalf_sum 1) as Q.
    split; [exact (Rlt_le_incl _ _ P) | linarith].
  Qed.

  Lemma S_mid `{lem : ExcludedMiddle} `{ua : Univalence}
    (conv : forall a b t, X a -> X b -> 0 ≤ t -> t ≤ 1 -> X (Csegment a b t))
    (a b : C) (ha : X a) (hb : X b) : X (Cmid a b).
  Proof. exact (conv a b _ ha hb (fst half_le_1) (snd half_le_1)). Qed.

  (** The integral between two points of [X]. *)
  Definition seg_value `{lem : ExcludedMiddle} `{ua : Univalence}
    (conv : forall a b t, X a -> X b -> 0 ≤ t -> t ≤ 1 -> X (Csegment a b t))
    (hc : forall z, X z -> C_continuous_at f z)
    (a b : C) (ha : X a) (hb : X b) : C
    := (convex_segment_exists f X conv hc a b ha hb).1.

  Definition seg_spec `{lem : ExcludedMiddle} `{ua : Univalence}
    (conv : forall a b t, X a -> X b -> 0 ≤ t -> t ≤ 1 -> X (Csegment a b t))
    (hc : forall z, X z -> C_continuous_at f z)
    (a b : C) (ha : X a) (hb : X b)
    : has_segment_integral f a b (seg_value conv hc a b ha hb)
    := (convex_segment_exists f X conv hc a b ha hb).2.

  Lemma triangle_exists `{lem : ExcludedMiddle} `{ua : Univalence}
    (conv : forall a b t, X a -> X b -> 0 ≤ t -> t ≤ 1 -> X (Csegment a b t))
    (hc : forall z, X z -> C_continuous_at f z)
    (a b c : C) (ha : X a) (hb : X b) (hc' : X c)
    : {I : C & has_triangle_integral f a b c I}.
  Proof.
    exact (_; (_; (_; (_; (seg_spec conv hc a b ha hb, seg_spec conv hc b c hb hc',
                           seg_spec conv hc c a hc' ha, idpath))))).
  Qed.

  (** * 2. Splitting a triangle at its midpoints *)

  Theorem triangle_split `{lem : ExcludedMiddle} `{ua : Univalence}
    (conv : forall a b t, X a -> X b -> 0 ≤ t -> t ≤ 1 -> X (Csegment a b t))
    (hc : forall z, X z -> C_continuous_at f z)
    (a b c I : C) (ha : X a) (hb : X b) (hc' : X c)
    (hI : has_triangle_integral f a b c I)
    (mab := Cmid a b) (mbc := Cmid b c) (mca := Cmid c a)
    (Sab : X mab) (Sbc : X mbc) (Sca : X mca)
    (T1 T2 T3 T4 : C)
    (h1 : has_triangle_integral f a mab mca T1)
    (h2 : has_triangle_integral f mab b mbc T2)
    (h3 : has_triangle_integral f mca mbc c T3)
    (h4 : has_triangle_integral f mab mbc mca T4)
    : I = T1 + T2 + T3 + T4.
  Proof.
    destruct hI as [Iab [Ibc [Ica [[[iab ibc] ica] eI]]]].
    destruct h1 as [p1 [p2 [p3 [[[q1 q2] q3] e1]]]].
    destruct h2 as [r1 [r2 [r3 [[[s1 s2] s3] e2]]]].
    destruct h3 as [t1 [t2 [t3 [[[u1 u2] u3] e3]]]].
    destruct h4 as [v1 [v2 [v3 [[[w1 w2] w3] e4]]]].
    pose proof (fst half_le_1) as h0. pose proof (snd half_le_1) as h5.
    pose proof (segment_split f X conv hc a b _ _ _ _ ha hb h0 h5 q1 s1 iab) as Eab.
    pose proof (segment_split f X conv hc b c _ _ _ _ hb hc' h0 h5 s2 u2 ibc) as Ebc.
    pose proof (segment_split f X conv hc c a _ _ _ _ hc' ha h0 h5 u3 q3 ica) as Eca.
    pose proof (segment_reverse f X conv hc _ _ _ _ Sab Sca q2 w3) as R1.
    pose proof (segment_reverse f X conv hc _ _ _ _ Sbc Sab s3 w1) as R2.
    pose proof (segment_reverse f X conv hc _ _ _ _ Sca Sbc u1 w2) as R3.
    rewrite eI, e1, e2, e3, e4, Eab, Ebc, Eca, R1, R2, R3.
    cring_paths.
  Qed.
End Quarter.

Lemma Cmod_swap `{lem : ExcludedMiddle} `{ua : Univalence} (x y : C) : Cmod (x - y) = Cmod (y - x).
Proof.
  assert (e : x - y = - (y - x)) by cring_paths.
  rewrite e. exact (Cmod_neg _).
Qed.

(** * 3. One step down *)

Section Step.
  Context (f : C -> C) (X : C -> Type).

  Record GState `{lem : ExcludedMiddle} `{ua : Univalence} (e : R) := {
    ga : C; gb : C; gc : C; gI : C;
    gSa : X ga; gSb : X gb; gSc : X gc;
    gT : has_triangle_integral f ga gb gc gI;
    gsides : sides_le ga gb gc e }.

  Arguments ga {lem ua e} _. Arguments gb {lem ua e} _. Arguments gc {lem ua e} _.
  Arguments gI {lem ua e} _.
  Arguments Build_GState {lem ua} e _ _ _ _ _ _ _ _ _.

  (** One of the four parts carries a quarter of the integral. *)
  Lemma quarter_step `{lem : ExcludedMiddle} `{ua : Univalence}
    (conv : forall a b t, X a -> X b -> 0 ≤ t -> t ≤ 1 -> X (Csegment a b t))
    (hc : forall z, X z -> C_continuous_at f z)
    (e : R) (s : GState e)
    : {s' : GState (e / 2) & prod (Cmod (ga s' - ga s) ≤ e) (Cmod (gI s) ≤ 4 * Cmod (gI s'))}.
  Proof.
    destruct s as [a b c I Sa Sb Sc T [[sab sbc] sca]]. cbn [ga gI].
    pose proof (S_mid X conv a b Sa Sb) as Sab.
    pose proof (S_mid X conv b c Sb Sc) as Sbc.
    pose proof (S_mid X conv c a Sc Sa) as Sca.
    destruct (triangle_exists f X conv hc a _ _ Sa Sab Sca) as [T1 h1].
    destruct (triangle_exists f X conv hc _ b _ Sab Sb Sbc) as [T2 h2].
    destruct (triangle_exists f X conv hc _ _ c Sca Sbc Sc) as [T3 h3].
    destruct (triangle_exists f X conv hc _ _ _ Sab Sbc Sca) as [T4 h4].
    pose proof (triangle_split f X conv hc a b c I Sa Sb Sc T Sab Sbc Sca T1 T2 T3 T4 h1 h2 h3 h4)
      as E.
    assert (sba : Cmod (b - a) ≤ e) by (rewrite Cmod_swap; exact sab).
    assert (scb : Cmod (c - b) ≤ e) by (rewrite Cmod_swap; exact sbc).
    assert (sac : Cmod (a - c) ≤ e) by (rewrite Cmod_swap; exact sca).
    assert (He : 0 ≤ e) by exact (Rle_trans _ _ _ (Cmod_nonneg _) sab).
    pose proof Rlt_0_2 as P2.
    assert (Hhe : e / 2 ≤ e).
    { pose proof (Rhalf_sum e) as S0.
      pose proof (Rmult_le_pos _ _ He (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))) as P. linarith. }
    pose (mp := fun x y z (h : Cmod (x - y) ≤ e) (p : z = C_of_R (1 / 2) * (x - y))
                => half_mod x y z e p h).
    assert (s1 : sides_le a (Cmid a b) (Cmid c a) (e / 2)).
    { refine (mp _ _ _ sab _, mp _ _ _ sbc _, mp _ _ _ sca _);
        apply path_C; unfold Cmid, Csegment; cbn; cfield_lra. }
    assert (s2 : sides_le (Cmid a b) b (Cmid b c) (e / 2)).
    { refine (mp _ _ _ sab _, mp _ _ _ sbc _, mp _ _ _ sca _);
        apply path_C; unfold Cmid, Csegment; cbn; cfield_lra. }
    assert (s3 : sides_le (Cmid c a) (Cmid b c) c (e / 2)).
    { refine (mp _ _ _ sab _, mp _ _ _ sbc _, mp _ _ _ sca _);
        apply path_C; unfold Cmid, Csegment; cbn; cfield_lra. }
    assert (s4 : sides_le (Cmid a b) (Cmid b c) (Cmid c a) (e / 2)).
    { refine (mp _ _ _ sac _, mp _ _ _ sba _, mp _ _ _ scb _);
        apply path_C; unfold Cmid, Csegment; cbn; cfield_lra. }
    assert (d2 : Cmod (Cmid a b - a) ≤ e).
    { refine (Rle_trans _ _ _ (mp _ _ _ sba _) Hhe).
      apply path_C; unfold Cmid, Csegment; cbn; cfield_lra. }
    assert (d3 : Cmod (Cmid c a - a) ≤ e).
    { refine (Rle_trans _ _ _ (mp _ _ _ sca _) Hhe).
      apply path_C; unfold Cmid, Csegment; cbn; cfield_lra. }
    assert (d1 : Cmod (a - a) ≤ e) by (rewrite Cmod_sub_self; exact He).
    destruct (Rle_lt_dec (Cmod I) (4 * Cmod T1)) as [c1 | c1].
    { exact (Build_GState _ a _ _ T1 Sa Sab Sca h1 s1; (d1, c1)). }
    destruct (Rle_lt_dec (Cmod I) (4 * Cmod T2)) as [c2 | c2].
    { exact (Build_GState _ _ b _ T2 Sab Sb Sbc h2 s2; (d2, c2)). }
    destruct (Rle_lt_dec (Cmod I) (4 * Cmod T3)) as [c3 | c3].
    { exact (Build_GState _ _ _ c T3 Sca Sbc Sc h3 s3; (d3, c3)). }
    refine (Build_GState _ _ _ _ T4 Sab Sbc Sca h4 s4; (d2, _)).
    pose proof (Cmod_triangle (T1 + T2 + T3) T4) as t1.
    pose proof (Cmod_triangle (T1 + T2) T3) as t2.
    pose proof (Cmod_triangle T1 T2) as t3.
    rewrite <- E in t1.
    change (Cmod I ≤ 4 * Cmod T4). linarith.
  Qed.
End Step.

(** Global, so that they hold after the section, which adds its
    hypotheses in front where a constant uses them. *)
#[global] Arguments ga {f X lem ua e} _. #[global] Arguments gb {f X lem ua e} _.
#[global] Arguments gc {f X lem ua e} _. #[global] Arguments gI {f X lem ua e} _.
#[global] Arguments gSa {f X lem ua e} _. #[global] Arguments gSb {f X lem ua e} _.
#[global] Arguments gSc {f X lem ua e} _.
#[global] Arguments gT {f X lem ua e} _. #[global] Arguments gsides {f X lem ua e} _.
#[global] Arguments Build_GState f X {lem ua} e _ _ _ _ _ _ _ _ _.
