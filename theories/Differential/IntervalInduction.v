(** Continuous induction on an interval. A property [A] of reals that holds at [t₀], spreads
    from each [t ∈ [t₀, d)] where it holds to some [[t, t + h]], and holds at [t] whenever it
    holds on [[t₀, t)], holds on all of [[t₀, d]] ([interval_induction]). The least upper
    bound [b] of the [s] up to which [A] holds has [A] below it (a failure at [s < b] would
    make [s] an upper bound), so at [b], and the step would carry it past [b] unless [b = d].
    Reflecting the line gives the same on [[c, t₀]] ([interval_induction_back]). A continuous
    real function that vanishes at points arbitrarily near [t] vanishes at [t]
    ([zero_of_near]); this is the closing step when [A t] says that two continuous functions
    agree.

    Written here, for G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the
    author's preliminary version of the AMS book (preface dated April 2012), Theorem 2.2,
    p. 38, whose solution is "unique": two solutions agree near each point where they agree,
    and this file spreads that agreement over an interval.

    Contents:
    1. Forward
    2. Backward
    3. Closing
    4. Example

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Derived Inequalities Abs Dist MinMax Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.

Local Open Scope hierarchy_scope.

(** * 1. Forward *)

Section Forward.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} (A : R -> Type)
    `{hA : forall t, IsHProp (A t)}.

  Theorem interval_induction (t0 d : R) (t0d : t0 ≤ d) (start : A t0)
      (step : forall t, t0 ≤ t -> t < d -> A t
              -> merely {h : R & (0 < h) * (forall s, t ≤ s -> s ≤ t + h -> s ≤ d -> A s)}%type)
      (close : forall t, t0 < t -> t ≤ d -> (forall s, t0 ≤ s -> s < t -> A s) -> A t)
    : forall t, t0 ≤ t -> t ≤ d -> A t.
  Proof.
    set (S := fun s : R => Build_HProp
                (merely ((t0 ≤ s) * (s ≤ d) * (forall u, t0 ≤ u -> u ≤ s -> A u))%type)).
    assert (S0 : S t0).
    { refine (tr ((Rle_refl _, t0d), fun u u0 u1 => _)).
      rewrite (Rle_antisym _ _ u1 u0). exact start. }
    assert (bd : bound S).
    { refine (tr (d; fun u hu => _)). refine (Trunc_rec _ hu). intros [[_ u1] _]. exact u1. }
    destruct (completeness S bd (tr (t0; S0))) as [b hb].
    pose proof (fst hb t0 S0) as b0.
    assert (b1 : b ≤ d).
    { refine (snd hb d _). intros u hu. refine (Trunc_rec _ hu). intros [[_ u1] _]. exact u1. }
    assert (below : forall s, t0 ≤ s -> s < b -> A s).
    { intros s s0 sb.
      destruct (LEM (A s) _) as [a | na]; [exact a |]. apply Empty_rec.
      assert (ub : is_upper_bound S s).
      { intros u hu. refine (Trunc_rec _ hu). intros [[u0 u1] hP].
        destruct (Rle_lt_dec u s) as [us | su]; [exact us |].
        destruct (na (hP s s0 (Rlt_le_incl _ _ su))). }
      pose proof (snd hb s ub). linarith. }
    assert (Ab : A b).
    { destruct (Rle_lt_dec b t0) as [h | h].
      - rewrite (Rle_antisym _ _ h b0). exact start.
      - exact (close b h b1 below). }
    assert (all : forall u, t0 ≤ u -> u ≤ b -> A u).
    { intros u u0 u1. destruct (Rle_lt_dec b u) as [h | h].
      - rewrite (Rle_antisym _ _ u1 h). exact Ab.
      - exact (below u u0 h). }
    intros t t1 t2.
    destruct (Rle_lt_dec t b) as [tb | bt]; [exact (all t t1 tb) |].
    apply Empty_rec.
    assert (bd' : b < d) by linarith.
    refine (Trunc_rec _ (step b b0 bd' Ab)). intros [h [ph hh]].
    set (b' := Rmin (b + h) d).
    assert (Sb' : S b').
    { refine (tr ((_, Rmin_r _ _), fun u u0 u1 => _)).
      - pose proof (Rmin_glb (b + h) d b ltac:(linarith) ltac:(linarith)). unfold b'. linarith.
      - destruct (Rle_lt_dec u b) as [ub | bu]; [exact (all u u0 ub) |].
        exact (hh u (Rlt_le_incl _ _ bu) (Rle_trans _ _ _ u1 (Rmin_l _ _))
                 (Rle_trans _ _ _ u1 (Rmin_r _ _))). }
    pose proof (fst hb b' Sb') as k.
    pose proof (Rmin_glb_lt (b + h) d b ltac:(linarith) bd') as k2. unfold b' in k. linarith.
  Qed.

End Forward.

(** * 2. Backward *)

Section Backward.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} (A : R -> Type)
    `{hA : forall t, IsHProp (A t)}.

  Corollary interval_induction_back (c t0 : R) (ct0 : c ≤ t0) (start : A t0)
      (step : forall t, c < t -> t ≤ t0 -> A t
              -> merely {h : R & (0 < h) * (forall s, t - h ≤ s -> s ≤ t -> c ≤ s -> A s)}%type)
      (close : forall t, c ≤ t -> t < t0 -> (forall s, t < s -> s ≤ t0 -> A s) -> A t)
    : forall t, c ≤ t -> t ≤ t0 -> A t.
  Proof.
    assert (nn : forall s, A (- - s) -> A s) by (intros s a; rewrite Ropp_involutive in a; exact a).
    assert (st : A (- - t0)) by (rewrite Ropp_involutive; exact start).
    assert (ct : - t0 ≤ - c) by linarith.
    pose proof (interval_induction (fun s => A (- s)) (- t0) (- c) ct st) as k.
    intros t t1 t2. apply nn. refine (k _ _ (- t) _ _).
    - intros u s0 s1 a. refine (Trunc_functor (-1) _ (step (- u) _ _ a)).
      + intros [h [ph hh]]. refine (h; (ph, fun s u0 u1 u2 => hh (- s) _ _ _)); linarith.
      + linarith.
      + linarith.
    - intros u s0 s1 hb.
      refine (close (- u) _ _ (fun s u0 u1 => nn s (hb (- s) _ _))); linarith.
    - linarith.
    - linarith.
  Qed.

End Backward.

(** * 3. Closing *)

Lemma zero_of_near `{lem : ExcludedMiddle} `{ua : Univalence} (phi : R -> R) (t : R)
    (hc : continuity_pt phi t)
    (hn : forall d, 0 < d -> merely {s : R & (Rdist s t < d) * (phi s = 0)}%type)
  : phi t = 0.
Proof.
  destruct (Rle_lt_dec (Rabs (phi t)) 0) as [h | h].
  - exact (Rabs_eq_0 _ (Rle_antisym _ _ h (Rabs_pos _))).
  - refine (Trunc_rec _ (continuity_pt_full phi t hc _ h)). intros [d [pd hd]].
    refine (Trunc_rec _ (hn d pd)). intros [s [hs e]].
    pose proof (hd s hs) as k. rewrite e in k. unfold Rdist in k.
    rewrite <- Rabs_Ropp in k. assert (e2 : - (0 - phi t) = phi t) by cring_paths.
    rewrite e2 in k. apply Empty_rec. linarith.
Qed.

(** * 4. Example *)

(** [t ≤ d] holds on [[t₀, d]] by induction: it spreads by [h = d - t] and closes trivially. *)
Example interval_induction_le `{lem : ExcludedMiddle} `{ua : Univalence} (t0 d : R)
    (t0d : t0 ≤ d) (t : R) (t1 : t0 ≤ t) (t2 : t ≤ d)
  : t ≤ d.
Proof.
  refine (interval_induction (fun s => s ≤ d) t0 d t0d t0d
            (fun s _ sd _ => tr (d - s; (_, fun u _ _ ud => ud)))
            (fun s _ sd _ => sd) t t1 t2).
  linarith.
Qed.
