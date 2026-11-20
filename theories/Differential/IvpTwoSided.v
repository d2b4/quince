(** Uniqueness on both sides of the initial time: for [f] Lipschitz in [x] on all of
    [[a, b] × Rⁿ], two solutions of [x' = f (t, x)] on [[a, b]] that agree at an inner time
    [t₀] agree on all of [[a, b]] ([ivp_unique_on]).

    Differential/PicardDependence's [ivp_unique_lipschitz] runs forward from the left end of
    the interval. After [t₀] it applies to the restriction to [[t₀, b]]
    ([solves_ivp_on_forward]). Before [t₀] the reflected curve [s ↦ X (-s)] solves
    [y' = -f (-s, y)] ([reflect_field]) on [[-t₀, -a]] with the same initial value
    ([solves_ivp_reflect]), and the reflected field is continuous and Lipschitz with the
    same constant, so the forward result applies to it.

    Written here, following G. Teschl, *Ordinary Differential Equations and Dynamical
    Systems*, the author's preliminary version of the AMS book (preface dated April 2012):
    the case [f = g], [x₀ = y₀] of Theorem 2.8, (2.40), p. 43, whose bound in [|t - t₀|]
    holds on both sides of [t₀], for a field Lipschitz on all of [[a, b] × Rⁿ]. The reflection
    is Teschl's remark after Theorem 6.1, p. 190: replacing [f] by [-f] replaces [Φ (t, x)] by
    [Φ (-t, x)].

    Contents:
    1. The reflected field
    2. Restricted and reflected solutions
    3. Uniqueness on both sides
    4. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedRing CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives ChainRule.
From Quince.Topology Require Import RealMetric InnerNorm Hilbert.
From Quince.Differential Require Import PicardMap PicardBounds PicardDependence PicardGlobal.

Local Open Scope hierarchy_scope.

(** * 1. The reflected field *)

(** [y' = -f (-t, y)], the equation the reflected curve [t ↦ X (-t)] solves. *)
Definition reflect_field {n : nat} (f : R -> fvec (R := R) n -> fvec (R := R) n)
  : R -> fvec (R := R) n -> fvec (R := R) n
  := fun t y => - f (- t) y.

Section TwoSided.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}.

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  Lemma neg_minus_neg (u v : V) : - u - - v = - (u - v).
  Proof.
    apply path_forall. intro i.
    change (- u i + - - v i = - (u i + - v i)). cring_paths.
  Qed.

  Lemma reflect_field_diff (f : R -> V -> V) (t : R) (y z : V)
    : nV (reflect_field f t y - reflect_field f t z) = nV (f (- t) y - f (- t) z).
  Proof. unfold reflect_field. rewrite neg_minus_neg. exact (inner_norm_neg dot _). Qed.

  Lemma iscontinuousfield_reflect (f : R -> V -> V) (cf : IsContinuousField f)
    : IsContinuousField (reflect_field f).
  Proof.
    intros t y e pe. pose proof (cf (- t) y e pe) as c. strip_truncations.
    destruct c as [r [pr hr]].
    refine (tr (r; (pr, fun s z hs hz => _))).
    unfold reflect_field. rewrite neg_minus_neg, (inner_norm_neg dot).
    refine (hr (- s) z _ hz). rewrite Rdist_opp. exact hs.
  Qed.

  Lemma reflect_field_lipschitz (f : R -> V -> V) (L a b : R)
      (hL : forall t y z, a ≤ t -> t ≤ b -> nV (f t y - f t z) ≤ L * nV (y - z))
    : forall t y z, - b ≤ t -> t ≤ - a
      -> nV (reflect_field f t y - reflect_field f t z) ≤ L * nV (y - z).
  Proof.
    intros t y z t1 t2. rewrite reflect_field_diff. apply hL; linarith.
  Qed.

  (** * 2. Restricted and reflected solutions *)

  Lemma solves_ivp_on_forward (f : R -> V -> V) (a b t0 : R) (x0 : V) (X : R -> V)
      (h0 : a ≤ t0) (hX : solves_ivp_on f a b t0 x0 X)
    : solves_ivp f t0 b x0 X.
  Proof.
    refine (fst hX, fun t i t1 t2 => snd hX t i _ t2). linarith.
  Qed.

  Lemma solves_ivp_reflect (f : R -> V -> V) (a b t0 : R) (x0 : V) (X : R -> V)
      (h0 : t0 ≤ b) (hX : solves_ivp_on f a b t0 x0 X)
    : solves_ivp (reflect_field f) (- t0) (- a) x0 (fun s => X (- s)).
  Proof.
    split.
    - cbn. rewrite Ropp_involutive. exact (fst hX).
    - intros t i t1 t2.
      refine (derivable_pt_lim_reflect (fun s => X s i) t _ (snd hX (- t) i _ _)); linarith.
  Qed.

  (** * 3. Uniqueness on both sides *)

  (** Two solutions through [(t₀, x₀)] agree on all of [[a, b]], before and after [t₀]. *)
  Theorem ivp_unique_on (a b : R) (f : R -> V -> V) (cf : IsContinuousField f)
      (L : R) (L0 : 0 ≤ L)
      (hL : forall t y z, a ≤ t -> t ≤ b -> nV (f t y - f t z) ≤ L * nV (y - z))
      (t0 : R) (ht1 : a ≤ t0) (ht2 : t0 ≤ b) (x0 : V) (X Y : R -> V)
      (hX : solves_ivp_on f a b t0 x0 X) (hY : solves_ivp_on f a b t0 x0 Y)
      (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : X t = Y t.
  Proof.
    destruct (Rle_lt_dec t0 t) as [h | h].
    - refine (ivp_unique_lipschitz t0 b ht2 f cf L L0 (fun s y z s1 s2 => hL s y z _ s2) x0 X Y
                (solves_ivp_on_forward f a b t0 x0 X ht1 hX)
                (solves_ivp_on_forward f a b t0 x0 Y ht1 hY) t h t2).
      linarith.
    - assert (r1 : - t0 ≤ - a) by linarith.
      pose proof (ivp_unique_lipschitz (- t0) (- a) r1 (reflect_field f)
                    (iscontinuousfield_reflect f cf) L L0
                    (fun s y z s1 s2 => reflect_field_lipschitz f L a b hL s y z (ltac:(linarith)) s2)
                    x0 _ _ (solves_ivp_reflect f a b t0 x0 X ht2 hX)
                    (solves_ivp_reflect f a b t0 x0 Y ht2 hY) (- t) ltac:(linarith) ltac:(linarith))
        as k.
      cbn in k. rewrite Ropp_involutive in k. exact k.
  Qed.

End TwoSided.

(** * 4. Examples *)

(** The reflected field of an autonomous field is its negative, at every time. *)
Example reflect_field_autonomous {n : nat} (g : fvec (R := R) n -> fvec (R := R) n) (t : R)
    (y : fvec (R := R) n)
  : reflect_field (fun _ => g) t y = - g y
  := idpath.
