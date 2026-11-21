(** Dependence on the field: solutions [X] of [x' = f (t, x)], [X a = x₀], and [Y] of
    [y' = g (t, y)], [Y a = y₀], on [[a, b]] satisfy
    [‖X t - Y t‖ ≤ ‖x₀ - y₀‖ e^{L (t - a)} + (M/L) (e^{L (t - a)} - 1)]
    ([perturbation_dependence]), when [‖f (t, X t) - f (t, Y t)‖ ≤ L ‖X t - Y t‖] and
    [‖f (t, Y t) - g (t, Y t)‖ ≤ M] there, with [L > 0].

    The derivative [f (s, X s) - g (s, Y s)] of [X - Y] has norm at most
    [L ‖X s - Y s‖ + M], so Differential/CurveNormBound's increment bound gives
    [‖X t - Y t‖ ≤ ‖x₀ - y₀‖ + L ∫ₐᵗ ‖X - Y‖ + M (t - a)] ([perturb_dist_le]), without a
    factor [n]; Differential/PicardDependence's [ext_dist] makes [‖X - Y‖] continuous on [R].
    Analysis/Gronwall's affine case finishes.

    Original; G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the author's
    preliminary version of the AMS book (preface dated April 2012), section 2.4, Theorem 2.8,
    (2.39)–(2.41), p. 43, forward from [t₀ = a] on [[a, b]]. Teschl's [L] and [M] are suprema
    over a set [V] containing both graphs, of [|f (t, x) - f (t, y)| / |x - y|] and of
    [|f (t, x) - g (t, x)|]; here only the two bounds along the graphs that the proof uses are
    assumed, which any such [V] gives, and no continuity of [f] or [g]. Teschl's (2.40)
    divides by [L], so [L > 0] is assumed; a larger [L] is again a bound.

    Contents:
    1. The integral inequality
    2. Dependence on the field
    3. Example

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Exp Derivatives Primitive Gronwall.
From Quince.Topology Require Import InnerNorm.
From Quince.Differential Require Import PicardBounds PicardUnique PicardDependence
  CurveNormBound.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

Section PicardPerturb.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (a b : R) (hab : a ≤ b).

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  Context (f g : R -> V -> V) (x0 y0 : V) (X Y : R -> V)
    (hX : solves_ivp f a b x0 X) (hY : solves_ivp g a b y0 Y) (L M : R)
    (hL : forall t, a ≤ t -> t ≤ b -> nV (f t (X t) - f t (Y t)) ≤ L * nV (X t - Y t))
    (hM : forall t, a ≤ t -> t ≤ b -> nV (f t (Y t) - g t (Y t)) ≤ M).

  Local Notation xX := (sol_cmap a b hab f x0 X hX).
  Local Notation xY := (sol_cmap a b hab g y0 Y hY).
  Local Notation E := (ext_dist a b hab xX xY).
  Local Notation cE := (ext_dist_continuous a b hab xX xY).

  (** * 1. The integral inequality *)

  Lemma perturb_dist_le (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : E t ≤ nV (x0 - y0) + L * primitive E cE a t + M * (t - a).
  Proof.
    rewrite (ext_dist_at a b hab xX xY t t1 t2).
    change (nV (X t - Y t) ≤ nV (x0 - y0) + L * primitive E cE a t + M * (t - a)).
    assert (hd : forall s i, a ≤ s -> s ≤ t
                 -> derivable_pt_lim (fun r => (X r - Y r) i) s ((f s (X s) - g s (Y s)) i)).
    { intros s i s1 s2. pose proof (Rle_trans _ _ _ s2 t2) as s3.
      exact (derivable_pt_lim_minus _ _ s _ _ (snd hX s i s1 s3) (snd hY s i s1 s3)). }
    assert (hphi : forall s, a ≤ s -> s ≤ t
                   -> derivable_pt_lim (fun s => L * primitive E cE a s + M * s) s
                        (L * E s + M * 1)).
    { intros s _ _.
      exact (derivable_pt_lim_plus _ _ s _ _
               (derivable_pt_lim_scal L _ s _ (derivable_pt_lim_primitive E cE a s))
               (derivable_pt_lim_scal M _ s _ (derivable_pt_lim_id s))). }
    assert (hb : forall s, a ≤ s -> s ≤ t -> nV (f s (X s) - g s (Y s)) ≤ L * E s + M * 1).
    { intros s s1 s2. pose proof (Rle_trans _ _ _ s2 t2) as s3.
      rewrite (ext_dist_at a b hab xX xY s s1 s3).
      change (nV (f s (X s) - g s (Y s)) ≤ L * nV (X s - Y s) + M * 1).
      assert (e : f s (X s) - g s (Y s)
                  = (f s (X s) - f s (Y s)) + (f s (Y s) - g s (Y s))).
      { apply path_forall. intro i.
        change (f s (X s) i + - g s (Y s) i
                = (f s (X s) i + - f s (Y s) i) + (f s (Y s) i + - g s (Y s) i)).
        cring_paths. }
      rewrite e. refine (Rle_trans _ _ _ (inner_norm_triangle dot _ _) _).
      pose proof (hL s s1 s3). pose proof (hM s s1 s3). linarith. }
    pose proof (curve_increment_norm_le (fun s => X s - Y s) (fun s => f s (X s) - g s (Y s))
                  _ _ a t t1 hd hphi hb) as k.
    cbn beta in k. rewrite (primitive_a E cE a), (fst hX), (fst hY) in k.
    assert (e : X t - Y t = (x0 - y0) + ((X t - Y t) - (x0 - y0))).
    { apply path_forall. intro i.
      change (X t i + - Y t i = (x0 i + - y0 i) + ((X t i + - Y t i) + - (x0 i + - y0 i))).
      cring_paths. }
    rewrite e. refine (Rle_trans _ _ _ (inner_norm_triangle dot _ _) _). linarith.
  Qed.

  (** * 2. Dependence on the field *)

  (** Teschl's (2.40), forward from [t₀ = a]. *)
  Theorem perturbation_dependence (L0 : 0 < L) (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : nV (X t - Y t)
      ≤ nV (x0 - y0) * exp (L * (t - a)) + M / L * (exp (L * (t - a)) - 1).
  Proof.
    pose proof (gronwall_affine E cE a b (nV (x0 - y0)) L M L0 perturb_dist_le t t1 t2) as k.
    rewrite (ext_dist_at a b hab xX xY t t1 t2) in k. exact k.
  Qed.

End PicardPerturb.

(** * 3. Example *)

(** With [g = f] and [M = 0], the bound is Teschl's (2.43), with [L] Lipschitz along the two
    graphs only. *)
Example perturbation_dependence_same `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (a b : R) (hab : a ≤ b) (f : R -> fvec (R := R) n -> fvec (R := R) n)
    (x0 y0 : fvec (R := R) n) (X Y : R -> fvec (R := R) n) (hX : solves_ivp f a b x0 X)
    (hY : solves_ivp f a b y0 Y) (L : R) (L0 : 0 < L)
    (hL : forall t, a ≤ t -> t ≤ b
          -> inner_norm dot (f t (X t) - f t (Y t)) ≤ L * inner_norm dot (X t - Y t))
    (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
  : inner_norm dot (X t - Y t) ≤ inner_norm dot (x0 - y0) * exp (L * (t - a)).
Proof.
  assert (hM : forall s, a ≤ s -> s ≤ b -> inner_norm dot (f s (Y s) - f s (Y s)) ≤ 0).
  { intros s _ _. assert (z : f s (Y s) - f s (Y s) = 0).
    { apply path_forall. intro i. change (f s (Y s) i + - f s (Y s) i = 0). cring_paths. }
    rewrite z, (inner_norm_zero dot). exact (Rle_refl 0). }
  pose proof (perturbation_dependence a b hab f f x0 y0 X Y hX hY L 0 hL hM L0 t t1 t2) as k.
  assert (e : 0 / L * (exp (L * (t - a)) - 1) = 0)
    by (cfield_paths; intro z; rewrite z in L0; exact (Rlt_irrefl _ L0)).
  rewrite e in k. linarith.
Qed.
