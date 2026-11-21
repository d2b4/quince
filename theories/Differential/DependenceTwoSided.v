(** Lipschitz dependence from any initial time, on both sides of it: two solutions [X] and
    [Y] of [x' = f (t, x)] on [[c, d]], with [‖f (t, X t) - f (t, Y t)‖ ≤ L ‖X t - Y t‖] there
    and [L > 0], satisfy [‖X t - Y t‖ ≤ ‖X τ - Y τ‖ e^{L |t - τ|}] for all [t] and [τ] in
    [[c, d]] ([dependence_two_sided]).

    After [τ] this is Differential/PicardPerturb's bound with [g = f] on [[τ, d]]; before
    [τ] the same bound for the reflected curves [u ↦ X (-u)], [u ↦ Y (-u)], which solve
    [y' = -f (-u, y)] (Differential/IvpTwoSided) on [[-τ, -c]].

    Written here, following G. Teschl, *Ordinary Differential Equations and Dynamical
    Systems*, the author's preliminary version of the AMS book (preface dated April 2012),
    (2.43), p. 44, with the initial time [τ] anywhere in [[c, d]] and [L] a Lipschitz bound
    along the two graphs only, as in Teschl's proof of Theorem 2.8, p. 43.

    Contents:
    1. Both sides of the initial time
    2. Example

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Exp Derivatives.
From Quince.Topology Require Import InnerNorm.
From Quince.Differential Require Import PicardBounds PicardPerturb IvpTwoSided.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

Section TwoSided.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}.

  Local Notation V := (fvec (R := R) n).
  Local Notation nV := (inner_norm (dot (n := n))).

  (** * 1. Both sides of the initial time *)

  (** Teschl's (2.43) from the initial time [τ], for [t] before or after it. *)
  Theorem dependence_two_sided (f : R -> V -> V) (c d : R) (X Y : R -> V)
      (hX : forall t i, c ≤ t -> t ≤ d -> derivable_pt_lim (fun s => X s i) t (f t (X t) i))
      (hY : forall t i, c ≤ t -> t ≤ d -> derivable_pt_lim (fun s => Y s i) t (f t (Y t) i))
      (L : R) (L0 : 0 < L)
      (hL : forall t, c ≤ t -> t ≤ d -> nV (f t (X t) - f t (Y t)) ≤ L * nV (X t - Y t))
      (tau : R) (ct : c ≤ tau) (td : tau ≤ d) (t : R) (t1 : c ≤ t) (t2 : t ≤ d)
    : nV (X t - Y t) ≤ nV (X tau - Y tau) * exp (L * Rabs (t - tau)).
  Proof.
    destruct (Rle_lt_dec tau t) as [h | h].
    - assert (p : 0 ≤ t - tau) by linarith. rewrite (Rabs_pos_eq _ p).
      assert (sX : solves_ivp f tau d (X tau) X)
        by exact (idpath, fun s i s1 s2 => hX s i (Rle_trans _ _ _ ct s1) s2).
      assert (sY : solves_ivp f tau d (Y tau) Y)
        by exact (idpath, fun s i s1 s2 => hY s i (Rle_trans _ _ _ ct s1) s2).
      exact (perturbation_dependence_same tau d td f (X tau) (Y tau) X Y sX sY L L0
               (fun s s1 s2 => hL s (Rle_trans _ _ _ ct s1) s2) t h t2).
    - assert (p : t - tau < 0) by linarith. rewrite (Rabs_left _ p).
      pose proof (solves_ivp_reflect f c d tau (X tau) X td (idpath, hX)) as rX.
      pose proof (solves_ivp_reflect f c d tau (Y tau) Y td (idpath, hY)) as rY.
      assert (hc : - tau ≤ - c) by linarith.
      assert (hL' : forall u, - tau ≤ u -> u ≤ - c
                -> nV (reflect_field f u (X (- u)) - reflect_field f u (Y (- u)))
                   ≤ L * nV (X (- u) - Y (- u))).
      { intros u u1 u2. rewrite reflect_field_diff. apply hL; linarith. }
      assert (m1 : - tau ≤ - t) by linarith. assert (m2 : - t ≤ - c) by linarith.
      pose proof (perturbation_dependence_same (- tau) (- c) hc (reflect_field f) (X tau) (Y tau)
                    _ _ rX rY L L0 hL' (- t) m1 m2) as k.
      cbn beta in k. rewrite !Ropp_involutive in k.
      assert (e : - t + tau = - (t - tau)) by cring_paths. rewrite e in k. exact k.
  Qed.

  (** * 2. Example *)

  (** Two solutions that meet at [τ] are at distance at most [0] on all of [[c, d]]. *)
  Example dependence_two_sided_meet (f : R -> V -> V) (c d : R) (X Y : R -> V)
      (hX : forall t i, c ≤ t -> t ≤ d -> derivable_pt_lim (fun s => X s i) t (f t (X t) i))
      (hY : forall t i, c ≤ t -> t ≤ d -> derivable_pt_lim (fun s => Y s i) t (f t (Y t) i))
      (L : R) (L0 : 0 < L)
      (hL : forall t, c ≤ t -> t ≤ d -> nV (f t (X t) - f t (Y t)) ≤ L * nV (X t - Y t))
      (tau : R) (ct : c ≤ tau) (td : tau ≤ d) (meet : X tau = Y tau)
      (t : R) (t1 : c ≤ t) (t2 : t ≤ d)
    : nV (X t - Y t) ≤ 0.
  Proof.
    pose proof (dependence_two_sided f c d X Y hX hY L L0 hL tau ct td t t1 t2) as k.
    assert (z : X tau - Y tau = 0).
    { rewrite meet. apply path_forall. intro i. change (Y tau i + - Y tau i = 0). cring_paths. }
    rewrite z, (inner_norm_zero dot) in k.
    assert (e : 0 * exp (L * Rabs (t - tau)) = 0) by cring_paths. rewrite e in k. exact k.
  Qed.

End TwoSided.
