(** The open mapping theorem, first half: for a surjective linear map
    [T] from a normed space [V] onto a Banach space [W], Baire's theorem
    gives a ball [B(0, e)] of [W] each point of which is approximated,
    as closely as asked, by images [T v] of vectors of norm at most
    some [M] ([open_mapping_closure]).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), the proof of 6.81 (Open Mapping Theorem),
    pp. 186–187, to the displayed 6.82. Axler covers [W] by the sets
    [k T(B)], applies Baire's theorem to their closures, and translates
    the ball found by a point [T g] to a ball about [0]. Here the closed
    sets are [image_closure T n], the points [w] approximated by [T v]
    with [‖v‖ ≤ n] ([closed_image_closure]), which cover [W] since [T]
    is onto ([image_closure_cover]); a ball [B(x, e)] in one of them
    gives the approximation of every [w] of norm [< e] with [‖v‖ ≤ 2n],
    from the approximations of [w + x] and [x] ([ball_in_image_closure]).
    Axler then rescales to the unit ball; this file stops before. The
    scalars are any ring with an absolute value; [T] needs to be linear
    and onto, not bounded, and [V] need not be complete. Baire's theorem
    takes dependent choice at [nat * (W * R)] and excluded middle, which
    also decides whether the approximation exists.

    Contents:
    1. The closures of the images of balls
    2. A ball in one of them
    3. The theorem
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import DependentChoice.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Laws.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import Compact.
From Quince.Topology Require Import CompleteMetric.
From Quince.Topology Require Import Baire.
From Quince.Functional Require Import Normed.

Local Open Scope hierarchy_scope.

Section OpenMappingBaire.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {V W : Type} `{Plus V, Zero V, Neg V, Scalar K V} `{Plus W, Zero W, Neg W, Scalar K W}
    (nV : V -> R) (nW : W -> R) `{!IsNormedModule V abs nV} `{!IsNormedModule W abs nW}.

  #[local] Instance open_W : Open W := open_metric (norm_dist nW).

  (** * 1. The closures of the images of balls *)

  (** The points of [W] approximated by images of vectors of norm at
      most [n]: the closure of [T(n B)]. *)
  Definition image_closure `{ua : Univalence} (T : V -> W) (n : nat) : W -> HProp
    := fun w => Build_HProp (forall e : R, 0 < e
                               -> merely {v : V & prod (nV v ≤ INR n) (nW (w - T v) < e)}).

  (** Every [w] of norm below [e] is approximated by images of vectors of
      norm at most [M]. *)
  Definition approx_on_ball (T : V -> W) (M e : R) : Type
    := forall w, nW w < e -> forall eps, 0 < eps
       -> merely {v : V & prod (nV v ≤ M) (nW (w - T v) < eps)}.

  (** Outside the closure, some [e] is not reached; the ball of radius
      [e / 2] stays outside. *)
  Lemma closed_image_closure `{lem : ExcludedMiddle} `{ua : Univalence} (T : V -> W) (n : nat)
    : closed (image_closure T n).
  Proof.
    unfold closed. apply (snd (open_metric_iff (norm_dist nW) _)). intros w nw. cbn in nw.
    destruct (LEM (merely {e : R & prod (0 < e)
                     (~ merely {v : V & prod (nV v ≤ INR n) (nW (w - T v) < e)})}) _) as [y | no].
    - strip_truncations. destruct y as [e [he ne]].
      assert (h2 : 0 < e / 2) by (apply Rdiv_pos; [exact he | exact Rlt_0_2]).
      refine (tr (e / 2; (h2, _))).
      intros z hz cz. apply ne. pose proof (cz (e / 2) h2) as a. strip_truncations.
      destruct a as [v [hv1 hv2]]. refine (tr (v; (hv1, _))).
      pose proof (normed_minus_split abs nW w z (T v)). unfold ball, norm_dist in hz; cbn in hz.
      linarith.
    - apply Empty_rec, nw. intros e he.
      destruct (LEM (merely {v : V & prod (nV v ≤ INR n) (nW (w - T v) < e)}) _) as [a | na];
        [exact a |].
      apply Empty_rec, no, tr. exact (e; (he, na)).
  Qed.

  Lemma image_closure_cover `{ua : Univalence} (T : V -> W)
    (sT : forall w, merely {v : V & T v = w}) (w : W)
    : merely {n : nat & image_closure T n w}.
  Proof.
    pose proof (sT w) as s. strip_truncations. destruct s as [v p].
    refine (Trunc_functor (-1) (fun nm : {n : nat & nV v < INR n}
              => (nm.1; fun e he => tr (v; (Rlt_le_incl _ _ nm.2, _)))) (archimedes (nV v))).
    rewrite p, (group_inv_r (op := plus) w), (normed_norm_zero abs nW). exact he.
  Qed.

  (** * 2. A ball in one of them *)

  (** [w + x] and [x] are in the ball; the difference of their
      approximations approximates [w]. *)
  Lemma ball_in_image_closure `{lem : ExcludedMiddle} `{ua : Univalence}
      (T : V -> W) `{!IsModuleHom (R := K) T} (n : nat) (x : W) (e : R)
    (hs : subset (ball (norm_dist nW) x e) (image_closure T n))
    : approx_on_ball T (2 * INR n) e.
  Proof.
    intros w hw eps heps.
    assert (h2 : 0 < eps / 2) by (apply Rdiv_pos; [exact heps | exact Rlt_0_2]).
    pose proof (normed_nonneg (nrm := nW) w) as hw0.
    assert (b1 : ball (norm_dist nW) x e (w + x)).
    { unfold ball, norm_dist; cbn.
      rewrite (normed_minus_sym abs nW), (group_op_inv_cancel_r (op := plus) w x). exact hw. }
    assert (b2 : ball (norm_dist nW) x e x).
    { unfold ball, norm_dist; cbn. rewrite (group_inv_r (op := plus) x), (normed_norm_zero abs nW).
      linarith. }
    pose proof (hs _ b1 (eps / 2) h2) as a1. pose proof (hs _ b2 (eps / 2) h2) as a2.
    strip_truncations. destruct a1 as [v1 [hv1 hw1]], a2 as [v2 [hv2 hw2]].
    refine (tr (v1 - v2; (_, _))).
    - pose proof (normed_triangle (abs := abs) (nrm := nV) v1 (- v2)) as t.
      rewrite (normed_neg abs nV) in t. linarith.
    - assert (eq : w - T (v1 - v2) = ((w + x) - T v1) - (x - T v2)).
      { rewrite (modulehom_minus (R := K) T).
        refine (_ @ (abgroup_minus_interchange (op := plus) (w + x) (- T v1) x (- T v2))^).
        rewrite (group_op_inv_cancel_r (op := plus) w x), (group_inv_inv (op := plus) (T v2)).
        rewrite (abgroup_inv_op (op := plus) (T v1) (- T v2)), (group_inv_inv (op := plus) (T v2)).
        reflexivity. }
      rewrite eq.
      pose proof (normed_triangle (abs := abs) (nrm := nW) ((w + x) - T v1) (- (x - T v2))) as t.
      rewrite (normed_neg abs nW) in t. linarith.
  Qed.

  (** * 3. The theorem *)

  (** Were there no such ball, no [image_closure T n] would contain a
      ball, against Baire's theorem. *)
  Theorem open_mapping_closure `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsComplete (norm_dist nW)} `{HasDependentChoice (nat * (W * R))}
      (T : V -> W) `{!IsModuleHom (R := K) T} (sT : forall w, merely {v : V & T v = w})
    : merely {M : R & {e : R & prod (0 ≤ M) (prod (0 < e) (approx_on_ball T M e))}}.
  Proof.
    destruct (LEM (merely {M : R & {e : R & prod (0 ≤ M) (prod (0 < e) (approx_on_ball T M e))}}) _)
      as [y | no]; [exact y |].
    apply Empty_rec.
    refine (baire_closed (norm_dist nW) (tr 0) (image_closure T) (closed_image_closure T) _
              (image_closure_cover T sT)).
    intros n x e he hs. apply no.
    refine (tr (2 * INR n; (e; (_, (he, ball_in_image_closure T n x e hs))))).
    pose proof (INR_nonneg n). linarith.
  Qed.

End OpenMappingBaire.

(** * 4. Examples *)

Example image_closure_at `{ua : Univalence} {V W : Type} `{Plus W, Neg W}
    (nV : V -> R) (nW : W -> R) (T : V -> W) (n : nat) (w : W)
  : image_closure nV nW T n w
    = Build_HProp (forall e : R, 0 < e
                     -> merely {v : V & prod (nV v ≤ INR n) (nW (w - T v) < e)})
  := idpath.

Example approx_on_ball_at {V W : Type} `{Plus W, Neg W} (nV : V -> R) (nW : W -> R)
    (T : V -> W) (M e : R)
  : approx_on_ball nV nW T M e
    = forall w, nW w < e -> forall eps, 0 < eps
      -> merely {v : V & prod (nV v ≤ M) (nW (w - T v) < eps)}
  := idpath.
