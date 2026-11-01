(** Minima on compact sets. A continuous real function on an inhabited
    compact subset [K] of a metric space attains its minimum there
    ([compact_attains_min]). If it did not, every point [x] of [K]
    would have a point [y] of [K] below it, so the open sets
    [{x : f y < f x}], one for each [y] in [K], would cover [K]; a
    finite subcover has a lowest point [y₀] ([list_argmin]), itself in
    [K], and lying in none of them. A continuous function positive on
    a compact set is so bounded away from [0] ([compact_pos_lower]).

    The level sets [{f = c}] and [{f ≤ c}] of a continuous function are
    closed ([closed_level_eq], [closed_sublevel]), and closed sets are
    closed under arbitrary intersections ([closed_forall]), binary ones
    ([closed_and]) and implications from a proposition ([closed_imp]),
    and a predicate equivalent to a closed one is closed
    ([closed_iff]): each point outside has a ball outside.

    A real function on [fvec n] with a gradient at every point is
    continuous for the Euclidean metric ([continuous_of_gradient]):
    the gradient's derivative is continuous at each point
    ([FrechetDerivative.deriv_continuous]), and a ball of radius
    [min 1 δ] lies in the squared ball of radius [δ].

    Original, for Lemma 17 of Soudry, Hoffer, Nacson, Gunasekar and
    Srebro, arXiv 1710.10345v7 (DeepLearning/ExpSystemExists).

    Contents:
    1. A lowest point of a list
    2. The minimum on a compact set
    3. Closed sets from continuous functions
    4. Functions with a gradient are continuous
    5. Examples

    Layer: Topology.
    Dependencies: Space, Metric, MetricLimit, RealMetric, Compact,
    RealContinuous, InnerNorm, Hilbert; Analysis FrechetDerivative,
    Gradient; LinearAlgebra DotProduct; Algebra FreeModule; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    MinMax, Sqrt; Hierarchy List, Operations, Notations, Orders,
    Subsets; HoTT Basics, Types, Truncations.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Orders Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm InnerProduct.
From Quince.Analysis Require Import FrechetDerivative Gradient.
From Quince.Topology Require Import Space Metric RealMetric Compact RealContinuous InnerNorm
  Hilbert.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. A lowest point of a list *)

Definition list_argmin {A : Type} (g : A -> R) (a : A) (l : list A)
  : {m : A & InList m (a :: l) * (forall y, InList y (a :: l) -> g m ≤ g y)}%type.
Proof.
  revert a. induction l as [| b l IH]; intro a.
  - exists a. split; [exact (inl idpath) |]. intros y [p | []]. destruct p. exact (Rle_refl _).
  - destruct (IH b) as [m [hm lm]].
    destruct (Rle_lt_dec (g a) (g m)) as [k | k].
    + exists a. split; [exact (inl idpath) |]. intros y [p | h].
      * destruct p. exact (Rle_refl _).
      * exact (Rle_trans _ _ _ k (lm y h)).
    + exists m. split; [exact (inr hm) |]. intros y [p | h].
      * destruct p. exact (Rlt_le_incl _ _ k).
      * exact (lm y h).
Defined. (* computes: [list_argmin_single] reads the point it picks *)

Section CompactMin.

  Context `{Funext} `{ExcludedMiddle} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.
  #[local] Existing Instance open_R.

  (** * 2. The minimum on a compact set *)

  Definition IsMinOn (f : X -> R) (K : X -> HProp) (m : X) : Type
    := K m * (forall y, K y -> f m ≤ f y).

  Theorem compact_attains_min (f : X -> R) (cf : IsContinuous f) (K : X -> HProp)
    (cK : IsCompact K) (x0 : merely {x : X & K x})
    : merely {m : X & IsMinOn f K m}.
  Proof.
    destruct (LEM (merely {m : X & IsMinOn f K m}) _) as [e | ne]; [exact e |].
    assert (below : forall x, K x -> merely {j : {y : X & K y} & f j.1 < f x}).
    { intros x k. destruct (LEM (merely {j : {y : X & K y} & f j.1 < f x}) _) as [e | n];
        [exact e |].
      apply Empty_rec, ne, tr. exists x. split; [exact k |]. intros y ky.
      destruct (Rle_lt_dec (f x) (f y)) as [a | a]; [exact a |].
      apply Empty_rec, n, tr. exact ((y; ky); a). }
    pose proof (cK {y : X & K y} (fun j x => Build_HProp (f j.1 < f x))
                  (fun j => open_lt d (fun _ => f j.1) f (continuous_real_const d _) cf)
                  below) as c.
    strip_truncations. destruct c as [l c].
    destruct l as [| j0 l].
    - destruct x0 as [x k]. pose proof (c x k) as e.
      strip_truncations. destruct e as [j [[] _]].
    - destruct (list_argmin (fun j : {y : X & K y} => f j.1) j0 l) as [m [hm lm]].
      pose proof (c m.1 m.2) as e. strip_truncations. destruct e as [j [hj u]].
      exact (Empty_rec (Rlt_irrefl _ (Rlt_le_trans _ _ _ u (lm j hj)))).
  Qed.

  (** A function positive on a compact set has a positive lower bound
      there. *)
  Corollary compact_pos_lower (f : X -> R) (cf : IsContinuous f) (K : X -> HProp)
    (cK : IsCompact K) (pos : forall x, K x -> 0 < f x)
    : merely {c : R & (0 < c) * (forall x, K x -> c ≤ f x)}%type.
  Proof.
    destruct (LEM (merely {x : X & K x}) _) as [x0 | n].
    - pose proof (compact_attains_min f cf K cK x0) as e. strip_truncations.
      destruct e as [m [km lm]]. exact (tr (f m; (pos m km, lm))).
    - refine (tr (1; (Rlt_0_1, fun x k => _))). apply Empty_rec, n, tr. exact (x; k).
  Qed.

  (** * 3. Closed sets from continuous functions *)

  (** A point outside a closed set has a ball outside it. *)
  Local Lemma closed_ball (K : X -> HProp) (cK : closed K) (x : X) (nk : ~ K x)
    : merely {e : R & (0 < e) * (forall y, d x y < e -> ~ K y)}%type.
  Proof.
    pose proof (fst (open_metric_iff d (complement K)) cK x nk) as b. strip_truncations.
    destruct b as [e [he b]]. exact (tr (e; (he, fun y q => b y q))).
  Qed.

  Local Lemma closed_of_ball (K : X -> HProp)
    (h : forall x, ~ K x -> merely {e : R & (0 < e) * (forall y, d x y < e -> ~ K y)}%type)
    : closed K.
  Proof.
    apply (snd (open_metric_iff d (complement K))). intros x nk.
    pose proof (h x nk) as b. strip_truncations. destruct b as [e [he b]].
    exact (tr (e; (he, fun y q => b y q))).
  Qed.

  (** A predicate equivalent to a closed one is closed. *)
  Lemma closed_iff (K L : X -> HProp) (cK : closed K) (h : forall x, K x <-> L x)
    : closed L.
  Proof.
    apply closed_of_ball. intros x nl.
    pose proof (closed_ball K cK x (fun k => nl (fst (h x) k))) as b. strip_truncations.
    destruct b as [e [he b]]. exact (tr (e; (he, fun y q l => b y q (snd (h y) l)))).
  Qed.

  Lemma closed_level_eq (f : X -> R) (cf : IsContinuous f) (c : R)
    : closed (fun x => Build_HProp (f x = c)).
  Proof.
    apply closed_of_ball. intros x nx.
    assert (ne : f x - c <> 0) by (intro p; apply nx; linarith).
    pose proof (fst (continuous_real_iff d f) cf x _ (Rabs_pos_lt _ ne)) as h.
    strip_truncations. destruct h as [r [hr h]]. refine (tr (r; (hr, fun y q p => _))).
    pose proof (h y q) as a. cbn in p. rewrite p in a.
    rewrite (Rabs_minus_sym c (f x)) in a. exact (Rlt_irrefl _ a).
  Qed.

  Lemma closed_sublevel (f : X -> R) (cf : IsContinuous f) (c : R)
    : closed (fun x => Build_HProp (f x ≤ c)).
  Proof.
    apply closed_of_ball. intros x nx.
    destruct (Rle_lt_dec (f x) c) as [k | k]; [exact (Empty_rec (nx k)) |].
    assert (he : 0 < f x - c) by linarith.
    pose proof (fst (continuous_real_iff d f) cf x _ he) as h.
    strip_truncations. destruct h as [r [hr h]]. refine (tr (r; (hr, fun y q p => _))).
    pose proof (h y q) as a. destruct (Rabs_def2 _ _ a) as [a1 a2]. cbn in p. linarith.
  Qed.

  Lemma closed_forall {I : Type} (K : I -> X -> HProp) (cK : forall i, closed (K i))
    : closed (fun x => Build_HProp (forall i, K i x)).
  Proof.
    apply closed_of_ball. intros x nx.
    destruct (LEM (merely {i : I & ~ K i x}) _) as [m | n].
    - strip_truncations. destruct m as [i ni].
      pose proof (closed_ball (K i) (cK i) x ni) as b. strip_truncations.
      destruct b as [e [he b]]. exact (tr (e; (he, fun y q a => b y q (a i)))).
    - apply Empty_rec, nx. intro i.
      destruct (LEM (K i x) _) as [k | k]; [exact k |].
      exact (Empty_rec (n (tr (i; k)))).
  Qed.

  Lemma closed_imp (P : HProp) (K : X -> HProp) (cK : closed K)
    : closed (fun x => Build_HProp (P -> K x)).
  Proof.
    apply closed_of_ball. intros x nx.
    destruct (LEM P _) as [p | np].
    - assert (nk : ~ K x) by (intro k; exact (nx (fun _ => k))).
      pose proof (closed_ball K cK x nk) as b. strip_truncations.
      destruct b as [e [he b]]. exact (tr (e; (he, fun y q a => b y q (a p)))).
    - apply Empty_rec, nx. intro p. exact (Empty_rec (np p)).
  Qed.

  Lemma closed_and (K L : X -> HProp) (cK : closed K) (cL : closed L)
    : closed (fun x => Build_HProp (K x * L x)).
  Proof.
    apply closed_of_ball. intros x nx.
    destruct (LEM (K x) _) as [k | k].
    - assert (nl : ~ L x) by (intro l; exact (nx (k, l))).
      pose proof (closed_ball L cL x nl) as b. strip_truncations.
      destruct b as [e [he b]]. exact (tr (e; (he, fun y q a => b y q (snd a)))).
    - pose proof (closed_ball K cK x k) as b. strip_truncations.
      destruct b as [e [he b]]. exact (tr (e; (he, fun y q a => b y q (fst a)))).
  Qed.

End CompactMin.

(** * 4. Functions with a gradient are continuous *)

#[local] Existing Instance isinnerproduct_dot.

Theorem continuous_of_gradient `{Funext} {n : nat} (f : fvec (R := R) n -> R)
  (D : fvec (R := R) n -> fvec (R := R) n) (hD : forall x, HasGradientAt f x (D x))
  : @IsContinuous _ _ (open_metric (inner_dist dot)) open_R f.
Proof.
  apply (snd (continuous_real_iff (inner_dist dot) f)). intros x e he.
  pose proof (deriv_continuous (as_vec1 f) x _ (hD x) (e * e) (Rmult_lt_0_compat _ _ he he))
    as c.
  strip_truncations. destruct c as [dl [hdl c]].
  assert (hr : 0 < Rmin 1 dl) by exact (Rmin_pos _ _ Rlt_0_1 hdl).
  refine (tr (Rmin 1 dl; (hr, fun y b => _))).
  set (h := - (x + - y)).
  assert (xy : x + h = y)
    by (apply path_forall; intro j; change (x j + - (x j + - y j) = y j); ring_paths).
  pose proof (c h) as ch. rewrite xy in ch.
  assert (hh : dot h h = dot (x + - y) (x + - y))
    by (unfold h; rewrite dot_neg_l, dot_neg_r; ring_paths).
  change (inner_norm dot (x + - y) < Rmin 1 dl) in b.
  pose proof (inner_norm_nonneg dot (x + - y)) as nn.
  pose proof (inner_norm_square dot (x + - y)) as sq.
  pose proof (Rmin_l 1 dl) as m1. pose proof (Rmin_r 1 dl) as m2.
  assert (q : inner_norm dot (x + - y) * inner_norm dot (x + - y)
              ≤ Rmin 1 dl * inner_norm dot (x + - y))
    by (apply Rmult_le_compat_r; [exact nn | exact (Rlt_le_incl _ _ b)]).
  assert (q2 : Rmin 1 dl * inner_norm dot (x + - y) ≤ 1 * inner_norm dot (x + - y))
    by (apply Rmult_le_compat_r; [exact nn | exact m1]).
  assert (dh : dot h h < dl) by (rewrite hh, <- sq; linarith).
  specialize (ch dh). cbn in ch.
  change (0 + (f y - f x) * (f y - f x) < e * e) in ch.
  destruct (Rle_lt_dec e (Rabs (f y - f x))) as [k | k]; [| exact k].
  apply Empty_rec. pose proof (Rabs_square (f y - f x)) as rs.
  assert (k1 : e * e ≤ e * Rabs (f y - f x))
    by (apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ he) | exact k]).
  assert (k2 : e * Rabs (f y - f x) ≤ Rabs (f y - f x) * Rabs (f y - f x))
    by (apply Rmult_le_compat_r; [exact (Rabs_pos _) | exact k]).
  linarith.
Qed.

(** * 5. Examples *)

Example list_argmin_single (a : R)
  : (list_argmin (fun x : R => x) a nil).1 = a
  := idpath.

Example isminon_at `{Funext} {X : Type} (f : X -> R) (K : X -> HProp) (m : X)
  : IsMinOn f K m = (K m * (forall y, K y -> f m ≤ f y))%type
  := idpath.
