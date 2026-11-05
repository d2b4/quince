(** The Baire category theorem for complete metric spaces. In a
    complete metric space, the intersection of countably many dense open
    subsets is dense ([baire]), so nonempty when the space is inhabited
    ([baire_nonempty]); and an inhabited complete metric space is not
    the union of countably many closed subsets with empty interior
    ([baire_closed]). A sequence is dense ([IsDenseSeq]) when every
    ball holds one of its terms, and then its terms form a dense subset
    ([dense_seq_image]).

    The proof is Axler's: inside a given ball, a point of the next dense
    open set and a closed ball about it, of radius at most
    [1 / (n + 1)], inside the last ball and that set ([shrink_ball]).
    Repeating this is dependent choice, here at [nat * (X * R)], the
    staged pairs of center and radius ([Hierarchy/DependentChoice]);
    over ZF the theorem needs it. The centers of nested closed balls with
    shrinking radii form a Cauchy sequence ([nested_cauchy]) whose limit
    lies in every ball ([nested_lim_in]), so in every dense set. The
    form with closed sets passes to complements, which are dense when
    the interior is empty ([dense_complement]); that step, from "no ball
    lies in [F]" to "each ball has a point outside [F]", takes
    [ExcludedMiddle]; the dense-intersection form does not.

    Original, following Axler, Measure, Integration & Real Analysis,
    Springer GTM 282 (2020), section 6E, 6.74-6.79 (Baire's Theorem,
    p. 185), for the statements and the proof; the theorem here is the
    usual stronger form, with a dense intersection, of which Axler's
    (b) is the case of an inhabited space.

    Contents:
    1. Closed balls, dense subsets, dense sequences and empty interiors
    2. Shrinking a ball into a dense open subset
    3. Nested closed balls
    4. The Baire category theorem
    5. Examples

    Layer: Topology.
    Dependencies: Space, Filter, FilterConstructions, FilterLimit, Metric,
    MetricLimit, Compact, CompleteMetric, ClosedLimit; Numbers Linarith;
    Reals Axioms, Derived, Order, Inequalities, Archimedean, MinMax;
    Analysis Sequences; Hierarchy Operations, Notations, Orders,
    HPropLattice, Subsets, DependentChoice; HoTT Basics, Types,
    Truncations, Spaces.Nat.Core, Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Universes.TruncType
  ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets
  DependentChoice.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Topology Require Import Space Filter FilterConstructions FilterLimit Metric MetricLimit
  Compact CompleteMetric ClosedLimit.

Local Open Scope hierarchy_scope.

Section Baire.

  Context {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.

  (** * 1. Closed balls, dense subsets, dense sequences and empty
         interiors *)

  Definition closed_ball (x : X) (r : R) : X -> HProp := fun y => Build_HProp (d x y ≤ r).

  (** Every open ball meets [G]. *)
  Definition IsDense (G : X -> HProp) : Type
    := forall (x : X) (e : R), 0 < e -> merely {y : X & (ball d x e y * G y)%type}.

  (** Every open ball holds a term of [e]; the space is then separable. *)
  Definition IsDenseSeq (e : nat -> X) : Type
    := forall (x : X) (eps : R), 0 < eps -> merely {k : nat & d x (e k) < eps}.

  (** The terms of a dense sequence form a dense subset. *)
  Definition dense_seq_image (e : nat -> X) (he : IsDenseSeq e)
    : IsDense (fun y => Build_HProp (merely {k : nat & e k = y}))
    := fun x eps p => Trunc_functor (-1) (fun kh => (e kh.1; (kh.2, tr (kh.1; idpath)))) (he x eps p).

  (** No open ball lies inside [F]. *)
  Definition empty_interior (F : X -> HProp) : Type
    := forall (x : X) (e : R), 0 < e -> ~ subset (ball d x e) F.

  Lemma closed_ball_ball (x : X) (r s : R) (h : r < s) : subset (closed_ball x r) (ball d x s).
  Proof. intros y b. cbn in *. linarith. Qed.

  Lemma closed_ball_center (x : X) (r : R) (h : 0 ≤ r) : closed_ball x r x.
  Proof. cbn. pose proof (dist_self x). linarith. Qed.

  (** * 2. Shrinking a ball into a dense open subset *)

  (** A point [y] of [G] in the ball; a radius below the distance to
      the ball's edge, below a ball about [y] inside [G], and below
      [1 / (n + 1)], halved so that the closed ball fits. *)
  Lemma shrink_ball (G : X -> HProp) (oG : is_open G) (dG : IsDense G)
    (x : X) (r : R) (hr : 0 < r) (n : nat)
    : merely {y : X & {s : R & ((0 < s) * (s ≤ / INR (S n))
                                * subset (closed_ball y s) (ball d x r ⊓ G))%type}}.
  Proof.
    pose proof (dG x r hr) as a. strip_truncations. destruct a as [y [b g]].
    refine (Trunc_functor (-1) _ (fst (open_metric_iff d G) oG y g)). intros [ρ [pρ sρ]].
    pose (m := Rmin (Rmin ρ (r - d x y)) (/ INR (S n))).
    assert (pm : 0 < m).
    { apply Rmin_pos; [apply Rmin_pos |]; [exact pρ | exact (ball_inside_pos d x y r b) |].
      exact (Rinv_INR_S_pos n). }
    pose proof (Rmin_l (Rmin ρ (r - d x y)) (/ INR (S n))) as m1.
    pose proof (Rmin_r (Rmin ρ (r - d x y)) (/ INR (S n))) as m2.
    pose proof (Rmin_l ρ (r - d x y)) as m3. pose proof (Rmin_r ρ (r - d x y)) as m4.
    refine (y; (m / 2; ((Rhalf_pos m pm, _), fun z c => (_, _)))).
    - unfold m in *. linarith.
    - pose proof (dist_tri x y z). cbn in b, c |- *. unfold m in *. linarith.
    - apply sρ. cbn in c |- *. unfold m in *. linarith.
  Qed.

  (** * 3. Nested closed balls *)

  Section Nested.

    Context (u : nat -> X) (r : nat -> R) (hp : forall n, 0 ≤ r n)
      (hn : forall n, subset (closed_ball (u (S n)) (r (S n))) (closed_ball (u n) (r n))).

    Lemma nested_sub (m n : nat) (p : (n <= m)%nat)
      : subset (closed_ball (u m) (r m)) (closed_ball (u n) (r n)).
    Proof.
      induction p as [| m p IH].
      - exact (fun z c => c).
      - exact (fun z c => IH z (hn m z c)).
    Qed.

    Lemma nested_in (m n : nat) (p : (n <= m)%nat) : closed_ball (u n) (r n) (u m).
    Proof. exact (nested_sub m n p (u m) (closed_ball_center (u m) (r m) (hp m))). Qed.

    Lemma nested_cauchy (hr : forall n, r n ≤ / INR (S n)) : IsCauchy d u.
    Proof.
      intros e p.
      refine (Trunc_functor (-1) _ (Rinv_INR_lt (e / 2) (Rhalf_pos e p))). intros [N h].
      exists N. intros m k hm hk.
      pose proof (nested_in m N hm). pose proof (nested_in k N hk).
      pose proof (hr N). pose proof (h N (leq_refl N)).
      pose proof (dist_tri (u m) (u N) (u k)). pose proof (dist_sym (u m) (u N)).
      cbn in *. linarith.
    Qed.

    (** A limit of the centers is in every ball: were it outside the
        [n]-th, by [e], the late centers, which are in that ball, would
        be [e] from it. *)
    Lemma nested_lim_in (y : X) (l : is_lim u eventually y) (n : nat)
      : closed_ball (u n) (r n) y.
    Proof.
      cbn. destruct (Rle_lt_dec (d (u n) y) (r n)) as [le | lt]; [exact le |].
      apply Empty_rec.
      pose proof (fst (is_lim_sequence_metric_iff d u y) l (d (u n) y - r n) (Rlt_minus_pos _ _ lt))
        as a.
      strip_truncations. destruct a as [N a].
      pose proof (a (nat_max N n) (leq_nat_max_l _ _)).
      pose proof (nested_in (nat_max N n) n (leq_nat_max_r _ _)).
      pose proof (dist_tri (u n) (u (nat_max N n)) y). pose proof (dist_sym y (u (nat_max N n))).
      cbn in *. linarith.
    Qed.

  End Nested.

  (** * 4. The Baire category theorem *)

  (** Dependent choice runs [shrink_ball] from the ball [B(x, e)]; a
      radius that is not positive is related to anything, so that the
      relation is entire, and the radii stay positive from [e] on. *)
  Theorem baire `{Funext} `{!IsComplete d} `{HasDependentChoice (nat * (X * R))}
    (G : nat -> X -> HProp) (oG : forall n, is_open (G n)) (dG : forall n, IsDense (G n))
    : IsDense (fun y => Build_HProp (forall n, G n y)).
  Proof.
    intros x e he.
    pose (Rel := fun (n : nat) (p q : X * R)
                 => Build_HProp ((0 < snd p)
                                 -> ((0 < snd q) * (snd q ≤ / INR (S n))
                                     * subset (closed_ball (fst q) (snd q))
                                              (ball d (fst p) (snd p) ⊓ G n))%type)).
    assert (entire : forall n p, merely {q : X * R & Rel n p q}).
    { intros n [x' r']. destruct (Rle_lt_dec r' 0) as [le | lt].
      - exact (tr ((x', r'); fun lt => Empty_rec (Rlt_not_le _ _ lt le))).
      - refine (Trunc_functor (-1) _ (shrink_ball (G n) (oG n) (dG n) x' r' lt n)).
        intros [y [s t]]. exact ((y, s); fun _ => t). }
    refine (Trunc_rec _ (dependent_choice_staged Rel entire (x, e))). intros [v [v0 hv]].
    assert (pos : forall n, 0 < snd (v n)).
    { intros n. induction n as [| n IH].
      - exact (transport (fun p => 0 < snd p) v0^ he).
      - exact (fst (fst (hv n IH))). }
    pose (step := fun n => hv n (pos n)).
    pose (u := fun n => fst (v (S n))). pose (r := fun n => snd (v (S n))).
    assert (nest : forall n, subset (closed_ball (u (S n)) (r (S n))) (closed_ball (u n) (r n))).
    { intros n z c. pose proof (fst (snd (step (S n)) z c)) as b.
      exact (Rlt_le_incl _ _ b). }
    assert (hp : forall n, 0 ≤ r n) by (intros n; exact (Rlt_le_incl _ _ (pos (S n)))).
    assert (hr : forall n, r n ≤ / INR (S n)) by (intros n; exact (snd (fst (step n)))).
    refine (Trunc_functor (-1) _ (complete d u (nested_cauchy u r hp nest hr))). intros [y l].
    pose proof (nested_lim_in u r hp nest y l) as iny.
    refine (y; (_, fun n => snd (snd (step n) y (iny n)))).
    pose proof (fst (snd (step 0%nat) y (iny 0%nat))) as b.
    exact (transport (fun p => ball d (fst p) (snd p) y) v0 b).
  Qed.

  Corollary baire_nonempty `{Funext} `{!IsComplete d} `{HasDependentChoice (nat * (X * R))}
    (h : merely X)
    (G : nat -> X -> HProp) (oG : forall n, is_open (G n)) (dG : forall n, IsDense (G n))
    : merely {y : X & forall n, G n y}.
  Proof.
    strip_truncations.
    refine (Trunc_functor (-1) _ (baire G oG dG h 1 Rlt_0_1)). intros [y [_ g]]. exact (y; g).
  Qed.

  (** A closed set with empty interior has a dense complement. *)
  Lemma dense_complement `{Funext} `{ExcludedMiddle} (F : X -> HProp) (iF : empty_interior F)
    : IsDense (complement F).
  Proof.
    intros x e he.
    destruct (LEM (merely {y : X & (ball d x e y * complement F y)%type}) _) as [a | na];
      [exact a |].
    elim (iF x e he). intros y b.
    destruct (LEM (F y) _) as [f | nf]; [exact f |].
    exact (Empty_rec (na (tr (y; (b, nf))))).
  Qed.

  (** Axler's (a): an inhabited complete metric space is not covered by
      countably many closed sets with empty interior. *)
  Theorem baire_closed `{Funext} `{ExcludedMiddle} `{!IsComplete d}
    `{HasDependentChoice (nat * (X * R))} (h : merely X)
    (F : nat -> X -> HProp) (cF : forall n, closed (F n)) (iF : forall n, empty_interior (F n))
    : ~ (forall x, merely {n : nat & F n x}).
  Proof.
    intros cov.
    pose proof (baire_nonempty h (fun n => complement (F n)) cF
                  (fun n => dense_complement (F n) (iF n))) as a.
    strip_truncations. destruct a as [y g].
    pose proof (cov y) as c. strip_truncations. destruct c as [n f].
    exact (g n f).
  Qed.

End Baire.

(** * 5. Examples *)

Example closed_ball_at {X : Type} (d : X -> X -> R) (x y : X) (r : R)
  : closed_ball d x r y = Build_HProp (d x y ≤ r) := idpath.

Example isdense_at {X : Type} (d : X -> X -> R) (G : X -> HProp)
  : IsDense d G = forall (x : X) (e : R), 0 < e -> merely {y : X & (ball d x e y * G y)%type}
  := idpath.

Example isdenseseq_at {X : Type} (d : X -> X -> R) (e : nat -> X)
  : IsDenseSeq d e = forall (x : X) (eps : R), 0 < eps -> merely {k : nat & d x (e k) < eps}
  := idpath.

Example empty_interior_at {X : Type} (d : X -> X -> R) (F : X -> HProp)
  : empty_interior d F = forall (x : X) (e : R), 0 < e -> ~ subset (ball d x e) F
  := idpath.

(** The whole space is dense: each ball holds its center. *)
Example isdense_top {X : Type} (d : X -> X -> R) `{!IsMetric d} : IsDense d (⊤ : X -> HProp).
Proof. intros x e he. exact (tr (x; (ball_center d x e he, tt))). Qed.
