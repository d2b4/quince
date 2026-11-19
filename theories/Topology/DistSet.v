(** The distance from a point to a subset of a metric space. For an
    inhabited [A], the distances [d x a], [a] in [A], have an infimum
    [dist_set A ne x] ([dist_set_inf]), by the completeness axiom of
    [R] under excluded middle; it is at most [d x a] for each [a] in
    [A], approached from above, and 1-Lipschitz in [x]
    ([dist_set_lipschitz]), so continuous ([continuous_dist_set]). On a
    closed [A] it is zero exactly on [A] ([dist_set_zero_iff]) and
    positive off it ([dist_set_pos]). Excluded middle also resizes
    a proposition into the lowest universe ([resize_hprop]), which lets
    the completeness axiom, whose predicates live in one universe, apply
    to the values of a function on a type in any universe: that gives
    the infimum of any real function bounded below ([fun_inf]), and
    [dist_set_inf] is its case at the distances [d x a].

    Original, following Badzioch, MTH 427/527 Introduction to Topology I
    (lecture notes, University at Buffalo, dated 2018-08-07): 9.16
    (the distance [ρ(x, A)] as an infimum), 9.17 (zero exactly on a
    closed set, left there as an exercise) and 9.18 (continuity, by
    [|ρ(x, A) - ρ(x', A)| ≤ ρ(x, x')]), all on p. 63. The infimum and
    [resize_hprop] are those of Topology/NearestExists, moved here and
    stated for any metric; [NearestExists.dist_inf] is now the case of
    the inner-product distance.

    Contents:
    1. Resizing a proposition; the infimum of a function
    2. The distance to a subset
    3. Lipschitz, so continuous
    4. Zero exactly on a closed subset

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Dist Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import IntervalCover.
From Quince.Topology Require Import Space Compact Metric RealMetric RealContinuous.

Local Open Scope hierarchy_scope.

(** * 1. Resizing a proposition *)

(** Under excluded middle a proposition is equivalent to [Unit] or [Empty], so it has a
    copy in the lowest universe; [fun_inf] uses it to apply the completeness axiom,
    whose predicates live in one fixed universe, to the values of a function on a large
    type. *)
Definition resize_hprop `{lem : ExcludedMiddle} (P : HProp) : HProp
  := match LEM P _ with inl _ => Build_HProp Unit | inr _ => Build_HProp Empty end.

Lemma resize_hprop_iff `{lem : ExcludedMiddle} (P : HProp) : resize_hprop P <-> P.
Proof.
  unfold resize_hprop. destruct (LEM P _) as [p | n].
  - exact (fun _ => p, fun _ => tt).
  - exact (Empty_rec, fun p => n p).
Qed.

Example resize_hprop_unit `{lem : ExcludedMiddle} : resize_hprop (Build_HProp Unit).
Proof. exact (snd (resize_hprop_iff _) tt). Qed.

(** A real function bounded below on an inhabited type has an infimum,
    approached from above: the least upper bound of the resized set of
    the values [- J y], negated. *)
Lemma fun_inf `{lem : ExcludedMiddle} `{ua : Univalence} {Y : Type} (J : Y -> R) (ne : merely Y)
  (lb : merely {m : R & forall y, m ≤ J y})
  : {m : R & (forall y, m ≤ J y) * (forall e, 0 < e -> merely {y : Y & J y < m + e})}%type.
Proof.
  pose (E := fun r : R => resize_hprop (Build_HProp (merely {y : Y & r = - J y}))).
  assert (inE : forall y, E (- J y)) by (intro y; exact (snd (resize_hprop_iff _) (tr (y; idpath)))).
  assert (bE : bound E).
  { strip_truncations. destruct lb as [m hm]. refine (tr (- m; _)).
    intros r hr. apply (fst (resize_hprop_iff _)) in hr.
    strip_truncations. destruct hr as [y e]. rewrite e. pose proof (hm y). linarith. }
  destruct (completeness E bE (Trunc_functor (-1) (fun y => (- J y; inE y)) ne))
    as [s [ub least]].
  refine (- s; (_, _)).
  - intro y. pose proof (ub _ (inE y)). linarith.
  - intros e he. pose proof (lub_approx E s e (ub, least) he) as h.
    strip_truncations. destruct h as [r [er lr]]. apply (fst (resize_hprop_iff _)) in er.
    strip_truncations. destruct er as [y ey]. refine (tr (y; _)).
    rewrite ey in lr. linarith.
Qed.

Section DistSet.

  Context {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  (** * 2. The distance to a subset *)

  (** The distance from [x] to [A] is approached from above: [fun_inf] at the distances
      [d x a] over the points of [A], which [0] bounds below. *)
  Lemma dist_set_inf `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (ne : merely {a : X & A a}) (x : X)
    : {rho : R & (0 ≤ rho) * (forall a, A a -> rho ≤ d x a)
                 * (forall e, 0 < e -> merely {a : X & A a * (d x a < rho + e)})}%type.
  Proof.
    destruct (fun_inf (fun a : {a : X & A a} => d x a.1) ne
                (tr (0; fun a => dist_nonneg d x a.1))) as [m [lbm approx]].
    refine (m; ((_, fun a ca => lbm (a; ca)), fun e he => _)).
    - destruct (Rle_lt_dec 0 m) as [hm | hm]; [exact hm |].
      assert (he : 0 < - m) by linarith.
      pose proof (approx _ he) as h. strip_truncations. destruct h as [[a ca] ha].
      pose proof (dist_nonneg d x a). cbn in ha. linarith.
    - pose proof (approx e he) as h. strip_truncations. destruct h as [[a ca] ha].
      exact (tr (a; (ca, ha))).
  Qed.

  Definition dist_set `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (ne : merely {a : X & A a}) (x : X) : R
    := (dist_set_inf A ne x).1.

  Definition dist_set_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (ne : merely {a : X & A a}) (x : X)
    : 0 ≤ dist_set A ne x
    := fst (fst (dist_set_inf A ne x).2).

  Definition dist_set_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (ne : merely {a : X & A a}) (x a : X) (ca : A a)
    : dist_set A ne x ≤ d x a
    := snd (fst (dist_set_inf A ne x).2) a ca.

  Definition dist_set_approx `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (ne : merely {a : X & A a}) (x : X)
    (e : R) (he : 0 < e)
    : merely {a : X & A a * (d x a < dist_set A ne x + e)}%type
    := snd (dist_set_inf A ne x).2 e he.

  (** The distance to [A] of a point of [A] is zero. *)
  Lemma dist_set_mem `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (ne : merely {a : X & A a}) (x : X) (cx : A x)
    : dist_set A ne x = 0.
  Proof.
    pose proof (dist_set_le A ne x x cx) as h. rewrite dist_self in h.
    exact (Rle_antisym _ _ h (dist_set_nonneg A ne x)).
  Qed.

  (** The distance to a subset whose only point is [c] is the distance to [c]. *)
  Lemma dist_set_point `{lem : ExcludedMiddle} `{ua : Univalence}
      (C : X -> HProp) (c : X) (hC : forall y, C y <-> y = c)
    (ne : merely {a : X & C a}) (x : X)
    : dist_set C ne x = d x c.
  Proof.
    apply Rle_antisym.
    - exact (dist_set_le C ne x c (snd (hC c) idpath)).
    - apply Rle_of_lt_plus. intros e he. pose proof (dist_set_approx C ne x e he) as h.
      strip_truncations. destruct h as [a [ca ha]]. destruct (fst (hC a) ca). exact ha.
  Qed.

  (** * 3. Lipschitz, so continuous *)

  Lemma dist_set_le_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (ne : merely {a : X & A a}) (x y : X)
    : dist_set A ne x ≤ d x y + dist_set A ne y.
  Proof.
    apply Rle_of_lt_plus. intros e he. pose proof (dist_set_approx A ne y e he) as h.
    strip_truncations. destruct h as [a [ca ha]].
    pose proof (dist_set_le A ne x a ca). pose proof (dist_tri x y a). linarith.
  Qed.

  Lemma dist_set_lipschitz `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (ne : merely {a : X & A a}) (x y : X)
    : Rabs (dist_set A ne x - dist_set A ne y) ≤ d x y.
  Proof.
    pose proof (dist_set_le_plus A ne x y). pose proof (dist_set_le_plus A ne y x).
    rewrite (dist_sym y x) in *. apply Rabs_le; linarith.
  Qed.

  #[local] Instance open_X : Open X := open_metric d.
  #[local] Existing Instance open_R.

  Lemma continuous_dist_set `{lem : ExcludedMiddle} `{ua : Univalence}
      `{Funext} (A : X -> HProp) (ne : merely {a : X & A a})
    : IsContinuous (dist_set A ne).
  Proof.
    apply (snd (continuous_real_iff d _)). intros x e he. refine (tr (e; (he, fun y b => _))).
    pose proof (dist_set_lipschitz A ne y x). rewrite (dist_sym y x) in *. linarith.
  Qed.

  (** * 4. Zero exactly on a closed subset *)

  Lemma dist_set_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      `{Funext} (A : X -> HProp) (ne : merely {a : X & A a}) (cA : closed A)
    (x : X) (nx : ~ A x)
    : 0 < dist_set A ne x.
  Proof.
    destruct (Rle_lt_dec (dist_set A ne x) 0) as [le | lt]; [| exact lt].
    pose proof (fst (open_metric_iff d _) cA x nx) as b. strip_truncations.
    destruct b as [r [hr sub]]. pose proof (dist_set_approx A ne x r hr) as h.
    strip_truncations. destruct h as [a [ca ha]].
    refine (Empty_rec (sub a _ ca)). cbn. linarith.
  Qed.

  Lemma dist_set_zero_iff `{lem : ExcludedMiddle} `{ua : Univalence}
      `{Funext} (A : X -> HProp) (ne : merely {a : X & A a})
    (cA : closed A) (x : X)
    : dist_set A ne x = 0 <-> A x.
  Proof.
    split.
    - intro z. destruct (LEM (A x) _) as [a | na]; [exact a |].
      pose proof (dist_set_pos A ne cA x na) as p. rewrite z in p.
      elim (Rlt_irrefl _ p).
    - exact (dist_set_mem A ne x).
  Qed.

End DistSet.

(** On [R], the distance to [{0}] is the absolute value. *)
Example dist_set_R_zero `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : dist_set Rdist (fun y => Build_HProp (y = 0)) (tr (0; idpath)) x = Rabs x.
Proof. exact (dist_set_point Rdist _ 0 (fun y => (idmap, idmap)) _ x @ Rdist_0_r x). Qed.
