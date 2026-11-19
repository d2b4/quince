(** Limits of integrals as one end of the interval moves: the laws that
    the improper integrals of [Improper] (over [[a, ∞)]), [ImproperLeft]
    (over [(a, b]]) and [ImproperRight] (over [[a, b)]) share. The
    integral is over [[lo c, hi c]] for [c] in a set [A]; [near d c]
    says that [c] lies in the neighbourhood of index [d] of the point
    the moving end approaches, for the indices with [ok d].
    [tends_integral] says that [f] is integrable over every such
    interval and that its integrals tend to [l] along the
    neighbourhoods. When two neighbourhoods contain a third
    ([meets_near]) and each contains a point of [A] ([inhabited_near]),
    the limit is unique and keeps the order of the integrands; when a
    near point with [lo c ≤ hi c] lies in [A] ([near_in]), the limit
    respects sums and scalar multiples.

    Original, merging the four laws that [Improper], [ImproperLeft]
    and [ImproperRight] proved separately until 2026-11-12.

    Contents:
    1. Integrals tending to a limit
    2. Uniqueness and order
    3. Sums and scalars

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist.
From Quince.Analysis Require Import Sequences LimitAlgebra Integral IntegralLinear.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Integrals tending to a limit *)

Section MovingEnd.

  (** In the neighbourhood [d], every integral of [f] is within [eps] of [l]. *)
  Definition near_close `{lem : ExcludedMiddle} `{ua : Univalence}
      (lo hi : R -> R) (near : R -> R -> Type) (f : R -> R) (l eps d : R) : Type
    := forall c (pr : Riemann_integrable f (lo c) (hi c)), near d c
       -> Rdist (RiemannInt f (lo c) (hi c) pr) l < eps.

  Definition tends_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      (lo hi : R -> R) (A : R -> Type) (ok : R -> Type) (near : R -> R -> Type)
      (f : R -> R) (l : R) : Type
    := prod (forall c, A c -> Riemann_integrable f (lo c) (hi c))
            (forall eps, 0 < eps -> merely {d : R & prod (ok d) (near_close lo hi near f l eps d)}).

  (** Two neighbourhoods contain a third. *)
  Definition meets_near (ok : R -> Type) (near : R -> R -> Type) : Type
    := forall d1 d2, ok d1 -> ok d2
       -> {d : R & prod (ok d) (forall c, near d c -> prod (near d1 c) (near d2 c))}.

  (** Every neighbourhood holds a point of [A]. *)
  Definition inhabited_near
      (A : R -> Type) (ok : R -> Type) (near : R -> R -> Type)
      : Type := forall d, ok d -> {c : R & prod (near d c) (A c)}.

  (** A near point whose interval is ordered lies in [A]. *)
  Definition near_in
      (lo hi : R -> R) (A : R -> Type) (near : R -> R -> Type)
      : Type := forall d c, near d c -> lo c ≤ hi c -> A c.

End MovingEnd.

(** The integrals from [0] up to [c ≥ 0], as [c] grows past [d]. *)
Example tends_integral_from_zero `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (l : R)
  : tends_integral (fun _ => 0) (fun c => c) (fun c => 0 ≤ c) (fun _ => Unit)
      (fun d c => d ≤ c) f l
    = prod (forall c, 0 ≤ c -> Riemann_integrable f 0 c)
           (forall eps, 0 < eps
              -> merely {d : R & prod Unit (forall c (pr : Riemann_integrable f 0 c), d ≤ c
                                             -> Rdist (RiemannInt f 0 c pr) l < eps)})
  := idpath.

Example meets_near_unfold (ok : R -> Type) (near : R -> R -> Type)
  : meets_near ok near
    = forall d1 d2, ok d1 -> ok d2
      -> {d : R & prod (ok d) (forall c, near d c -> prod (near d1 c) (near d2 c))}
  := idpath.

Example inhabited_near_unfold (A ok : R -> Type) (near : R -> R -> Type)
  : inhabited_near A ok near = forall d, ok d -> {c : R & prod (near d c) (A c)}
  := idpath.

Example near_in_unfold (lo hi : R -> R) (A : R -> Type) (near : R -> R -> Type)
  : near_in lo hi A near = forall d c, near d c -> lo c ≤ hi c -> A c
  := idpath.

(** * 2. Uniqueness and order *)

Section Laws.

  Lemma tends_integral_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      {lo hi : R -> R} {A : R -> Type} {ok : R -> Type} {near : R -> R -> Type}
      (hm : meets_near ok near) (hp : inhabited_near A ok near)
    (f : R -> R) (l m : R)
    : tends_integral lo hi A ok near f l -> tends_integral lo hi A ok near f m -> l = m.
  Proof.
    intros [pf hl] [_ hm']. apply cond_eq. intros eps he.
    refine (Trunc_rec _ (hl _ (Rhalf_pos eps he))). intros [d1 [p1 h1]].
    refine (Trunc_rec _ (hm' _ (Rhalf_pos eps he))). intros [d2 [p2 h2]].
    destruct (hm d1 d2 p1 p2) as [d [p n]]. destruct (hp d p) as [c [nc ac]].
    destruct (n c nc) as [n1 n2]. pose proof (pf c ac) as pr.
    refine (Rdist_halves l (RiemannInt f (lo c) (hi c) pr) m eps _ _).
    - exact (Rlt_rewrite_l (Rdist_sym _ _) (h1 c pr n1)).
    - exact (h2 c pr n2).
  Qed.

  (** The limit keeps the order of integrands ordered on every interval of [A]. *)
  Lemma tends_integral_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {lo hi : R -> R} {A : R -> Type} {ok : R -> Type} {near : R -> R -> Type}
      (hm : meets_near ok near) (hp : inhabited_near A ok near)
    (f g : R -> R) (l m : R)
    (hfg : forall c, A c -> forall y, lo c ≤ y -> y ≤ hi c -> f y ≤ g y)
    : tends_integral lo hi A ok near f l -> tends_integral lo hi A ok near g m -> l ≤ m.
  Proof.
    intros [pf hl] [pg hm']. apply Rle_of_lt_plus. intros eps he.
    refine (Trunc_rec _ (hl _ (Rhalf_pos eps he))). intros [d1 [p1 h1]].
    refine (Trunc_rec _ (hm' _ (Rhalf_pos eps he))). intros [d2 [p2 h2]].
    destruct (hm d1 d2 p1 p2) as [d [p n]]. destruct (hp d p) as [c [nc ac]].
    destruct (n c nc) as [n1 n2].
    pose proof (Rdist_lt_bounds _ _ _ (h1 c (pf c ac) n1)) as [u1 u2].
    pose proof (Rdist_lt_bounds _ _ _ (h2 c (pg c ac) n2)) as [v1 v2].
    pose proof (RiemannInt_le f g _ _ (pf c ac) (pg c ac) (hfg c ac)) as fg.
    linarith.
  Qed.

(** * 3. Sums and scalars *)

  Lemma tends_integral_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {lo hi : R -> R} {A : R -> Type} {ok : R -> Type} {near : R -> R -> Type}
      (hm : meets_near ok near) (hn : near_in lo hi A near)
    (f g : R -> R) (l m : R)
    : tends_integral lo hi A ok near f l -> tends_integral lo hi A ok near g m
      -> tends_integral lo hi A ok near (fun y => f y + g y) (l + m).
  Proof.
    intros [pf hl] [pg hm'].
    refine (fun c ac => Riemann_integrable_plus f g _ _ (pf c ac) (pg c ac), _).
    intros eps he.
    refine (Trunc_rec _ (hl _ (Rhalf_pos eps he))). intros [d1 [p1 h1]].
    refine (Trunc_functor (-1) _ (hm' _ (Rhalf_pos eps he))). intros [d2 [p2 h2]].
    destruct (hm d1 d2 p1 p2) as [d [p n]].
    refine (d; (p, fun c pr nc => _)).
    pose proof (hn d c nc (integrable_le _ _ _ pr)) as ac. destruct (n c nc) as [n1 n2].
    rewrite (RiemannInt_plus f g _ _ (pf c ac) (pg c ac) pr).
    refine (Rle_lt_trans _ _ _ (Rdist_plus _ _ _ _) _).
    refine (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_lt_compat _ _ _ _ (h1 c _ n1) (h2 c _ n2))).
  Qed.

  Lemma tends_integral_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      {lo hi : R -> R} {A : R -> Type} {ok : R -> Type} {near : R -> R -> Type}
      (hn : near_in lo hi A near) (k : R) (f : R -> R) (l : R)
    : tends_integral lo hi A ok near f l
      -> tends_integral lo hi A ok near (fun y => k * f y) (k * l).
  Proof.
    intros [pf hl].
    refine (fun c ac => Riemann_integrable_scal k f _ _ (pf c ac), _).
    intros eps he. pose proof (Rabs_plus_1_pos k) as hk.
    refine (Trunc_functor (-1) _ (hl _ (Rdiv_pos _ _ he hk))). intros [d [p h]].
    refine (d; (p, fun c pr nc => _)).
    pose proof (hn d c nc (integrable_le _ _ _ pr)) as ac.
    rewrite (RiemannInt_scal k f _ _ (pf c ac) pr), Rdist_mult_l.
    exact (Rmult_bound_lt _ _ _ _ hk (Rlt_le_incl _ _ (Rlt_plus_pos _ _ Rlt_0_1)) (Rdist_pos _ _)
             (h c _ nc)).
  Qed.

End Laws.
