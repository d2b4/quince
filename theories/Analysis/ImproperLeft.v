(** Improper integrals at a finite left end: [is_improper_left f a b l]
    holds when [f] is integrable on every [[c, b]] with [a < c] and the
    integrals tend to [l] as [c] decreases to [a]. It is the left-end
    counterpart of Improper's [is_improper_from], for integrands
    unbounded near [a], such as [tˢ⁻¹] near [0] for [0 < s < 1]. The
    limit is unique when [a < b] and keeps the order of the integrands
    ([improper_left_le]); it respects sums and scalar
    multiples; and, under [ExcludedMiddle], a non-negative function
    below one with an improper integral has one
    ([improper_left_comparison]), the least upper bound of its
    integrals over [[c, b]]. Uniqueness, order, sums and scalars are
    instances of ImproperLimit's, for the end moving down to [a].

    Original, mirroring Improper and ImproperComparison.

    Contents:
    1. The improper integral over [(a, b]]
    2. Uniqueness and order
    3. Sums and scalars
    4. Comparison

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist MinMax
  Completeness.
From Quince.Analysis Require Import Sequences LimitAlgebra IntervalCover DarbouxSums Integral IntegralLinear
  IntegralAdditive ImproperComparison ImproperLimit.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The improper integral over [(a, b]] *)

(** Within [d] of [a], every integral of [f] up to [b] is within [eps] of [l]. *)
Definition head_close `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b l eps d : R) : Type
  := forall c (pr : Riemann_integrable f c b), a < c -> c < a + d
     -> Rdist (RiemannInt f c b pr) l < eps.

Definition is_improper_left `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b l : R) : Type
  := prod (forall c, a < c -> c ≤ b -> Riemann_integrable f c b)
          (forall eps, 0 < eps -> merely {d : R & prod (0 < d) (head_close f a b l eps d)}).

Example is_improper_left_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a b l : R)
  : is_improper_left f a b l
    = prod (forall c, a < c -> c ≤ b -> Riemann_integrable f c b)
           (forall eps, 0 < eps -> merely {d : R & prod (0 < d) (head_close f a b l eps d)})
  := idpath.

(** A point of [(a, b]] within [d] of [a]. *)
Definition head `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b d : R) : R := a + Rmin d (b - a) / 2.

Example head_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b d : R) : head a b d = a + Rmin d (b - a) / 2 := idpath.

Lemma head_bounds `{lem : ExcludedMiddle} `{ua : Univalence} (a b d : R) (ab : a < b) (hd : 0 < d)
  : (a < head a b d) * (head a b d < a + d) * (head a b d ≤ b).
Proof.
  pose proof (Rmin_pos d (b - a) hd ltac:(linarith)) as h0.
  pose proof (Rmin_l d (b - a)). pose proof (Rmin_r d (b - a)).
  unfold head. refine ((_, _), _); linarith.
Qed.

(** [is_improper_left f a b] is [tends_integral] over [[c, b]] as [c] decreases to [a]. *)
Local Notation left_tends a b
  := (tends_integral (fun c => c) (fun _ => b%hierarchy) (fun c => prod (a < c) (c ≤ b))
        (fun d => 0 < d) (fun d c => prod (a < c) (c < a + d))).

Lemma improper_left_tends `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a b l : R)
  : is_improper_left f a b l -> left_tends a b f l.
Proof.
  intros [pf hl]. refine (fun c ac => pf c (fst ac) (snd ac), fun eps he => _).
  refine (Trunc_functor (-1) _ (hl eps he)). intros [d [p h]].
  exact (d; (p, fun c pr n => h c pr (fst n) (snd n))).
Qed.

Lemma tends_improper_left `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a b l : R)
  : left_tends a b f l -> is_improper_left f a b l.
Proof.
  intros [pf hl]. refine (fun c ac cb => pf c (ac, cb), fun eps he => _).
  refine (Trunc_functor (-1) _ (hl eps he)). intros [d [p h]].
  exact (d; (p, fun c pr ac cd => h c pr (ac, cd))).
Qed.

Lemma left_meets `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : R) : meets_near (fun d => 0 < d) (fun d c => prod (a < c) (c < a + d)).
Proof.
  intros d1 d2 p1 p2. refine (Rmin d1 d2; (Rmin_pos _ _ p1 p2, fun c n => _)).
  pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2). destruct n as [ac cd].
  refine ((ac, _), (ac, _)); linarith.
Qed.

Lemma left_inhabited `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R) (ab : a < b)
  : inhabited_near (fun c => prod (a < c) (c ≤ b)) (fun d => 0 < d)
      (fun d c => prod (a < c) (c < a + d)).
Proof.
  intros d p. destruct (head_bounds a b d ab p) as [[h1 h2] h3].
  exact (head a b d; ((h1, h2), (h1, h3))).
Qed.

Lemma left_near_in (a b : R)
  : near_in (fun c => c) (fun _ => b) (fun c => prod (a < c) (c ≤ b))
      (fun d c => prod (a < c) (c < a + d)).
Proof. intros d c n cb. exact (fst n, cb). Qed.

(** * 2. Uniqueness and order *)

Lemma improper_left_unique `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b l m : R) (ab : a < b)
  : is_improper_left f a b l -> is_improper_left f a b m -> l = m.
Proof.
  intros h1 h2. exact (tends_integral_unique (left_meets a) (left_inhabited a b ab) f l m
                         (improper_left_tends _ _ _ _ h1) (improper_left_tends _ _ _ _ h2)).
Qed.

(** Integrals over [(a, b]] keep the order of their integrands. *)
Lemma improper_left_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (a b l m : R) (ab : a < b)
  (hfg : forall y, a < y -> y ≤ b -> f y ≤ g y)
  : is_improper_left f a b l -> is_improper_left g a b m -> l ≤ m.
Proof.
  intros h1 h2. exact (tends_integral_le (left_meets a) (left_inhabited a b ab) f g l m
                         (fun c ac y h h' => hfg y (Rlt_le_trans _ _ _ (fst ac) h) h')
                         (improper_left_tends _ _ _ _ h1) (improper_left_tends _ _ _ _ h2)).
Qed.

(** * 3. Sums and scalars *)

Lemma improper_left_plus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (a b l m : R)
  : is_improper_left f a b l -> is_improper_left g a b m
    -> is_improper_left (fun y => f y + g y) a b (l + m).
Proof.
  intros h1 h2. exact (tends_improper_left _ _ _ _ (tends_integral_plus (left_meets a)
                         (left_near_in a b) f g l m (improper_left_tends _ _ _ _ h1)
                         (improper_left_tends _ _ _ _ h2))).
Qed.

Lemma improper_left_scal `{lem : ExcludedMiddle} `{ua : Univalence} (k : R) (f : R -> R) (a b l : R)
  : is_improper_left f a b l -> is_improper_left (fun y => k * f y) a b (k * l).
Proof.
  intros h. exact (tends_improper_left _ _ _ _ (tends_integral_scal (left_near_in a b) k f l
                                                  (improper_left_tends _ _ _ _ h))).
Qed.

(** * 4. Comparison *)

(** For [g ≥ 0], the integral up to [b] grows as its lower end decreases. *)
Lemma RiemannInt_grows_left `{lem : ExcludedMiddle} `{ua : Univalence} (g : R -> R) (c' c b : R)
  (hg : forall y, c' ≤ y -> y ≤ c -> 0 ≤ g y) (cc : c' ≤ c)
  (pr : Riemann_integrable g c b) (pr' : Riemann_integrable g c' b)
  : RiemannInt g c b pr ≤ RiemannInt g c' b pr'.
Proof.
  pose proof (Riemann_integrable_sub_l g c' b c cc (integrable_le g c b pr) pr') as p1.
  rewrite <- (RiemannInt_Chasles g c' c b p1 pr pr').
  pose proof (fst (RiemannInt_is_integral g c' c p1) _ (lower_sum_one g c' c 0 cc hg)) as h.
  refine (Rle_rewrite_l (Rplus_0_l _) (Rplus_le_compat_r _ _ _ (Rle_rewrite_l _ h))).
  cring_paths.
Qed.

Lemma integral_le_improper_left `{lem : ExcludedMiddle} `{ua : Univalence}
  (g : R -> R) (a b L c : R)
  (hg : forall y, a < y -> y ≤ b -> 0 ≤ g y) (h : is_improper_left g a b L)
  (pr : Riemann_integrable g c b) (ac : a < c)
  : RiemannInt g c b pr ≤ L.
Proof.
  destruct h as [pg hL]. pose proof (integrable_le g c b pr) as cb.
  apply Rle_of_lt_plus. intros eps he.
  refine (Trunc_rec _ (hL eps he)). intros [d [p hd]].
  destruct (head_bounds a c d ac p) as [[h1 h2] h3].
  set (c' := head a c d) in *.
  assert (c'b : c' ≤ b) by linarith.
  assert (hg' : forall y, c' ≤ y -> y ≤ c -> 0 ≤ g y) by (intros y y1 y2; apply hg; linarith).
  refine (Rle_lt_trans _ _ _ (RiemannInt_grows_left g c' c b hg' h3 pr (pg c' h1 c'b)) _).
  exact (snd (Rdist_lt_bounds _ _ _ (hd c' _ h1 h2))).
Qed.

Section Comparison.

  Definition integrals_left `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (a b y : R) : HProp
    := Build_HProp (merely {c : R & prod (a < c)
                                      {pr : Riemann_integrable f c b & RiemannInt f c b pr = y}}).

  (** The integrals of [f] form a set bounded by [L], inhabited at [c = b]; past the
      lower end [c₀] of one within [eps] of their supremum, all are within [eps]. *)
  Theorem improper_left_comparison `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : R -> R) (a b L : R) (ab : a < b)
    (hf0 : forall y, a < y -> y ≤ b -> 0 ≤ f y) (hfg : forall y, a < y -> y ≤ b -> f y ≤ g y)
    (pf : forall c, a < c -> c ≤ b -> Riemann_integrable f c b) (hg : is_improper_left g a b L)
    : {l : R & is_improper_left f a b l}.
  Proof.
    set (E := integrals_left f a b).
    assert (hb : bound E).
    { apply tr. exists L. intros y hy. refine (Trunc_rec _ hy). intros [c [ac [pr p]]]. destruct p.
      pose proof (integrable_le f c b pr) as cb.
      assert (hfg' : forall y, c ≤ y -> y ≤ b -> f y ≤ g y)
        by (intros y h1 h2; apply hfg; [linarith | exact h2]).
      refine (Rle_trans _ _ _ (RiemannInt_le f g c b pr (fst hg c ac cb) hfg') _).
      refine (integral_le_improper_left g a b L c (fun y h1 h2 => _) hg _ ac).
      exact (Rle_trans _ _ _ (hf0 y h1 h2) (hfg y h1 h2)). }
    destruct (completeness E hb (tr (_; tr (b; (ab, (pf b ab (Rle_refl b); idpath))))))
      as [l [ub least]].
    exists l. refine (pf, fun eps he => _).
    refine (Trunc_rec _ (lub_approx E l eps (ub, least) he)). intros [y [hy ly]].
    refine (Trunc_functor (-1) _ hy). intros [c0 [ac0 [pr0 p]]]. destruct p.
    assert (hd : 0 < c0 - a) by linarith.
    refine (c0 - a; (hd, fun c pr hc cd => _)).
    apply Rdist_lt_of_bounds.
    - refine (Rlt_le_trans _ _ _ ly (RiemannInt_grows_left f c c0 b _ _ pr0 pr)).
      + intros y h1 h2. refine (hf0 y _ _); [linarith |].
        pose proof (integrable_le f c0 b pr0). linarith.
      + linarith.
    - exact (Rle_lt_trans _ _ _ (ub _ (tr (c; (hc, (pr; idpath))))) (Rlt_plus_pos _ _ he)).
  Qed.

End Comparison.

Example integrals_left_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a b y : R)
  : integrals_left f a b y
    = Build_HProp (merely {c : R & prod (a < c)
                                     {pr : Riemann_integrable f c b & RiemannInt f c b pr = y}})
  := idpath.
