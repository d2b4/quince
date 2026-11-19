(** Improper integrals at a finite right end: [is_improper_right f a b l]
    holds when [f] is integrable on every [[a, c]] with [c < b] and the
    integrals tend to [l] as [c] increases to [b]. It is the right-end
    counterpart of ImproperLeft's [is_improper_left], for integrands
    unbounded near [b]. The limit is unique when [a < b] and keeps the
    order of the integrands ([improper_right_le]); it respects sums and
    scalar multiples, as instances of ImproperLimit's laws for the end
    moving up to [b].

    Original, mirroring ImproperLeft.

    Contents:
    1. The improper integral over [[a, b)]
    2. Uniqueness and order
    3. Sums and scalars

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Order Inequalities Dist MinMax.
From Quince.Analysis Require Import Integral ImproperLimit.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The improper integral over [[a, b)] *)

(** Within [d] of [b], every integral of [f] from [a] is within [eps] of [l]. *)
Definition foot_close `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b l eps d : R) : Type
  := forall c (pr : Riemann_integrable f a c), b - d < c -> c < b
     -> Rdist (RiemannInt f a c pr) l < eps.

Definition is_improper_right `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b l : R) : Type
  := prod (forall c, a ≤ c -> c < b -> Riemann_integrable f a c)
          (forall eps, 0 < eps -> merely {d : R & prod (0 < d) (foot_close f a b l eps d)}).

Example is_improper_right_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a b l : R)
  : is_improper_right f a b l
    = prod (forall c, a ≤ c -> c < b -> Riemann_integrable f a c)
           (forall eps, 0 < eps -> merely {d : R & prod (0 < d) (foot_close f a b l eps d)})
  := idpath.

(** A point of [[a, b)] within [d] of [b]. *)
Definition foot `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b d : R) : R := b - Rmin d (b - a) / 2.

Example foot_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b d : R) : foot a b d = b - Rmin d (b - a) / 2 := idpath.

Lemma foot_bounds `{lem : ExcludedMiddle} `{ua : Univalence} (a b d : R) (ab : a < b) (hd : 0 < d)
  : (b - d < foot a b d) * (foot a b d < b) * (a ≤ foot a b d).
Proof.
  pose proof (Rmin_pos d (b - a) hd ltac:(linarith)) as h0.
  pose proof (Rmin_l d (b - a)). pose proof (Rmin_r d (b - a)).
  unfold foot. refine ((_, _), _); linarith.
Qed.

(** [is_improper_right f a b] is [tends_integral] over [[a, c]] as [c] increases to [b]. *)
Local Notation right_tends a b
  := (tends_integral (fun _ => a%hierarchy) (fun c => c) (fun c => prod (a ≤ c) (c < b))
        (fun d => 0 < d) (fun d c => prod (b - d < c) (c < b))).

Lemma improper_right_tends `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a b l : R)
  : is_improper_right f a b l -> right_tends a b f l.
Proof.
  intros [pf hl]. refine (fun c ac => pf c (fst ac) (snd ac), fun eps he => _).
  refine (Trunc_functor (-1) _ (hl eps he)). intros [d [p h]].
  exact (d; (p, fun c pr n => h c pr (fst n) (snd n))).
Qed.

Lemma tends_improper_right `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a b l : R)
  : right_tends a b f l -> is_improper_right f a b l.
Proof.
  intros [pf hl]. refine (fun c ac cb => pf c (ac, cb), fun eps he => _).
  refine (Trunc_functor (-1) _ (hl eps he)). intros [d [p h]].
  exact (d; (p, fun c pr dc cb => h c pr (dc, cb))).
Qed.

Lemma right_meets `{lem : ExcludedMiddle} `{ua : Univalence}
  (b : R) : meets_near (fun d => 0 < d) (fun d c => prod (b - d < c) (c < b)).
Proof.
  intros d1 d2 p1 p2. refine (Rmin d1 d2; (Rmin_pos _ _ p1 p2, fun c n => _)).
  pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2). destruct n as [dc cb].
  refine ((_, cb), (_, cb)); linarith.
Qed.

Lemma right_inhabited `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R) (ab : a < b)
  : inhabited_near (fun c => prod (a ≤ c) (c < b)) (fun d => 0 < d)
      (fun d c => prod (b - d < c) (c < b)).
Proof.
  intros d p. destruct (foot_bounds a b d ab p) as [[h1 h2] h3].
  exact (foot a b d; ((h1, h2), (h3, h2))).
Qed.

Lemma right_near_in (a b : R)
  : near_in (fun _ => a) (fun c => c) (fun c => prod (a ≤ c) (c < b))
      (fun d c => prod (b - d < c) (c < b)).
Proof. intros d c n ac. exact (ac, snd n). Qed.

(** * 2. Uniqueness and order *)

Lemma improper_right_unique `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b l m : R) (ab : a < b)
  : is_improper_right f a b l -> is_improper_right f a b m -> l = m.
Proof.
  intros h1 h2. exact (tends_integral_unique (right_meets b) (right_inhabited a b ab) f l m
                         (improper_right_tends _ _ _ _ h1) (improper_right_tends _ _ _ _ h2)).
Qed.

(** Integrals over [[a, b)] keep the order of their integrands. *)
Lemma improper_right_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (a b l m : R) (ab : a < b)
  (hfg : forall y, a ≤ y -> y < b -> f y ≤ g y)
  : is_improper_right f a b l -> is_improper_right g a b m -> l ≤ m.
Proof.
  intros h1 h2. exact (tends_integral_le (right_meets b) (right_inhabited a b ab) f g l m
                         (fun c ac y h h' => hfg y h (Rle_lt_trans _ _ _ h' (snd ac)))
                         (improper_right_tends _ _ _ _ h1) (improper_right_tends _ _ _ _ h2)).
Qed.

(** * 3. Sums and scalars *)

Lemma improper_right_plus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (a b l m : R)
  : is_improper_right f a b l -> is_improper_right g a b m
    -> is_improper_right (fun y => f y + g y) a b (l + m).
Proof.
  intros h1 h2. exact (tends_improper_right _ _ _ _ (tends_integral_plus (right_meets b)
                         (right_near_in a b) f g l m (improper_right_tends _ _ _ _ h1)
                         (improper_right_tends _ _ _ _ h2))).
Qed.

Lemma improper_right_scal `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : R) (f : R -> R) (a b l : R)
  : is_improper_right f a b l -> is_improper_right (fun y => k * f y) a b (k * l).
Proof.
  intros h. exact (tends_improper_right _ _ _ _ (tends_integral_scal (right_near_in a b) k f l
                                                   (improper_right_tends _ _ _ _ h))).
Qed.
