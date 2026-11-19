(** Improper integrals over [[a, ∞)]: [is_improper_from f a l] holds
    when [f] is integrable on every [[a, b]] and the integrals tend to
    [l] as [b] grows. The limit is unique; it respects sums and scalar
    multiples, and order: a function below another on [[a, ∞)] has the
    smaller improper integral. The four laws are instances of
    ImproperLimit's, for the end moving to infinity.

    Original. Rocq Stdlib has no improper integral; the definition is
    the textbook one over the Darboux integral of Analysis/Integral,
    with the truncated existential for the bound past which the
    integrals are close.

    Contents:
    1. The improper integral over [[a, ∞)]
    2. Uniqueness
    3. Sums and scalars
    4. Order

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Order Inequalities Dist MinMax.
From Quince.Analysis Require Import Integral ImproperLimit.
Local Open Scope hierarchy_scope.

(** * 1. The improper integral over [[a, ∞)] *)

(** Past [B], every integral of [f] from [a] is within [eps] of [l]. *)
Definition tail_close `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a l eps B : R) : Type
  := forall b (pr : Riemann_integrable f a b), B ≤ b -> Rdist (RiemannInt f a b pr) l < eps.

Definition is_improper_from `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a l : R) : Type
  := prod (forall b, a ≤ b -> Riemann_integrable f a b)
          (forall eps, 0 < eps -> merely {B : R & tail_close f a l eps B}).

(** A point past [a] and two bounds. *)
Definition past `{lem : ExcludedMiddle} `{ua : Univalence} (a B1 B2 : R) : R := Rmax a (Rmax B1 B2).

Lemma past_a `{lem : ExcludedMiddle} `{ua : Univalence} (a B1 B2 : R) : a ≤ past a B1 B2.
Proof. exact (Rmax_l _ _). Qed.

Lemma past_1 `{lem : ExcludedMiddle} `{ua : Univalence} (a B1 B2 : R) : B1 ≤ past a B1 B2.
Proof. exact (Rle_trans _ _ _ (Rmax_l B1 B2) (Rmax_r _ _)). Qed.

Lemma past_2 `{lem : ExcludedMiddle} `{ua : Univalence} (a B1 B2 : R) : B2 ≤ past a B1 B2.
Proof. exact (Rle_trans _ _ _ (Rmax_r B1 B2) (Rmax_r _ _)). Qed.

(** [is_improper_from f a] is [tends_integral] over [[a, b]] as [b] grows past each [B]. *)
Local Notation from_tends a
  := (tends_integral (fun _ => a%hierarchy) (fun b => b) (fun b => a ≤ b) (fun _ => Unit)
        (fun B b => B ≤ b)).

Lemma improper_from_tends `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a l : R) : is_improper_from f a l -> from_tends a f l.
Proof.
  intros [pf hl]. refine (pf, fun eps he => Trunc_functor (-1) _ (hl eps he)).
  intros [B h]. exact (B; (tt, h)).
Qed.

Lemma tends_improper_from `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a l : R) : from_tends a f l -> is_improper_from f a l.
Proof.
  intros [pf hl]. refine (pf, fun eps he => Trunc_functor (-1) _ (hl eps he)).
  intros [B [_ h]]. exact (B; h).
Qed.

Lemma from_meets `{lem : ExcludedMiddle} `{ua : Univalence}
  : meets_near (fun _ => Unit) (fun B b => B ≤ b).
Proof.
  intros B1 B2 _ _. refine (Rmax B1 B2; (tt, fun b h => _)).
  exact (Rle_trans _ _ _ (Rmax_l _ _) h, Rle_trans _ _ _ (Rmax_r _ _) h).
Qed.

Lemma from_inhabited `{lem : ExcludedMiddle} `{ua : Univalence} (a : R)
  : inhabited_near (fun b => a ≤ b) (fun _ => Unit) (fun B b => B ≤ b).
Proof. intros B _. exact (Rmax a B; (Rmax_r _ _, Rmax_l _ _)). Qed.

Lemma from_near_in (a : R)
  : near_in (fun _ => a) (fun b => b) (fun b => a ≤ b) (fun B b => B ≤ b).
Proof. intros B b _ h. exact h. Qed.

(** * 2. Uniqueness *)

Lemma improper_from_unique `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a l m : R)
  : is_improper_from f a l -> is_improper_from f a m -> l = m.
Proof.
  intros h1 h2. exact (tends_integral_unique from_meets (from_inhabited a) f l m
                         (improper_from_tends _ _ _ h1) (improper_from_tends _ _ _ h2)).
Qed.

(** * 3. Sums and scalars *)

Lemma improper_from_plus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (a l m : R)
  : is_improper_from f a l -> is_improper_from g a m
    -> is_improper_from (fun y => f y + g y) a (l + m).
Proof.
  intros h1 h2. exact (tends_improper_from _ _ _ (tends_integral_plus from_meets (from_near_in a)
                         f g l m (improper_from_tends _ _ _ h1) (improper_from_tends _ _ _ h2))).
Qed.

Lemma improper_from_scal `{lem : ExcludedMiddle} `{ua : Univalence} (k : R) (f : R -> R) (a l : R)
  : is_improper_from f a l -> is_improper_from (fun y => k * f y) a (k * l).
Proof.
  intros h. exact (tends_improper_from _ _ _
                     (tends_integral_scal (from_near_in a) k f l (improper_from_tends _ _ _ h))).
Qed.

(** * 4. Order *)

Lemma improper_from_le `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (a l m : R)
  (hfg : forall y, a ≤ y -> f y ≤ g y)
  : is_improper_from f a l -> is_improper_from g a m -> l ≤ m.
Proof.
  intros h1 h2. exact (tends_integral_le from_meets (from_inhabited a) f g l m
                         (fun _ _ y h _ => hfg y h)
                         (improper_from_tends _ _ _ h1) (improper_from_tends _ _ _ h2)).
Qed.

Example is_improper_from_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a l : R)
  : is_improper_from f a l
    = prod (forall b, a ≤ b -> Riemann_integrable f a b)
           (forall eps, 0 < eps -> merely {B : R & tail_close f a l eps B})
  := idpath.
