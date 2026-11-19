(** Limits and derivatives of finite sums of functions, and a squeeze to
    zero. A sum over a list of functions each with a limit at [x0] has
    the sum of the limits there, and likewise for derivatives; so does a
    sum over [Fin n], and over any finite type, through an enumeration,
    which exists merely, as a limit is a proposition. A function bounded
    in absolute value by one tending to 0 tends to 0, and so does its
    absolute value. A sum over a list of converging sequences converges
    to the sum of the limits. Example: the sum of
    the identity over a two-element list tends to [2 x0].

    Original; nothing copied.

    Contents:
    1. A squeeze to zero
    2. Sums over a list
    3. Sums over [Fin n] and over a finite type
    4. Examples

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations Monoid CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Abs Dist.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum.
From Quince.Analysis Require Import Sequences LimitAlgebra FunctionLimits Derivatives.
Local Open Scope hierarchy_scope.

(** * 1. A squeeze to zero *)

Lemma limit_squeeze_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (x0 : R) (h : forall x, Rabs (f x) ≤ g x)
  (hg : limit_pt g x0 0)
  : limit_pt f x0 0.
Proof.
  intros eps he. refine (near_mono _ _ _ _ (hg eps he)). intros x q.
  unfold Rdist in *. assert (e : forall z : R, z - 0 = z) by (intros; cring_paths).
  rewrite e in *. exact (Rle_lt_trans _ _ _ (Rle_trans _ _ _ (h x) (Rle_abs _)) q).
Qed.

Lemma limit_abs_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (x0 : R) (h : limit_pt f x0 0)
  : limit_pt (fun y => Rabs (f y)) x0 0.
Proof.
  intros eps he. refine (near_mono _ _ _ _ (h eps he)). intros y q.
  unfold Rdist in *. assert (e : forall z : R, z - 0 = z) by (intros; cring_paths).
  rewrite e in *. rewrite Rabs_Rabsolu. exact q.
Qed.

(** * 2. Sums over a list *)

Lemma limit_list_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  {B : Type} (l : list B) (F : B -> R -> R) (L : B -> R) (x0 : R)
  (h : forall b, limit_pt (F b) x0 (L b))
  : limit_pt (fun x => list_sum (list_map (fun b => F b x) l)) x0 (list_sum (list_map L l)).
Proof.
  induction l as [| b l IH].
  - exact (limit_const 0 x0).
  - exact (limit_plus _ _ x0 _ _ (h b) IH).
Qed.

Lemma derivable_pt_lim_list_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  {B : Type} (l : list B) (F : B -> R -> R) (L : B -> R) (x : R)
  (h : forall b, derivable_pt_lim (F b) x (L b))
  : derivable_pt_lim (fun y => list_sum (list_map (fun b => F b y) l)) x
      (list_sum (list_map L l)).
Proof.
  induction l as [| b l IH].
  - exact (derivable_pt_lim_const 0 x).
  - exact (derivable_pt_lim_plus _ _ x _ _ (h b) IH).
Qed.

(** For sequences: a sum over a list of sequences each converging on
    the list converges to the sum of the limits. *)
Lemma CV_list_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  {B : Type} (l : list B) (u : B -> nat -> R) (L : B -> R)
  (h : forall b, InList b l -> Un_cv (u b) (L b))
  : Un_cv (fun n => list_sum (list_map (fun b => u b n) l)) (list_sum (list_map L l)).
Proof.
  induction l as [| b l IH].
  - exact (Un_cv_const 0).
  - exact (CV_plus _ _ _ _ (h b (inl idpath)) (IH (fun c i => h c (inr i)))).
Qed.

(** * 3. Sums over [Fin n] and over a finite type *)

Lemma limit_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (F : Fin n -> R -> R) (L : Fin n -> R) (x0 : R)
  (h : forall j, limit_pt (F j) x0 (L j))
  : limit_pt (fun x => sum_fin n (fun j => F j x)) x0 (sum_fin n L).
Proof.
  induction n as [| n IH].
  - exact (limit_const 0 x0).
  - exact (limit_plus _ _ x0 _ _ (IH _ _ (fun j => h (inl j))) (h (inr tt))).
Qed.

(** Over any instance of the commutative monoid [(R, +, 0)], so that it
    applies whichever instance the caller's [fsum] carries. *)
Theorem limit_fsum `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} `{!IsCommutativeMonoid (A := R) plus zero} {X : Type} `{Finite X}
  (F : X -> R -> R) (L : X -> R) (x0 : R)
  (h : forall x, limit_pt (F x) x0 (L x))
  : limit_pt (fun y => fsum (fun x => F x y)) x0 (fsum L).
Proof.
  refine (Trunc_rec (fun e => _) (merely_equiv_fin X)).
  rewrite (fsum_enum _ e L).
  refine (limit_ext _ _ _ _ (fun y => (fsum_enum _ e (fun x => F x y))^) _).
  exact (limit_sum_fin _ _ _ x0 (fun j => h _)).
Qed.

(** * 4. Examples *)

Example limit_list_sum_two `{lem : ExcludedMiddle} `{ua : Univalence} (x0 : R)
  : limit_pt (fun x => list_sum (list_map (fun _ : Unit => x) (tt :: tt :: nil))) x0
      (list_sum (list_map (fun _ : Unit => x0) (tt :: tt :: nil))).
Proof. exact (limit_list_sum _ (fun _ x => x) (fun _ => x0) x0 (fun _ => limit_id x0)). Qed.
