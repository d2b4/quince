(** Piecewise-linear functions on an interval. A function [f] is
    piecewise linear on [[a, b]] with knots [l] when it satisfies the
    chord identity [(y - x) f(z) = (y - z) f(x) + (z - x) f(y)] for all
    [a ≤ x ≤ z ≤ y ≤ b] with no knot strictly between [x] and [y]: it is
    affine on each closed interval free of knots. The knot list need be
    neither sorted nor free of repeats, so the knots of a sum are the
    two lists appended. Affine maps, sums, finite sums and scalar
    multiples are piecewise linear with the same knots.

    Original; Bach, *Learning Theory from First Principles* (author's
    PDF of May 26, 2025), section 9.3.1, p. 256, for the notion
    ("continuous piecewise affine"); the knot-list form is this file's.

    Contents:
    1. Piecewise linearity
    2. Closure under affine maps, sums and scalars
    3. The nearest point of a list on one side

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import List ListLength FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived.
From Quince.Combinatorics Require Import ListSum.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Piecewise linearity *)

(** No knot of [l] lies strictly between [x] and [y]. *)
Definition knot_free (l : list R) (x y : R) : Type
  := forall t, InList t l -> x < t -> t < y -> Empty.

Example knot_free_nil (x y : R) : knot_free nil x y := fun t e _ _ => e.

Definition IsPwlOn (f : R -> R) (a b : R) (l : list R) : Type
  := forall x z y, a ≤ x -> x ≤ z -> z ≤ y -> y ≤ b -> knot_free l x y
     -> (y - x) * f z = (y - z) * f x + (z - x) * f y.

Example ispwlon_unfold (f : R -> R) (a b : R) (l : list R)
  : IsPwlOn f a b l
    = forall x z y, a ≤ x -> x ≤ z -> z ≤ y -> y ≤ b -> knot_free l x y
      -> (y - x) * f z = (y - z) * f x + (z - x) * f y
  := idpath.

(** * 2. Closure under affine maps, sums and scalars *)

Lemma pwl_affine (c d a b : R) (l : list R) : IsPwlOn (fun x => c * x + d) a b l.
Proof. intros x z y _ _ _ _ _. cring_paths. Qed.

Lemma pwl_id (a b : R) (l : list R) : IsPwlOn (fun x => x) a b l.
Proof. intros x z y _ _ _ _ _. cring_paths. Qed.

Lemma pwl_const (c a b : R) (l : list R) : IsPwlOn (fun _ => c) a b l.
Proof. intros x z y _ _ _ _ _. cring_paths. Qed.

Lemma pwl_weaken (f : R -> R) (a b : R) (l l' : list R)
  (h : forall t, InList t l -> InList t l') (hf : IsPwlOn f a b l)
  : IsPwlOn f a b l'.
Proof. intros x z y h1 h2 h3 h4 k. exact (hf x z y h1 h2 h3 h4 (fun t ht => k t (h t ht))). Qed.

Lemma pwl_plus (f g : R -> R) (a b : R) (l : list R)
  (hf : IsPwlOn f a b l) (hg : IsPwlOn g a b l)
  : IsPwlOn (fun x => f x + g x) a b l.
Proof.
  intros x z y h1 h2 h3 h4 k.
  transitivity ((y - x) * f z + (y - x) * g z). { cring_paths. }
  rewrite (hf x z y h1 h2 h3 h4 k), (hg x z y h1 h2 h3 h4 k). cring_paths.
Qed.

(** With two knot lists, the sum has their concatenation. *)
Corollary pwl_plus_app (f g : R -> R) (a b : R) (l1 l2 : list R)
  (hf : IsPwlOn f a b l1) (hg : IsPwlOn g a b l2)
  : IsPwlOn (fun x => f x + g x) a b (l1 ++ l2).
Proof.
  apply pwl_plus.
  - exact (pwl_weaken f a b l1 _ (fun t ht => equiv_inlist_app l1 l2 t (inl ht)) hf).
  - exact (pwl_weaken g a b l2 _ (fun t ht => equiv_inlist_app l1 l2 t (inr ht)) hg).
Qed.

Lemma pwl_scal (c : R) (f : R -> R) (a b : R) (l : list R) (hf : IsPwlOn f a b l)
  : IsPwlOn (fun x => c * f x) a b l.
Proof.
  intros x z y h1 h2 h3 h4 k.
  transitivity (c * ((y - x) * f z)). { cring_paths. }
  rewrite (hf x z y h1 h2 h3 h4 k). cring_paths.
Qed.

Lemma pwl_sum_fin (k : nat) (f : Fin k -> R -> R) (a b : R) (l : list R)
  (hf : forall i, IsPwlOn (f i) a b l)
  : IsPwlOn (fun x => sum_fin k (fun i => f i x)) a b l.
Proof.
  induction k as [|k IH].
  - intros x z y _ _ _ _ _. cbn. cring_paths.
  - exact (pwl_plus _ _ a b l (IH (fun i => f (inl i)) (fun i => hf (inl i))) (hf (inr tt))).
Qed.

(** * 3. The nearest point of a list on one side *)

(** The greatest point of [P] satisfying [Q], unless every point
    satisfies [Q'], where each point satisfies exactly one of the two.
    With [Q k := k ≤ x] it is the nearest point of [P] at or below [x]. *)
Lemma list_max_such (Q Q' : R -> Type) (dQ : forall k, Q k + Q' k)
  (nQ : forall k, Q k -> Q' k -> Empty) (P : list R)
  : ({s : R & InList s P * Q s * (forall k, InList k P -> Q k -> k ≤ s)}
     + (forall k, InList k P -> Q' k))%type.
Proof.
  induction P as [|p P IH].
  - right. intros k [].
  - destruct (dQ p) as [hp | hp].
    + left. destruct IH as [[s [[hs hsQ] hmax]] | hall].
      * destruct (Rle_lt_dec p s) as [hps | hsp].
        -- refine (s; ((inr hs, hsQ), _)). intros k [e | hk] hk'.
           ++ destruct e. exact hps.
           ++ exact (hmax k hk hk').
        -- refine (p; ((inl idpath, hp), _)). intros k [e | hk] hk'.
           ++ destruct e. exact (Rle_refl _).
           ++ exact (Rle_trans _ _ _ (hmax k hk hk') (Rlt_le_incl _ _ hsp)).
      * refine (p; ((inl idpath, hp), _)). intros k [e | hk] hk'.
        -- destruct e. exact (Rle_refl _).
        -- destruct (nQ k hk' (hall k hk)).
    + destruct IH as [[s [[hs hsQ] hmax]] | hall].
      * left. refine (s; ((inr hs, hsQ), _)). intros k [e | hk] hk'.
        -- destruct e. destruct (nQ _ hk' hp).
        -- exact (hmax k hk hk').
      * right. intros k [e | hk].
        -- destruct e. exact hp.
        -- exact (hall k hk).
Qed.

(** The least point of [P] satisfying [Q], unless every point satisfies
    [Q']. *)
Lemma list_min_such (Q Q' : R -> Type) (dQ : forall k, Q k + Q' k)
  (nQ : forall k, Q k -> Q' k -> Empty) (P : list R)
  : ({u : R & InList u P * Q u * (forall k, InList k P -> Q k -> u ≤ k)}
     + (forall k, InList k P -> Q' k))%type.
Proof.
  induction P as [|p P IH].
  - right. intros k [].
  - destruct (dQ p) as [hp | hp].
    + left. destruct IH as [[u [[hu huQ] hmin]] | hall].
      * destruct (Rle_lt_dec u p) as [hup | hpu].
        -- refine (u; ((inr hu, huQ), _)). intros k [e | hk] hk'.
           ++ destruct e. exact hup.
           ++ exact (hmin k hk hk').
        -- refine (p; ((inl idpath, hp), _)). intros k [e | hk] hk'.
           ++ destruct e. exact (Rle_refl _).
           ++ exact (Rle_trans _ _ _ (Rlt_le_incl _ _ hpu) (hmin k hk hk')).
      * refine (p; ((inl idpath, hp), _)). intros k [e | hk] hk'.
        -- destruct e. exact (Rle_refl _).
        -- destruct (nQ k hk' (hall k hk)).
    + destruct IH as [[u [[hu huQ] hmin]] | hall].
      * left. refine (u; ((inr hu, huQ), _)). intros k [e | hk] hk'.
        -- destruct e. destruct (nQ _ hk' hp).
        -- exact (hmin k hk hk').
      * right. intros k [e | hk].
        -- destruct e. exact hp.
        -- exact (hall k hk).
Qed.

End Classical.
