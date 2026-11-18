(** Convex functions on a subset of the reals. A function [f] is convex
    on [C] when [f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y] for
    [x] and [y] in [C] and [t] in [[0, 1]]. Convexity passes to smaller
    subsets, sums and non-negative multiples; affine functions, the
    square and the absolute value are convex on the whole line.

    Original; Boyd and Vandenberghe, *Convex Optimization*, sections
    3.1 and 3.2 (the definition, examples, operations that preserve
    convexity), for the statements.

    Contents:
    1. Convex functions
    2. Operations that preserve convexity
    3. Examples

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Universes.TruncType.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle.
From Quince.Algebra Require Import Module Convex.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Convex functions *)

(** Convexity of a real function is Algebra/Convex's [IsConvexFun] at
    the reals as a module over themselves, where [scalar t x] is
    [t * x]. *)
Definition IsConvexOn (C : R -> HProp) (f : R -> R) : Type := IsConvexFun R C f.

Example isconvexon_at (C : R -> HProp) (f : R -> R)
  : IsConvexOn C f
    = forall x y t, C x -> C y -> 0 ≤ t -> t ≤ 1
      -> f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y
  := idpath.

(** Convexity introduced from, and used as, the inequality stated with
    the reals' product, so that [cring_paths] and [cfield_paths] read
    it. *)
Definition convex_on_intro {C : R -> HProp} {f : R -> R}
  (h : forall x y t, C x -> C y -> 0 ≤ t -> t ≤ 1
       -> f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y)
  : IsConvexOn C f
  := h.

Definition convex_on_at {C : R -> HProp} {f : R -> R} (hf : IsConvexOn C f) (x y t : R)
  : C x -> C y -> 0 ≤ t -> t ≤ 1 -> f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y
  := hf x y t.

(** * 2. Operations that preserve convexity *)

Section Operations.

  Context (C : R -> HProp).

  Definition convex_on_subset (D : R -> HProp) (p : subset D C) (f : R -> R)
    (hf : IsConvexOn C f)
    : IsConvexOn D f
    := fun x y t dx dy => hf x y t (p x dx) (p y dy).

  Lemma convex_plus (f g : R -> R) (hf : IsConvexOn C f) (hg : IsConvexOn C g)
    : IsConvexOn C (fun x => f x + g x).
  Proof.
    intros x y t cx cy p q.
    refine (Rle_rewrite_r _ (Rplus_le_compat _ _ _ _ (hf x y t cx cy p q) (hg x y t cx cy p q))).
    cring_paths.
  Qed.

  Lemma convex_scal (c : R) (pc : 0 ≤ c) (f : R -> R) (hf : IsConvexOn C f)
    : IsConvexOn C (fun x => c * f x).
  Proof.
    intros x y t cx cy p q.
    refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ pc (hf x y t cx cy p q))). cring_paths.
  Qed.

End Operations.

(** * 3. Examples *)

Lemma convex_affine (a b : R) : IsConvexOn ⊤ (fun x => a * x + b).
Proof. apply convex_on_intro; intros x y t _ _ _ _. right. cring_paths. Qed.

Lemma convex_square : IsConvexOn ⊤ (fun x => x * x).
Proof.
  apply convex_on_intro; intros x y t _ _ p q.
  refine (Rle_rewrite_r _ (Rle_plus_nonneg _ ((t * (1 - t)) * ((x - y) * (x - y)))
            (Rmult_le_pos _ _ (Rmult_le_pos _ _ p (sub_nonneg_of_le _ _ q)) (Rle_0_sqr _)))).
  cring_paths.
Qed.

Lemma convex_abs : IsConvexOn ⊤ Rabs.
Proof.
  apply convex_on_intro; intros x y t _ _ p q.
  refine (Rle_trans _ _ _ (Rabs_triang _ _) (Rle_rewrite_r _ (Rle_refl _))).
  rewrite Rabs_mult, Rabs_mult, (Rabs_pos_eq t p), (Rabs_pos_eq (1 - t) (sub_nonneg_of_le _ _ q)).
  reflexivity.
Qed.

End Classical.
