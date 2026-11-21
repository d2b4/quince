(** The distance between two reals, [Rdist x y := Rabs (x - y)]:
    non-negative, symmetric, zero exactly on the diagonal, the triangle
    inequality and its form with two half steps, its behaviour under
    addition, opposites and scaling, the two-sided bounds a small
    distance gives and is given by, strictly or not, and the bound on the distance of two
    products.

    Contents:
    1. [Rdist], a metric
    2. Two-sided bounds and products
    3. Example

    Original. The statements follow Rocq Stdlib's Rfunctions.v in
    name; nothing is copied, the proofs are one application each of
    Abs.v and AbsTriangle.v.

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
Local Open Scope hierarchy_scope.

(** * 1. [Rdist], a metric *)

Definition Rdist `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : R := Rabs (x - y).

Lemma Rdist_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : 0 ≤ Rdist x y.
Proof. exact (Rabs_pos (x - y)). Qed.

Lemma Rdist_sym `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : Rdist x y = Rdist y x.
Proof. exact (Rabs_minus_sym x y). Qed.

Lemma Rdist_eq `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : Rdist x x = 0.
Proof. unfold Rdist. refine (ap Rabs _ @ Rabs_R0). cring_paths. Qed.

Lemma Rdist_refl `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : Rdist x y = 0 <-> x = y.
Proof.
  split.
  - intro e. refine (_ @ ap (fun w => w + y) (Rabs_eq_0 (x - y) e) @ _); cring_paths.
  - intro e. destruct e. exact (Rdist_eq x).
Qed.

Lemma Rdist_tri `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y z : R) : Rdist x y ≤ Rdist x z + Rdist z y.
Proof.
  unfold Rdist. refine (Rle_rewrite_l (ap Rabs _) (Rabs_triang (x - z) (z - y))). cring_paths.
Qed.

Lemma Rdist_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b c d : R) : Rdist (a + c) (b + d) ≤ Rdist a b + Rdist c d.
Proof.
  unfold Rdist. refine (Rle_rewrite_l (ap Rabs _) (Rabs_triang (a - b) (c - d))). cring_paths.
Qed.

Lemma Rdist_mult_l `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b c : R) : Rdist (a * b) (a * c) = Rabs a * Rdist b c.
Proof. unfold Rdist. refine (ap Rabs _ @ Rabs_mult a (b - c)). cring_paths. Qed.

Lemma Rdist_opp `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : Rdist (- x) (- y) = Rdist x y.
Proof. unfold Rdist. refine (ap Rabs _ @ Rabs_Ropp (x - y)). cring_paths. Qed.

Lemma Rdist_0_r `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : Rdist x 0 = Rabs x.
Proof. unfold Rdist. apply ap. cring_paths. Qed.

Lemma Rdist_shift `{lem : ExcludedMiddle} `{ua : Univalence}
  (c h : R) : Rdist (c + h) c = Rdist h 0.
Proof. unfold Rdist. apply ap. cring_paths. Qed.

Lemma Rdist_add_r `{lem : ExcludedMiddle} `{ua : Univalence} (x a : R) : Rdist (x + a) x = Rabs a.
Proof. exact (Rdist_shift x a @ Rdist_0_r a). Qed.

Lemma Rdist_plus_same `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y z : R) : Rdist (x + z) (y + z) = Rdist x y.
Proof. unfold Rdist. apply ap. cring_paths. Qed.

(** Two steps each shorter than [e / 2] make one shorter than [e]. *)
Lemma Rdist_halves `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y z e : R) : Rdist x y < e / 2 -> Rdist y z < e / 2 -> Rdist x z < e.
Proof.
  intros h1 h2. refine (Rle_lt_trans _ _ _ (Rdist_tri x z y) _).
  refine (Rlt_rewrite_r _ (Rplus_lt_compat _ _ _ _ h1 h2)).
  refine (_ @ ap (mult e) (Rinv_l 2 (Rlt_neq 2 Rlt_0_2)) @ Rmult_1_r e). cring_paths.
Qed.

(** * 2. Two-sided bounds and products *)

Lemma Rdist_lt_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y e : R) : Rdist x y < e -> (y - e < x) * (x < y + e).
Proof.
  intro H. destruct (Rabs_def2 (x - y) e H) as [H1 H2]. split.
  - refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rplus_lt_compat_r _ _ y H2))); cring_paths.
  - refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rplus_lt_compat_r _ _ y H1))); cring_paths.
Qed.

Lemma Rdist_lt_of_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y e : R) : y - e < x -> x < y + e -> Rdist x y < e.
Proof.
  intros H1 H2. unfold Rdist. apply Rabs_def1.
  - refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rplus_lt_compat_r _ _ (- y) H2))); cring_paths.
  - refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rplus_lt_compat_r _ _ (- y) H1))); cring_paths.
Qed.

Lemma Rdist_le_of_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y e : R) : y - e ≤ x -> x ≤ y + e -> Rdist x y ≤ e.
Proof.
  intros h1 h2. apply Rabs_le.
  - refine (Rle_rewrite_l (x := y - e - y) _ (Rplus_le_compat_r _ _ (- y) h1)). cring_paths.
  - refine (Rle_rewrite_r (y := y + e - y) _ (Rplus_le_compat_r _ _ (- y) h2)). cring_paths.
Qed.

(** The distance of two products, as the algebra of limits splits it. *)
Lemma Rdist_mult_bound `{lem : ExcludedMiddle} `{ua : Univalence} (a b c d : R)
  : Rdist (a * b) (c * d) ≤ Rabs a * Rdist b d + Rabs d * Rdist a c.
Proof.
  unfold Rdist.
  refine (Rle_rewrite_l (ap Rabs _)
            (Rle_rewrite_r (ap011 plus (Rabs_mult a (b - d)) (Rabs_mult d (a - c)))
               (Rabs_triang (a * (b - d)) (d * (a - c))))).
  cring_paths.
Qed.

(** * 3. Example *)

Example Rdist_example `{lem : ExcludedMiddle} `{ua : Univalence} : Rdist 1 0 = 1.
Proof. unfold Rdist. refine (ap Rabs _ @ Rabs_R1). cring_paths. Qed.
