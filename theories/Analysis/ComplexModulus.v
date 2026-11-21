(** Conjugation and the modulus on the complex numbers. The conjugate
    [Cconj (a, b) = (a, - b)] is an involutive automorphism of the
    field, and [z Cconj z] is the real [Re z² + Im z²]. The modulus
    [Cmod z = sqrt (Re z² + Im z²)] is non-negative, vanishes only at
    [0], is multiplicative, agrees with [Rabs] on the reals, bounds the
    real and imaginary parts and is bounded by their sum, and satisfies
    the triangle inequality [Cmod (z + w) ≤ Cmod z + Cmod w].

    Original. Statements from M. Beck, G. Marchesi, D. Pixton and
    L. Sabalka, A First Course in Complex Analysis, edition 1.6 (2025):
    Definition 1.2.2 (p. 5), Definition 1.3.1 (p. 9), Proposition
    1.3.3 (p. 10) but its (i), on [exp (i φ)], with (c) for [/ z] and
    (g), (h) as [z + Cconj z = 2 Re z] and [z - Cconj z = 2 i Im z],
    and Proposition 1.3.4 (p. 11), whose proof, expanding
    [Cmod (z + w)²] and bounding [Re (z Cconj w)] by [Cmod z Cmod w], is
    the one followed here.

    Contents:
    1. Conjugation
    2. The modulus
    3. The parts and the triangle inequality

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Field CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt Complex.
Local Open Scope hierarchy_scope.

(** * 1. Conjugation *)

Definition Cconj (z : C) : C := Build_C (Re z) (- Im z).

Example Cconj_Ci `{ua : Univalence} : Cconj Ci = - Ci.
Proof. apply path_C; cbn; cring_paths. Qed.

Lemma Cconj_plus `{ua : Univalence} (z w : C) : Cconj (z + w) = Cconj z + Cconj w.
Proof. apply path_C; cbn; cring_paths. Qed.

Lemma Cconj_mult `{ua : Univalence} (z w : C) : Cconj (z * w) = Cconj z * Cconj w.
Proof. apply path_C; cbn; cring_paths. Qed.

Lemma Cconj_neg `{ua : Univalence} (z : C) : Cconj (- z) = - Cconj z.
Proof. apply path_C; cbn; cring_paths. Qed.

Lemma Cconj_involutive `{ua : Univalence} (z : C) : Cconj (Cconj z) = z.
Proof. apply path_C; cbn; cring_paths. Qed.

Lemma C_norm_sq_conj `{ua : Univalence} (z : C) : C_norm_sq (Cconj z) = C_norm_sq z.
Proof. unfold C_norm_sq; cbn; cring_paths. Qed.

Lemma Cconj_inv `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) : Cconj (/ z) = / Cconj z.
Proof.
  apply path_C; cbn; rewrite C_norm_sq_conj; cbn; cring_paths.
Qed.

Lemma Cmult_conj `{ua : Univalence} (z : C) : z * Cconj z = C_of_R (C_norm_sq z).
Proof. apply path_C; unfold C_norm_sq; cbn; cring_paths. Qed.

Lemma Cplus_conj `{ua : Univalence} (z : C) : z + Cconj z = C_of_R (2 * Re z).
Proof. apply path_C; cbn; cring_paths. Qed.

Lemma Cminus_conj `{ua : Univalence} (z : C) : z - Cconj z = Ci * C_of_R (2 * Im z).
Proof. apply path_C; cbn; cring_paths. Qed.

(** * 2. The modulus *)

Definition Cmod `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) : R := sqrt (C_norm_sq z).

Lemma Cmod_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) : 0 ≤ Cmod z.
Proof. exact (sqrt_pos _). Qed.

Lemma Cmod_sq `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) : Cmod z * Cmod z = C_norm_sq z.
Proof. exact (sqrt_sqrt _ (C_norm_sq_nonneg z)). Qed.

Lemma Cmod_zero_eq `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) (e : Cmod z = 0) : z = 0.
Proof.
  apply C_norm_sq_zero. refine ((Cmod_sq z)^ @ _). rewrite e. cring_paths.
Qed.

Lemma Cmod_C_of_R `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : Cmod (C_of_R x) = Rabs x.
Proof.
  apply sqrt_unique; [exact (Rabs_pos x) |].
  unfold C_norm_sq; cbn. rewrite <- Rabs_mult, (Rabs_pos_eq _ (Rle_0_sqr x)). cring_paths.
Qed.

Example Cmod_0 `{lem : ExcludedMiddle} `{ua : Univalence} : Cmod 0 = 0.
Proof. refine (Cmod_C_of_R 0 @ _). exact (Rabs_pos_eq _ (Rle_refl 0)). Qed.

Lemma Cmod_1 `{lem : ExcludedMiddle} `{ua : Univalence} : Cmod 1 = 1.
Proof. refine (Cmod_C_of_R R1 @ _). exact (Rabs_pos_eq (1 : R) (Rlt_le_incl _ _ Rlt_0_1)). Qed.

Lemma Cmod_pos `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) (ne : z <> 0) : 0 < Cmod z.
Proof.
  destruct (Cmod_nonneg z) as [l | e]; [exact l |].
  destruct (ne (Cmod_zero_eq z e^)).
Qed.

Lemma C_sub_neq `{ua : Univalence} (z p : C) (n : z <> p) : z - p <> 0.
Proof.
  intro e. apply n. pose proof (ap Re e) as a. pose proof (ap Im e) as b. cbn in a, b.
  apply path_C; [refine (_ @ ap (fun x => x + Re p) a @ _) | refine (_ @ ap (fun x => x + Im p) b @ _)];
    cring_paths.
Qed.

Lemma Cmod_plus_1_pos `{lem : ExcludedMiddle} `{ua : Univalence} (l : C) : 0 < Cmod l + 1.
Proof. pose proof (Cmod_nonneg l). pose proof Rlt_0_1. linarith. Qed.

Lemma Cmod_unit `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) (e : x * x + y * y = 1) : Cmod (Build_C x y) = 1.
Proof.
  assert (n : C_norm_sq (Build_C x y) = C_norm_sq (C_of_R 1)).
  { unfold C_norm_sq. cbn. refine (e @ _). cring_paths. }
  refine (ap sqrt n @ Cmod_C_of_R 1 @ Rabs_right _ _). apply Rlt_le_incl, Rlt_0_1.
Qed.

Lemma Cmod_sub_self `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) : Cmod (z - z) = 0.
Proof. refine (ap Cmod (path_C _ 0 _ _) @ Cmod_0); cbn; cring_paths. Qed.

Example Cmod_Ci `{lem : ExcludedMiddle} `{ua : Univalence} : Cmod Ci = 1.
Proof. apply sqrt_unique; [exact (Rlt_le_incl _ _ Rlt_0_1) |]. unfold C_norm_sq; cbn; cring_paths. Qed.

Lemma Cmod_conj `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) : Cmod (Cconj z) = Cmod z.
Proof. unfold Cmod. exact (ap sqrt (C_norm_sq_conj z)). Qed.

Lemma Cmod_neg `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) : Cmod (- z) = Cmod z.
Proof. unfold Cmod, C_norm_sq. cbn. apply ap. cring_paths. Qed.

Lemma C_norm_sq_mult `{ua : Univalence} (z w : C) : C_norm_sq (z * w) = C_norm_sq z * C_norm_sq w.
Proof. unfold C_norm_sq; cbn; cring_paths. Qed.

Theorem Cmod_mult `{lem : ExcludedMiddle} `{ua : Univalence}
  (z w : C) : Cmod (z * w) = Cmod z * Cmod w.
Proof.
  unfold Cmod. rewrite C_norm_sq_mult.
  exact (sqrt_mult_nonneg _ _ (C_norm_sq_nonneg z) (C_norm_sq_nonneg w)).
Qed.

Lemma Cmod_inv `{lem : ExcludedMiddle} `{ua : Univalence}
  (z : C) (ne : z <> 0) : Cmod (/ z) = / Cmod z.
Proof.
  pose proof (Cmod_pos z ne) as p.
  assert (e : Cmod z * Cmod (/ z) = 1).
  { rewrite <- Cmod_mult, (decfield_mult_inv z ne). exact Cmod_1. }
  transitivity (/ Cmod z * (Cmod z * Cmod (/ z))).
  - cfield_lra.
  - rewrite e. cring_paths.
Qed.

(** * 3. The parts and the triangle inequality *)

Lemma Rabs_Re_le `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) : Rabs (Re z) ≤ Cmod z.
Proof.
  apply abs_le_sqrt. unfold C_norm_sq. pose proof (Rle_0_sqr (Im z)). linarith.
Qed.

Lemma Rabs_Im_le `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) : Rabs (Im z) ≤ Cmod z.
Proof.
  apply abs_le_sqrt. unfold C_norm_sq. pose proof (Rle_0_sqr (Re z)). linarith.
Qed.

(** [Cmod z ≤ |Re z| + |Im z|]: the right side squared exceeds
    [Re z² + Im z²] by [2 |Re z| |Im z|]. *)
Lemma Cmod_le_parts `{lem : ExcludedMiddle} `{ua : Univalence}
  (z : C) : Cmod z ≤ Rabs (Re z) + Rabs (Im z).
Proof.
  pose proof (Rabs_pos (Re z)) as a. pose proof (Rabs_pos (Im z)) as b.
  rewrite <- (sqrt_square (Rabs (Re z) + Rabs (Im z))) by linarith.
  apply sqrt_le_mono; [exact (C_norm_sq_nonneg z) |].
  assert (sq : forall x : R, Rabs x * Rabs x = x * x).
  { intro x. rewrite <- Rabs_mult. exact (Rabs_pos_eq _ (Rle_0_sqr x)). }
  assert (e : (Rabs (Re z) + Rabs (Im z)) * (Rabs (Re z) + Rabs (Im z))
              = C_norm_sq z + 2 * (Rabs (Re z) * Rabs (Im z))).
  { unfold C_norm_sq. rewrite <- (sq (Re z)), <- (sq (Im z)). cring_paths. }
  rewrite e. pose proof (Rmult_le_pos _ _ a b). linarith.
Qed.

Theorem Cmod_triangle `{lem : ExcludedMiddle} `{ua : Univalence}
  (z w : C) : Cmod (z + w) ≤ Cmod z + Cmod w.
Proof.
  pose proof (Cmod_nonneg z) as a. pose proof (Cmod_nonneg w) as b.
  rewrite <- (sqrt_square (Cmod z + Cmod w)) by linarith.
  apply sqrt_le_mono; [exact (C_norm_sq_nonneg _) |].
  (** [Re (z Cconj w)] is the cross term, at most [Cmod z Cmod w]. *)
  pose proof (Rle_trans _ _ _ (Rle_abs (Re (z * Cconj w))) (Rabs_Re_le (z * Cconj w))) as k.
  rewrite Cmod_mult, Cmod_conj in k.
  assert (e1 : C_norm_sq (z + w) = C_norm_sq z + C_norm_sq w + 2 * Re (z * Cconj w)).
  { unfold C_norm_sq; cbn; cring_paths. }
  assert (e2 : (Cmod z + Cmod w) * (Cmod z + Cmod w)
               = C_norm_sq z + C_norm_sq w + 2 * (Cmod z * Cmod w)).
  { rewrite <- (Cmod_sq z), <- (Cmod_sq w). cring_paths. }
  rewrite e1, e2. linarith.
Qed.

Lemma Cmod_triang_inv `{lem : ExcludedMiddle} `{ua : Univalence}
  (z l : C) : Cmod z ≤ Cmod (z - l) + Cmod l.
Proof.
  assert (e : z = (z - l) + l) by (apply path_C; cbn; cring_paths).
  refine (Rle_rewrite_l (ap Cmod e^) (Cmod_triangle (z - l) l)).
Qed.
