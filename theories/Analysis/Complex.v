(** The complex numbers [C] as pairs of reals, with real part [Re] and
    imaginary part [Im]: a commutative ring under the componentwise sum
    and [(a, b) (c, d) = (ac - bd, ad + bc)], and a decidable field with
    [/ (a, b) = (a / (a² + b²), - b / (a² + b²))], so that [/ 0 = 0] as
    for the reals. Paths in [C] are decidable, the reals embed as a
    ring map [C_of_R], [Ci] squares to [-1], and every [z] is
    [Re z + Ci Im z].

    Original. Statements from M. Beck, G. Marchesi, D. Pixton and
    L. Sabalka, A First Course in Complex Analysis, edition 1.6 (2025):
    Definition 1.1.1 and Proposition 1.1.2 (p. 2), and the formula for
    [z⁻¹] after Proposition 1.3.3 (p. 10).

    Contents:
    1. The type and its paths
    2. The operations
    3. The commutative ring
    4. The decidable field
    5. The reals and [Ci]

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Ring Field CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. The type and its paths *)

Record C := Build_C { Re : R ; Im : R }.
Bind Scope hierarchy_scope with C.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them.
    The instances are defined in the section and declared after it. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Definition path_C (z w : C) (p : Re z = Re w) (q : Im z = Im w) : z = w.
Proof. destruct z as [a b], w as [c d]. cbn in p, q. destruct p, q. reflexivity. Defined. (* computes: path_C_refl *)

Example path_C_refl (a b : R) : path_C (Build_C a b) (Build_C a b) idpath idpath = idpath.
Proof. reflexivity. Qed.

Definition C_decpaths : DecidablePaths C.
Proof.
  intros z w. destruct (R_decpaths (Re z) (Re w)) as [p | np].
  - destruct (R_decpaths (Im z) (Im w)) as [q | nq].
    + exact (inl (path_C z w p q)).
    + exact (inr (fun e => nq (ap Im e))).
  - exact (inr (fun e => np (ap Re e))).
Defined. (* computes: the decision is by cases on the two real decisions *)

Definition C_ishset : IsHSet C := @hset_decpaths C C_decpaths.

(** * 2. The operations *)

Definition C_zero : Zero C := Build_C 0 0.
Definition C_one : One C := Build_C 1 0.
Definition C_plus : Plus C := fun z w => Build_C (Re z + Re w) (Im z + Im w).
Definition C_neg : Neg C := fun z => Build_C (- Re z) (- Im z).
Definition C_mult : Mult C
  := fun z w => Build_C (Re z * Re w - Im z * Im w) (Re z * Im w + Im z * Re w).

(** The squared modulus, [Re z² + Im z²]; ComplexModulus takes its root. *)
Definition C_norm_sq (z : C) : R := Re z * Re z + Im z * Im z.

Definition C_inv : Inv C
  := fun z => Build_C (Re z / C_norm_sq z) (- Im z / C_norm_sq z).

End Classical.

#[export] Existing Instances C_decpaths C_ishset C_zero C_one C_plus C_neg C_mult C_inv.

Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Example C_mult_parts (a b c d : R)
  : Build_C a b * Build_C c d = Build_C (a * c - b * d) (a * d + b * c).
Proof. reflexivity. Qed.

(** * 3. The commutative ring *)

(** Each law of [C] is two laws of [R], one per part. *)
Local Ltac C_parts := intros; apply path_C; cbn; cring_paths.

Definition C_cring : IsCommutativeRing C.
Proof.
  repeat constructor; try exact _; C_parts.
Qed.

End Classical.

#[export] Existing Instance C_cring.

Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 4. The decidable field *)

Lemma C_norm_sq_nonneg (z : C) : 0 ≤ C_norm_sq z.
Proof.
  unfold C_norm_sq. pose proof (Rle_0_sqr (Re z)). pose proof (Rle_0_sqr (Im z)). linarith.
Qed.

(** [Re z² + Im z²] vanishes only at [0]: a nonzero part makes it positive. *)
Lemma C_norm_sq_zero (z : C) (e : C_norm_sq z = 0) : z = 0.
Proof.
  unfold C_norm_sq in e. pose proof (Rle_0_sqr (Re z)) as a. pose proof (Rle_0_sqr (Im z)) as b.
  assert (e1 : Re z * Re z + Im z * Im z ≤ 0) by (right; exact e).
  apply path_C; cbn.
  - destruct (R_decpaths (Re z) 0) as [p | np]; [exact p |].
    pose proof (Rsqr_pos _ np). assert (k : 0 < 0) by linarith. destruct (Rlt_irrefl 0 k).
  - destruct (R_decpaths (Im z) 0) as [p | np]; [exact p |].
    pose proof (Rsqr_pos _ np). assert (k : 0 < 0) by linarith. destruct (Rlt_irrefl 0 k).
Qed.

Lemma C_norm_sq_pos (z : C) (ne : z <> 0) : 0 < C_norm_sq z.
Proof.
  destruct (C_norm_sq_nonneg z) as [l | e]; [exact l |].
  destruct (ne (C_norm_sq_zero z e^)).
Qed.

Definition C_decfield : IsDecField C.
Proof.
  constructor.
  - exact _.
  - intro e. exact (R1_neq_R0 (ap Re e)).
  - apply path_C; cbn; cring_paths.
  - intros z ne. pose proof (C_norm_sq_pos z ne) as p. apply path_C; cbn.
    + unfold C_norm_sq in *. cfield_lra.
    + unfold C_norm_sq in *. cfield_lra.
Qed.

End Classical.

#[export] Existing Instance C_decfield.

Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 5. The reals and [Ci] *)

Definition C_of_R (x : R) : C := Build_C x 0.

Definition Ci : C := Build_C 0 1.

Example Re_C_of_R (x : R) : Re (C_of_R x) = x.
Proof. reflexivity. Qed.

Example Im_Ci : Im Ci = 1.
Proof. reflexivity. Qed.

Lemma C_of_R_plus (x y : R) : C_of_R (x + y) = C_of_R x + C_of_R y.
Proof. apply path_C; cbn; cring_paths. Qed.

Lemma C_of_R_mult (x y : R) : C_of_R (x * y) = C_of_R x * C_of_R y.
Proof. apply path_C; cbn; cring_paths. Qed.

Lemma C_of_R_neg (x : R) : C_of_R (- x) = - C_of_R x.
Proof. apply path_C; cbn; cring_paths. Qed.

Lemma Ci_sq : Ci * Ci = - (1 : C).
Proof. apply path_C; cbn; cring_paths. Qed.

Lemma C_parts (z : C) : z = C_of_R (Re z) + Ci * C_of_R (Im z).
Proof. apply path_C; cbn; cring_paths. Qed.

End Classical.
