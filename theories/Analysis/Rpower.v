(** Real powers, defined as Rpower x y = exp (y * ln x), with the
    exponent laws, negative exponents and reciprocal bases, agreement
    with the natural-number power on the positive reals, and monotonicity in the exponent and the base.

    Original. The definition and the lemma names follow Rocq Stdlib's
    Rpower.v; nothing is copied.

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Inequalities Pow.
From Quince.Analysis Require Import Exp Ln.
Local Open Scope hierarchy_scope.

Definition Rpower `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : R := exp (y * ln x).

Example Rpower_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : Rpower x y = exp (y * ln x) := idpath.

Lemma Rpower_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : 0 < Rpower x y.
Proof. exact (exp_pos _). Qed.

Lemma Rpower_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y z : R) : Rpower z (x + y) = Rpower z x * Rpower z y.
Proof.
  unfold Rpower. refine (ap exp _ @ exp_plus _ _). cring_paths.
Qed.

Lemma Rpower_mult `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y z : R) : Rpower (Rpower x y) z = Rpower x (y * z).
Proof.
  unfold Rpower. refine (ap exp _). rewrite ln_exp. cring_paths.
Qed.

Lemma Rpower_O `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : Rpower x 0 = 1.
Proof.
  unfold Rpower. refine (ap exp _ @ exp_0). cring_paths.
Qed.

Lemma Rpower_1 `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 < x -> Rpower x 1 = x.
Proof.
  intro Hx. unfold Rpower. refine (ap exp _ @ exp_ln x Hx). cring_paths.
Qed.

Lemma Rpower_pow `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (x : R) : 0 < x -> Rpower x (INR n) = pow x n.
Proof.
  intro Hx. unfold Rpower.
  refine (ap exp _ @ exp_ln _ (pow_lt x n Hx)).
  exact (ln_pow x n Hx)^.
Qed.

(** The logarithm of a power, a base of [1], the power of a product,
    one factor split off the exponent, and monotonicity in the exponent above [1] and in the base. *)

Lemma ln_Rpower `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R) : ln (Rpower a b) = b * ln a.
Proof. exact (ln_exp _). Qed.

Lemma Rpower_base_1 `{lem : ExcludedMiddle} `{ua : Univalence} (s : R) : Rpower 1 s = 1.
Proof. unfold Rpower. rewrite ln_1. refine (ap exp _ @ exp_0). cring_paths. Qed.

Lemma Rpower_mult_base `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b z : R) (ha : 0 < a) (hb : 0 < b)
  : Rpower (a * b) z = Rpower a z * Rpower b z.
Proof.
  unfold Rpower. rewrite (ln_mult a b ha hb), <- exp_plus. apply ap. cring_paths.
Qed.

Lemma Rpower_pred `{lem : ExcludedMiddle} `{ua : Univalence}
  (x s : R) (hx : 0 < x) : Rpower x s = Rpower x (s - 1) * x.
Proof.
  refine (_ @ ap (fun z => Rpower x (s - 1) * z) (Rpower_1 x hx)).
  rewrite <- Rpower_plus. apply (ap (Rpower x)). cring_paths.
Qed.

(** A negative exponent, and a power of a reciprocal. *)

Lemma Rpower_neg `{lem : ExcludedMiddle} `{ua : Univalence}
  (x s : R) : Rpower x (- s) = / Rpower x s.
Proof. unfold Rpower. refine (ap exp _ @ exp_Ropp _). cring_paths. Qed.

Lemma Rpower_neg_one `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (hx : 0 < x) : Rpower x (- 1) = / x.
Proof. rewrite Rpower_neg. exact (ap inv (Rpower_1 x hx)). Qed.

Lemma Rpower_inv_base `{lem : ExcludedMiddle} `{ua : Univalence}
  (x s : R) (hx : 0 < x) : Rpower (/ x) s = / Rpower x s.
Proof.
  unfold Rpower. rewrite (ln_Rinv x hx). refine (ap exp _ @ exp_Ropp _). cring_paths.
Qed.

Lemma Rpower_le_exponent `{lem : ExcludedMiddle} `{ua : Univalence}
  (t u v : R) (ht : 1 ≤ t) (uv : u ≤ v) : Rpower t u ≤ Rpower t v.
Proof.
  apply exp_le. pose proof (ln_le 1 t Rlt_0_1 ht) as l. rewrite ln_1 in l.
  exact (Rmult_le_compat_r _ _ _ l uv).
Qed.

Lemma Rpower_le_base `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b e : R) (he : 0 ≤ e) (ha : 0 < a) (ab : a ≤ b)
  : Rpower a e ≤ Rpower b e.
Proof. exact (exp_le _ _ (Rmult_le_compat_l _ _ _ he (ln_le a b ha ab))). Qed.

Example Rpower_base_1_at_2 `{lem : ExcludedMiddle} `{ua : Univalence}
  : Rpower 1 2 = 1 := Rpower_base_1 2.
