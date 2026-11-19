(** Sine and cosine as power series. Their coefficients are the
    exponential's [1 / k!] times signs [cos_sign k] and [sin_sign k],
    defined together by [(c₀, s₀) = (1, 0)] and
    [(c_{k+1}, s_{k+1}) = (- s_k, c_k)], so the cosine's signs are
    [1, 0, -1, 0, ...] and the sine's [0, 1, 0, -1, ...]. The signs are
    at most 1 in absolute value, so both series are bounded at every
    radius by the exponential's ([ExpSeries.exp_bounded]) and converge
    everywhere by Abel's lemma. [cos 0 = 1] and [sin 0 = 0].

    Original; the definitions by series are the textbook ones.

    Contents:
    1. The signs and coefficients
    2. Bounded at every radius
    3. The sums

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow Sum.
From Quince.Analysis Require Import Sequences Series Radius TaylorPoly ExpSeries.

Local Open Scope hierarchy_scope.

(** * 1. The signs and coefficients *)

Fixpoint trig_sign (k : nat) : R * R
  := match k with
     | O => (1, 0)
     | S k => (- snd (trig_sign k), fst (trig_sign k))
     end.

Definition cos_sign (k : nat) : R := fst (trig_sign k).

Definition sin_sign (k : nat) : R := snd (trig_sign k).

Example cos_sign_2 : cos_sign 2 = neg 1 := idpath.

Example sin_sign_3 : sin_sign 3 = neg 1 := idpath.

Lemma cos_sign_S (k : nat) : cos_sign (S k) = - sin_sign k.
Proof. reflexivity. Qed.

Lemma sin_sign_S (k : nat) : sin_sign (S k) = cos_sign k.
Proof. reflexivity. Qed.

Lemma trig_sign_abs `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) : (Rabs (cos_sign k) ≤ 1) * (Rabs (sin_sign k) ≤ 1).
Proof.
  induction k as [| k [hc hs]].
  - split.
    + exact (Rle_rewrite_l Rabs_R1^ (Rle_refl 1)).
    + exact (Rle_rewrite_l Rabs_R0^ (Rlt_le_incl _ _ Rlt_0_1)).
  - split.
    + rewrite cos_sign_S, Rabs_Ropp. exact hs.
    + rewrite sin_sign_S. exact hc.
Qed.

Definition cos_coef `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) : R := cos_sign k * exp_coef k.

Definition sin_coef `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) : R := sin_sign k * exp_coef k.

Example cos_coef_0 `{lem : ExcludedMiddle} `{ua : Univalence}
  : cos_coef 0 = 1 * exp_coef 0 := idpath.

Example sin_coef_0 `{lem : ExcludedMiddle} `{ua : Univalence}
  : sin_coef 0 = 0 * exp_coef 0 := idpath.

(** * 2. Bounded at every radius *)

Lemma sign_coef_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : nat -> R) (hc : forall k, Rabs (c k) ≤ 1) (r : R) (r0 : 0 < r)
  : ps_bounded (fun k => c k * exp_coef k) r.
Proof.
  refine (Trunc_functor (-1) _ (exp_bounded r r0)). intros [M hM]. exists M. intro n.
  refine (Rle_trans _ _ _ _ (hM n)). rewrite Rabs_mult.
  apply Rmult_le_compat_r; [exact (pow_le r n (Rlt_le_incl _ _ r0)) |].
  exact (Rle_rewrite_r (Rmult_1_l _) (Rmult_le_compat_r _ _ _ (Rabs_pos _) (hc n))).
Qed.

Lemma cos_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
  (r : R) (r0 : 0 < r) : ps_bounded cos_coef r.
Proof. exact (sign_coef_bounded cos_sign (fun k => fst (trig_sign_abs k)) r r0). Qed.

Lemma sin_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
  (r : R) (r0 : 0 < r) : ps_bounded sin_coef r.
Proof. exact (sign_coef_bounded sin_sign (fun k => snd (trig_sign_abs k)) r r0). Qed.

(** * 3. The sums *)

Definition cos_spec `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : {s : R & infinite_sum (fun k => cos_coef k * pow x k) s}
  := abel_cv cos_coef (Rabs x + 1) x (cos_bounded _ (fst (exp_radius x))) (snd (exp_radius x)).

Definition sin_spec `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : {s : R & infinite_sum (fun k => sin_coef k * pow x k) s}
  := abel_cv sin_coef (Rabs x + 1) x (sin_bounded _ (fst (exp_radius x))) (snd (exp_radius x)).

Definition cos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : R := (cos_spec x).1.

Definition sin `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : R := (sin_spec x).1.

Example cos_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : cos x = (cos_spec x).1 := idpath.

Example sin_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : sin x = (sin_spec x).1 := idpath.

Definition cos_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : infinite_sum (fun k => cos_coef k * pow x k) (cos x)
  := (cos_spec x).2.

Definition sin_sum `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) : infinite_sum (fun k => sin_coef k * pow x k) (sin x)
  := (sin_spec x).2.

(** A power series at [0] sums to its constant coefficient. *)
Lemma ps_sum_at_0 `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) : infinite_sum (fun k => a k * pow 0 k) (a 0%nat).
Proof.
  apply (Un_cv_ext (fun _ => a 0%nat)); [| exact (Un_cv_const _)].
  intro n. induction n as [| n IH].
  - cbn. cring_paths.
  - refine (IH @ _).
    change (sum_f_R0 (fun k => a k * pow 0 k) n
            = sum_f_R0 (fun k => a k * pow 0 k) n + a (S n) * (0 * pow 0 n)).
    cring_paths.
Qed.

Theorem cos_0 `{lem : ExcludedMiddle} `{ua : Univalence} : cos 0 = 1.
Proof.
  refine (infinite_sum_unique _ _ _ (cos_sum 0) (ps_sum_at_0 cos_coef) @ _).
  change (1 * / Rfact 0 = 1). rewrite Rfact_O. cfield_paths.
Qed.

Theorem sin_0 `{lem : ExcludedMiddle} `{ua : Univalence} : sin 0 = 0.
Proof.
  refine (infinite_sum_unique _ _ _ (sin_sum 0) (ps_sum_at_0 sin_coef) @ _).
  unfold sin_coef. cbn. cring_paths.
Qed.
