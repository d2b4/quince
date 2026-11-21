(** The rising product [rising x n = x (x + 1) ⋯ (x + n - 1)], and
    the regular points, the reals other than [0, -1, -2, ...]
    ([gamma_regular]), at which no rising product vanishes
    ([rising_neq]). A function with [f (x + 1) = x f x] at every regular
    point has [f (x + n) = rising x n · f x] there
    ([recurrence_rising]), an instance of the same recurrence on any
    set closed under [x ↦ x + 1] ([rising_recurrence_on]).

    Original. The product is the one in E. Artin, The Gamma Function
    (transl. M. Butler, 1964), (2.3) and (2.4), p. 12;
    [Analysis/GammaChordBounds] states (2.3) for [Γ], and
    [Analysis/GammaNegative] uses [recurrence_rising] for (2.4).

    Contents:
    1. The rising product
    2. Regular points

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From HoTT.Spaces.Nat Require Import Core.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The rising product *)


(** [rising x n = x (x + 1) ⋯ (x + n - 1)]. *)
Fixpoint rising (x : R) (n : nat) : R :=
  match n with
  | O => 1
  | S k => rising x k * (x + INR k)
  end.

(** [1 · 2 = 2]. *)
Example rising_example `{ua : Univalence} : rising 1 2 = 1 + 1.
Proof. cbn. cring_paths. Qed.

Lemma rising_pos `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (hx : 0 < x) (n : nat) : 0 < rising x n.
Proof.
  induction n as [| k IH]; cbn [rising].
  - exact Rlt_0_1.
  - apply Rmult_lt_0_compat; [exact IH |]. pose proof (INR_nonneg k). linarith.
Qed.

Lemma rising_shift `{ua : Univalence} (x : R) (n : nat) : rising x (S n) = x * rising (x + 1) n.
Proof.
  induction n as [| k IH].
  - cbn. cring_paths.
  - change (rising x (S k) * (x + INR (S k)) = x * (rising (x + 1) k * (x + 1 + INR k))).
    rewrite IH. cbn [INR]. cring_paths.
Qed.

(** * 2. Regular points *)


(** [x] is not [0, -1, -2, ...]. *)
Definition gamma_regular (x : R) : Type := forall k : nat, x <> - INR k.

Lemma gamma_regular_pos `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (hx : 0 < x) : gamma_regular x.
Proof.
  intros k e. pose proof (INR_nonneg k). rewrite e in hx.
  linarith.
Qed.

(** [-1/2] is regular. *)
Example gamma_regular_example `{lem : ExcludedMiddle} `{ua : Univalence} : gamma_regular (- / 2).
Proof.
  intros k e. pose proof (INR_nonneg k).
  assert (h : 0 < / 2) by exact (Rinv_pos _ Rlt_0_2).
  assert (e' : INR k = / 2) by (refine (_ @ ap (fun t => - t) e^ @ _); cring_paths).
  assert (e2 : / 2 + / 2 = 1) by (cfield_paths; exact (Rlt_neq _ Rlt_0_2)).
  destruct k as [| k].
  - cbn in e'. rewrite <- e' in h. exact (Rlt_irrefl 0 h).
  - cbn [INR] in e'. pose proof (INR_nonneg k).
    linarith.
Qed.

Lemma gamma_regular_neq `{ua : Univalence} (x : R) (h : gamma_regular x) (k : nat) : x + INR k <> 0.
Proof. intro e. apply (h k). refine (_ @ ap (fun t => t - INR k) e @ _); cring_paths. Qed.

Lemma gamma_regular_succ `{ua : Univalence} (x : R) (h : gamma_regular x) : gamma_regular (x + 1).
Proof.
  intros k e. apply (h (S k)). cbn [INR].
  refine (_ @ ap (fun t => t - 1) e @ _); cring_paths.
Qed.

Lemma rising_neq `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (h : gamma_regular x) (n : nat) : rising x n <> 0.
Proof.
  induction n as [| k IH]; cbn [rising].
  - exact (Rlt_neq _ Rlt_0_1).
  - intro e. assert (p : rising x k * (x + INR k) / (x + INR k) = 0)
      by (rewrite e; cring_paths).
    assert (q : rising x k * (x + INR k) / (x + INR k) = rising x k)
      by (cfield_paths; exact (gamma_regular_neq x h k)).
    exact (IH (q^ @ p)).
Qed.

(** The recurrence on any [P] closed under [x ↦ x + 1]: if
    [f (x + 1) = x f x] wherever [P x], then
    [f (x + n) = x (x + 1) ⋯ (x + n - 1) f x] wherever [P x]. *)
Lemma rising_recurrence_on `{ua : Univalence} (P : R -> Type)
  (Psucc : forall x, P x -> P (x + 1)) (f : R -> R)
  (frec : forall x, P x -> f (x + 1) = x * f x)
  (x : R) (h : P x) (n : nat)
  : f (x + INR n) = rising x n * f x.
Proof.
  assert (hP : forall k, P (x + INR k)).
  { intro k. induction k as [| k IHk].
    - cbn [INR]. rewrite Rplus_0_r. exact h.
    - assert (e : x + INR k + 1 = x + INR (S k)) by (cbn [INR]; cring_paths).
      exact (transport P e (Psucc _ IHk)). }
  induction n as [| k IH].
  - cbn [rising INR]. rewrite Rplus_0_r. cring_paths.
  - assert (e : x + INR (S k) = (x + INR k) + 1) by (cbn [INR]; cring_paths).
    rewrite e, (frec _ (hP k)), IH. cbn [rising]. cring_paths.
Qed.

(** A function with the recurrence at every regular point:
    [f (x + n) = x (x + 1) ⋯ (x + n - 1) f x]. *)
Lemma recurrence_rising `{ua : Univalence} (f : R -> R)
  (frec : forall x, gamma_regular x -> f (x + 1) = x * f x)
  (x : R) (h : gamma_regular x) (n : nat)
  : f (x + INR n) = rising x n * f x.
Proof. exact (rising_recurrence_on gamma_regular gamma_regular_succ f frec x h n). Qed.
