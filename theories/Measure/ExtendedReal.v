(** The extended non-negative reals [[0, ∞]]. An element of
    [ennreal] is a finite non-negative real [fin x hx] or [infty], as the
    sum of the non-negative reals with [Unit] (Combinatorics' [maybe],
    which the Measure layer does not import). The order compares
    finite values as reals and puts [infty] above everything; it is a
    partial order with [0] least. Addition is that of the reals on
    finite values and [infty] otherwise. Multiplication is that of the
    reals on finite values, [infty] times [infty] is [infty], and
    [infty] times a finite [x] is [infty] unless [x] is [0], when it
    is [0], the convention of measure theory. Both operations are
    commutative and associative with units [0] and [1], multiplication
    distributes over addition, and both are monotone. Sums and products
    of finite elements are finite, and so is an element below a finite
    one. The tactic
    [ennreal_solve] splits every element into its finite and infinite
    cases and decides which finite values are zero.

    Original; the statements are the textbook ones (Folland, Real
    Analysis, chapter 0, the extended real number system, and section
    2.1 for [0 · ∞ = 0]), with Mathlib's [ENNReal] read for the
    encoding and the shapes.

    Contents:
    1. The carrier
    2. The order
    3. Addition
    4. Multiplication
    5. Finiteness

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The carrier *)

Definition nonneg_real : Type := {x : R & 0 ≤ x}.

Definition ennreal : Type := nonneg_real + Unit.

Definition fin (x : R) (hx : 0 ≤ x) : ennreal := inl (x; hx).

Definition infty : ennreal := inr tt.

Lemma path_fin `{ua : Univalence}
    (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : x = y) : fin x hx = fin y hy.
Proof. exact (ap inl (path_sigma_hprop (x; hx) (y; hy) e)). Qed.

Lemma fin_inj (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : fin x hx = fin y hy) : x = y.
Proof. exact (ap pr1 (path_sum_inl Unit e)). Qed.

(** * 2. The order *)

Global Instance ennreal_le : Le ennreal
  := fun a b => match a, b with
                | inl x, inl y => x.1 ≤ y.1
                | _, inr _ => Unit
                | inr _, inl _ => Empty
                end.

Global Instance ennreal_zero : Zero ennreal := fin 0 (Rle_refl 0).

Global Instance ennreal_one `{ua : Univalence} : One ennreal := fin 1 (Rlt_le_incl _ _ Rlt_0_1).

Example fin_le (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) : (fin x hx ≤ fin y hy) = (x ≤ y) := idpath.

Example le_infty_at (a : ennreal) : (a ≤ infty) = Unit
  := match a with inl _ => idpath | inr _ => idpath end.

Global Instance ispartialorder_ennreal `{ua : Univalence} : IsPartialOrder ennreal.
Proof.
  repeat split.
  - intros [x | []] [y | []]; exact _.
  - intros [x | []]; [exact (Rle_refl _) | exact tt].
  - intros [x | []] [y | []] [z | []]; cbn; try (intros; exact tt); try (intros; contradiction).
    exact (Rle_trans _ _ _).
  - intros [[x hx] | []] [[y hy] | []]; cbn; try (intros; contradiction).
    + intros p q. exact (path_fin x y hx hy (Rle_antisym _ _ p q)).
    + intros _ _. reflexivity.
Qed.

Lemma le_infty (a : ennreal) : a ≤ infty.
Proof. destruct a; exact tt. Qed.

Lemma zero_le (a : ennreal) : 0 ≤ a.
Proof. destruct a as [[x hx] | []]; [exact hx | exact tt]. Qed.

Lemma le_zero_eq `{ua : Univalence} (a : ennreal) (p : a ≤ 0) : a = 0.
Proof. exact (antisymmetry (≤) _ _ p (zero_le a)). Qed.

Lemma infty_le (a : ennreal) (h : infty ≤ a) : a = infty.
Proof. destruct a as [x | []]; [destruct h | reflexivity]. Qed.

(** * 3. Addition *)

Global Instance ennreal_plus `{ua : Univalence} : Plus ennreal
  := fun a b => match a, b with
                | inl x, inl y => fin (x.1 + y.1) (Rplus_le_0_compat _ _ x.2 y.2)
                | _, _ => infty
                end.

Example fin_plus `{ua : Univalence} (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y)
  : fin x hx + fin y hy = fin (x + y) (Rplus_le_0_compat _ _ hx hy) := idpath.

Example plus_infty_at `{ua : Univalence} (a : ennreal) : a + infty = infty
  := match a with inl _ => idpath | inr _ => idpath end.

(** Tactics outlive only a section they are defined outside. *)
Ltac ennreal_cases :=
  repeat match goal with
         | a : ennreal |- _ => destruct a as [[?x ?hx] | []]
         end; cbn.

Lemma ennreal_plus_comm `{ua : Univalence} (a b : ennreal) : a + b = b + a.
Proof. ennreal_cases; try reflexivity. apply path_fin. cring_paths. Qed.

Lemma ennreal_plus_assoc `{ua : Univalence} (a b c : ennreal) : a + (b + c) = (a + b) + c.
Proof. ennreal_cases; try reflexivity. apply path_fin. cring_paths. Qed.

Lemma ennreal_plus_zero_l `{ua : Univalence} (a : ennreal) : 0 + a = a.
Proof. ennreal_cases; try reflexivity. apply path_fin. cring_paths. Qed.

Lemma ennreal_plus_le_compat_r `{ua : Univalence} (a b c : ennreal) (p : a ≤ b) : a + c ≤ b + c.
Proof.
  ennreal_cases; try exact tt; try contradiction.
  exact (Rplus_le_compat_r _ _ _ p).
Qed.

Lemma ennreal_le_plus_r `{lem : ExcludedMiddle} `{ua : Univalence} (a b : ennreal) : a ≤ a + b.
Proof.
  ennreal_cases; try exact tt. linarith.
Qed.

(** * 4. Multiplication *)

Definition scale_infty `{lem : ExcludedMiddle} `{ua : Univalence} (x : nonneg_real) : ennreal
  := match Rle_lt_dec x.1 0 with inl _ => 0 | inr _ => infty end.

Global Instance ennreal_mult `{lem : ExcludedMiddle} `{ua : Univalence} : Mult ennreal
  := fun a b => match a, b with
                | inl x, inl y => fin (x.1 * y.1) (Rmult_le_pos _ _ x.2 y.2)
                | inl x, inr _ => scale_infty x
                | inr _, inl y => scale_infty y
                | inr _, inr _ => infty
                end.

Lemma zero_of_le_zero (x : R) (hx : 0 ≤ x) (l : x ≤ 0) : x = 0.
Proof. exact (Rle_antisym _ _ l hx). Qed.

Lemma mult_pos_le_zero `{ua : Univalence}
    (x y : R) (hx : 0 < x) (hy : 0 < y) (l : x * y ≤ 0) : Empty.
Proof. exact (Rlt_not_le _ _ (Rmult_lt_0_compat _ _ hx hy) l). Qed.

Ltac ennreal_decide :=
  repeat match goal with
         | |- context [Rle_lt_dec ?u ?v] => destruct (Rle_lt_dec u v)
         end; cbn.

Ltac ennreal_zeros :=
  repeat match goal with
         | hx : 0 ≤ ?x, l : ?x ≤ 0 |- _ =>
             is_var x; destruct (zero_of_le_zero x hx l)^; clear l
         end.

Ltac ennreal_contra :=
  apply Empty_rec;
  first [ match goal with
          | h1 : 0 < ?x, h2 : 0 < ?y, l : ?x * ?y ≤ 0 |- _ => exact (mult_pos_le_zero x y h1 h2 l)
          end
        | refine (Rlt_irrefl 0 _); linarith ].

(** Split every [ennreal] into its finite and infinite cases, decide
    which finite values are zero, and close what is left by [ring] or
    by a contradiction among the signs. *)
Ltac ennreal_solve :=
  ennreal_cases; cbn in *; repeat (unfold scale_infty; cbn; ennreal_decide; ennreal_zeros);
  try reflexivity; try exact tt; try contradiction;
  try (apply path_fin; cring_paths); try ennreal_contra; try linarith.

Example mult_infty_zero `{lem : ExcludedMiddle} `{ua : Univalence} : (0 : ennreal) * infty = 0.
Proof. ennreal_solve. Qed.

Lemma mult_fin_infty `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (hx : 0 < x) : fin x (Rlt_le_incl _ _ hx) * infty = infty.
Proof. ennreal_solve. Qed.

Lemma ennreal_mult_comm `{lem : ExcludedMiddle} `{ua : Univalence} (a b : ennreal) : a * b = b * a.
Proof. ennreal_solve. Qed.

Lemma ennreal_mult_assoc `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b c : ennreal) : a * (b * c) = (a * b) * c.
Proof. ennreal_solve. Qed.

Lemma ennreal_mult_one_l `{lem : ExcludedMiddle} `{ua : Univalence} (a : ennreal) : 1 * a = a.
Proof. ennreal_solve. Qed.

Lemma ennreal_mult_zero_l `{lem : ExcludedMiddle} `{ua : Univalence} (a : ennreal) : 0 * a = 0.
Proof. ennreal_solve. Qed.

Lemma ennreal_mult_plus_distr_l `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b c : ennreal) : a * (b + c) = a * b + a * c.
Proof. ennreal_solve. Qed.

Lemma ennreal_mult_le_compat_r `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b c : ennreal) (p : a ≤ b) : a * c ≤ b * c.
Proof. ennreal_solve. exact (Rmult_le_compat_r _ _ _ hx p). Qed.

(** * 5. Finiteness *)

Lemma finite_le (a b : ennreal) (p : a ≤ b) (hb : b <> infty) : a <> infty.
Proof.
  destruct b as [y | []]; [| destruct (hb idpath)].
  destruct a as [x | []]; [intros q; exact (inl_ne_inr _ _ q) | destruct p].
Qed.

Lemma finite_plus `{ua : Univalence}
    (a b : ennreal) (ha : a <> infty) (hb : b <> infty) : a + b <> infty.
Proof.
  destruct a as [x | []]; [| destruct (ha idpath)].
  destruct b as [y | []]; [| destruct (hb idpath)].
  intros q; exact (inl_ne_inr _ _ q).
Qed.

Lemma finite_plus_l `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : ennreal) (h : a + b <> infty) : a <> infty.
Proof. exact (finite_le a (a + b) (ennreal_le_plus_r a b) h). Qed.

Lemma mult_ne_infty `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : ennreal) (ha : a <> infty) (hb : b <> infty) : a * b <> infty.
Proof.
  destruct a as [x | []]; [| destruct (ha idpath)].
  destruct b as [y | []]; [| destruct (hb idpath)].
  exact (inl_ne_inr _ _).
Qed.

Lemma finite_scale `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : nonneg_real) (a : ennreal) (ha : a <> infty) : inl c * a <> infty.
Proof. exact (mult_ne_infty (inl c) a (inl_ne_inr _ _) ha). Qed.
