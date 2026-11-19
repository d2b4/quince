(** Finite covers of a closed interval by open intervals. A list of
    pairs [(c, d)] with [c ≤ d] stands for the open intervals [(c, d)];
    its total length is the sum of the [d - c]. If the open intervals
    of such a list cover the closed interval [[a, b]], their total
    length is at least [b - a]. The proof is by induction on the length
    of the list: an interval [(c, d)] of the list contains [b]; if
    [c < a] it alone is longer than [[a, b]], and otherwise the rest of
    the list covers [[a, c]].

    Original; Folland, *Real Analysis*, section 1.5, and Royden,
    *Real Analysis*, chapter 2, proposition 1, for the statement and
    the argument.

    Contents:
    1. Open intervals and total lengths
    2. Splitting a list at a member
    3. The length of a finite cover

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory Operations Notations
  OrderedSquares CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Open intervals and total lengths *)

Definition open_interval (c d : R) : R -> HProp := fun x => Build_HProp ((c < x) * (x < d)).

Example open_interval_at (c d x : R)
  : open_interval c d x = Build_HProp ((c < x) * (x < d)) := idpath.

Definition length_sum (l : list (R * R)) : R := fold_right (fun p s => (snd p - fst p) + s) 0 l.

Example length_sum_cons (p : R * R) (l : list (R * R))
  : length_sum (p :: l) = (snd p - fst p) + length_sum l := idpath.

Lemma length_sum_app `{ua : Univalence}
    (l l' : list (R * R)) : length_sum (l ++ l') = length_sum l + length_sum l'.
Proof.
  induction l as [| p l IH].
  - exact (Rplus_0_l _)^.
  - change ((snd p - fst p) + length_sum (l ++ l')
            = ((snd p - fst p) + length_sum l) + length_sum l').
    rewrite IH. cring_paths.
Qed.

Lemma length_sum_nonneg `{ua : Univalence}
    (l : list (R * R)) (h : forall p, InList p l -> fst p ≤ snd p)
  : 0 ≤ length_sum l.
Proof.
  induction l as [| p l IH].
  - exact (Rle_refl 0).
  - exact (Rplus_le_0_compat _ _ (sub_nonneg_of_le _ _ (h p (inl idpath)))
             (IH (fun q i => h q (inr i)))).
Qed.

(** * 2. Splitting a list at a member *)

Definition inlist_split {A : Type} (x : A) (l : list A) (i : InList x l)
  : {l1 : list A & {l2 : list A & l = l1 ++ x :: l2}}.
Proof.
  induction l as [| y l IH].
  - destruct i.
  - destruct i as [e | i].
    + destruct e. exact (nil; (l; idpath)).
    + destruct (IH i) as [l1 [l2 e]]. exact (y :: l1; (l2; ap (cons y) e)).
Defined. (* data: its value is computed with *)

Example inlist_split_head (x : nat) (l : list nat)
  : inlist_split x (x :: l) (inl idpath) = (nil; (l; idpath)) := idpath.

Section Middle.

  Definition inlist_mid_skip
      {A : Type} (l1 l2 : list A) (m : A)
      (q : A) (i : InList q (l1 ++ l2)) : InList q (l1 ++ m :: l2)
    := equiv_inlist_app l1 (m :: l2) q
         (sum_rec _ inl (fun j => inr (inr j)) ((equiv_inlist_app l1 l2 q)^-1 i)).

  Definition inlist_mid_cases
      {A : Type} (l1 l2 : list A) (m : A) (q : A) (i : InList q (l1 ++ m :: l2))
    : (m = q) + InList q (l1 ++ l2).
  Proof.
    destruct ((equiv_inlist_app l1 (m :: l2) q)^-1 i) as [j | [e | j]].
    - exact (inr (equiv_inlist_app l1 l2 q (inl j))).
    - exact (inl e).
    - exact (inr (equiv_inlist_app l1 l2 q (inr j))).
  Defined. (* data: its value is computed with *)

  Lemma length_mid
      {A : Type} (l1 l2 : list A) (m : A) : length (l1 ++ m :: l2) = S (length (l1 ++ l2)).
  Proof.
    refine (length_app _ _ @ _ @ ap S (length_app _ _)^). exact (nat_add_succ_r _ _).
  Qed.

End Middle.

(** * 3. The length of a finite cover *)

Lemma Rminus_neg `{ua : Univalence} (a b : R) (p : b < a) : b - a < 0.
Proof. refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rplus_lt_compat_r _ _ (- a) p))); cring_paths. Qed.

Definition covers_interval (l : list (R * R)) (a b : R) : Type
  := forall x, a ≤ x -> x ≤ b
     -> merely {p : R * R & (InList p l * open_interval (fst p) (snd p) x)%type}.

Example covers_interval_nil (a b : R)
  : covers_interval nil a b
    = forall x, a ≤ x -> x ≤ b -> merely {p : R * R & (Empty * open_interval (fst p) (snd p) x)%type}
  := idpath.

(** Dropping the interval [(c, d)] that holds [b] from a cover of
    [[a, b]] leaves a cover of [[a, c]]. *)
Lemma covers_interval_drop (l1 l2 : list (R * R)) (a b c d : R)
  (cv : covers_interval (l1 ++ (c, d) :: l2) a b) (cb : c < b)
  : covers_interval (l1 ++ l2) a c.
Proof.
  intros x ax xc. pose proof (cv x ax (Rle_trans _ _ _ xc (Rlt_le_incl _ _ cb))) as w.
  strip_truncations. destruct w as [q [j ox]].
  destruct (inlist_mid_cases l1 l2 _ q j) as [f | j'].
  - destruct f. destruct (Rlt_not_le _ _ (fst ox) xc).
  - exact (tr (q; (j', ox))).
Qed.

(** The two cases at the interval [(c, d)] holding [b]: if [a ≤ c],
    the rest covers [[a, c]]; if [c < a], [(c, d)] alone is longer. *)
Lemma cover_length_cases `{lem : ExcludedMiddle} `{ua : Univalence}
    (l1 l2 : list (R * R)) (a b c d : R)
  (h : forall p, InList p (l1 ++ l2) -> fst p ≤ snd p) (bd : b < d)
  (rest : a ≤ c -> c - a ≤ length_sum (l1 ++ l2))
  : b - a ≤ length_sum l1 + ((d - c) + length_sum l2).
Proof.
  rewrite length_sum_app in rest.
  destruct (Rle_lt_dec a c) as [ac | ca]; [pose proof (rest ac); linarith |].
  pose proof (length_sum_nonneg l1 (fun p j => h p (equiv_inlist_app l1 l2 p (inl j)))).
  pose proof (length_sum_nonneg l2 (fun p j => h p (equiv_inlist_app l1 l2 p (inr j)))).
  linarith.
Qed.

(** The theorem for lists of length at most [n], by induction on [n]. *)
Lemma finite_cover_length_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (l : list (R * R)) (len : (length l <= n)%nat)
  (h : forall p, InList p l -> fst p ≤ snd p) (a b : R) (cv : covers_interval l a b)
  : b - a ≤ length_sum l.
Proof.
  revert l len h a b cv. induction n as [| n IH]; intros l len h a b cv.
  all: destruct (Rle_lt_dec a b) as [ab | ba];
    [| exact (Rle_trans _ _ _ (Rlt_le_incl _ _ (Rminus_neg _ _ ba)) (length_sum_nonneg l h))].
  - pose proof (cv a (Rle_refl a) ab) as w. strip_truncations. destruct w as [p [i _]].
    destruct l as [| q l']; [destruct i | destruct (not_lt_zero_r _ len)].
  - pose proof (cv b ab (Rle_refl b)) as w. strip_truncations.
    destruct w as [[c d] [i [cb bd]]]. cbn in cb, bd.
    destruct (inlist_split _ l i) as [l1 [l2 e]]. destruct e^.
    rewrite length_sum_app. rewrite length_mid in len.
    pose (h' := fun p j => h p (inlist_mid_skip l1 l2 (c, d) p j)).
    refine (cover_length_cases l1 l2 a b c d h' bd _).
    intros _. exact (IH _ (leq_pred' len) h' a c (covers_interval_drop l1 l2 a b c d cv cb)).
Qed.

Theorem finite_cover_length `{lem : ExcludedMiddle} `{ua : Univalence}
    (l : list (R * R)) (h : forall p, InList p l -> fst p ≤ snd p)
  (a b : R) (c : covers_interval l a b)
  : b - a ≤ length_sum l.
Proof. exact (finite_cover_length_le _ l (leq_refl _) h a b c). Qed.
