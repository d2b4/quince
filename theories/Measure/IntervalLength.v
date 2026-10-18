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
    Dependencies: Reals Axioms, Ring, Inequalities; Hierarchy
    Operations, Notations; HoTT Basics, Types, Truncations,
    Universes.TruncType, Spaces.Nat, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Spaces.Nat.Core
  Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Ring Inequalities.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Open intervals and total lengths *)

Definition open_interval (c d : R) : R -> HProp := fun x => Build_HProp ((c < x) * (x < d)).

Example open_interval_at (c d x : R)
  : open_interval c d x = Build_HProp ((c < x) * (x < d)) := idpath.

Definition length_sum (l : list (R * R)) : R := fold_right (fun p s => (snd p - fst p) + s) 0 l.

Example length_sum_cons (p : R * R) (l : list (R * R))
  : length_sum (p :: l) = (snd p - fst p) + length_sum l := idpath.

Lemma length_sum_app (l l' : list (R * R)) : length_sum (l ++ l') = length_sum l + length_sum l'.
Proof.
  induction l as [| p l IH].
  - exact (Rplus_0_l _)^.
  - change ((snd p - fst p) + length_sum (l ++ l')
            = ((snd p - fst p) + length_sum l) + length_sum l').
    rewrite IH. ring_paths.
Qed.

Lemma Rle_minus_nonneg (c d : R) (p : c ≤ d) : 0 ≤ d - c.
Proof.
  destruct p as [lt | e].
  - exact (Rlt_le_incl _ _ (Rlt_minus_pos _ _ lt)).
  - destruct e. right. ring_paths.
Qed.

Lemma length_sum_nonneg (l : list (R * R)) (h : forall p, InList p l -> fst p ≤ snd p)
  : 0 ≤ length_sum l.
Proof.
  induction l as [| p l IH].
  - exact (Rle_refl 0).
  - exact (Rplus_le_0_compat _ _ (Rle_minus_nonneg _ _ (h p (inl idpath)))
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
Defined.

Example inlist_split_head (x : nat) (l : list nat)
  : inlist_split x (x :: l) (inl idpath) = (nil; (l; idpath)) := idpath.

Section Middle.

  Context {A : Type} (l1 l2 : list A) (m : A).

  Definition inlist_mid_skip (q : A) (i : InList q (l1 ++ l2)) : InList q (l1 ++ m :: l2)
    := equiv_inlist_app l1 (m :: l2) q
         (sum_rec _ inl (fun j => inr (inr j)) ((equiv_inlist_app l1 l2 q)^-1 i)).

  Definition inlist_mid_cases (q : A) (i : InList q (l1 ++ m :: l2))
    : (m = q) + InList q (l1 ++ l2).
  Proof.
    destruct ((equiv_inlist_app l1 (m :: l2) q)^-1 i) as [j | [e | j]].
    - exact (inr (equiv_inlist_app l1 l2 q (inl j))).
    - exact (inl e).
    - exact (inr (equiv_inlist_app l1 l2 q (inr j))).
  Defined.

  Lemma length_mid : length (l1 ++ m :: l2) = S (length (l1 ++ l2)).
  Proof.
    refine (length_app _ _ @ _ @ ap S (length_app _ _)^). exact (nat_add_succ_r _ _).
  Qed.

End Middle.

(** * 3. The length of a finite cover *)

Lemma Rminus_neg (a b : R) (p : b < a) : b - a < 0.
Proof. refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ (Rplus_lt_compat_r _ _ (- a) p))); ring_paths. Qed.

Definition covers_interval (l : list (R * R)) (a b : R) : Type
  := forall x, a ≤ x -> x ≤ b
     -> merely {p : R * R & (InList p l * open_interval (fst p) (snd p) x)%type}.

Example covers_interval_nil (a b : R)
  : covers_interval nil a b
    = forall x, a ≤ x -> x ≤ b -> merely {p : R * R & (Empty * open_interval (fst p) (snd p) x)%type}
  := idpath.

Theorem finite_cover_length (l : list (R * R)) (h : forall p, InList p l -> fst p ≤ snd p)
  (a b : R) (c : covers_interval l a b)
  : b - a ≤ length_sum l.
Proof.
  assert (main : forall (n : nat) (l : list (R * R)), (length l <= n)%nat
                 -> (forall p, InList p l -> fst p ≤ snd p)
                 -> forall a b, covers_interval l a b -> b - a ≤ length_sum l).
  2: exact (main _ l (leq_refl _) h a b c).
  clear l h a b c. intro n. induction n as [| n IH]; intros l len h a b c.
  all: destruct (Rle_lt_dec a b) as [ab | ba];
    [| exact (Rle_trans _ _ _ (Rlt_le_incl _ _ (Rminus_neg _ _ ba)) (length_sum_nonneg l h))].
  - pose proof (c a (Rle_refl a) ab) as w. strip_truncations. destruct w as [p [i _]].
    destruct l as [| q l'].
    + destruct i.
    + destruct (not_lt_zero_r _ len).
  - pose proof (c b ab (Rle_refl b)) as w. strip_truncations.
    destruct w as [[c' d'] [i [cb bd]]]. cbn in cb, bd.
    destruct (inlist_split _ l i) as [l1 [l2 e]].
    assert (h' : forall p, InList p (l1 ++ l2) -> fst p ≤ snd p).
    { intros p j. apply h. rewrite e. exact (inlist_mid_skip l1 l2 _ p j). }
    assert (s : length_sum l = length_sum l1 + ((d' - c') + length_sum l2)).
    { rewrite e. exact (length_sum_app _ _). }
    assert (s' : length_sum (l1 ++ l2) = length_sum l1 + length_sum l2) by exact (length_sum_app _ _).
    rewrite s.
    destruct (Rle_lt_dec a c') as [ac | ca].
    + assert (len' : (length (l1 ++ l2) <= n)%nat).
      { apply leq_pred'. rewrite <- (length_mid l1 l2 (c', d')). rewrite <- e. exact len. }
      assert (c'' : covers_interval (l1 ++ l2) a c').
      { intros x ax xc. pose proof (c x ax (Rle_trans _ _ _ xc (Rlt_le_incl _ _ cb))) as w.
        strip_truncations. destruct w as [q [j ox]]. rewrite e in j.
        destruct (inlist_mid_cases l1 l2 _ q j) as [f | j'].
        - destruct f. destruct (Rlt_not_le _ _ (fst ox) xc).
        - exact (tr (q; (j', ox))). }
      pose proof (IH _ len' h' a c' c'') as r. rewrite s' in r.
      refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rplus_le_compat _ _ _ _
                (Rlt_le_incl _ _ (Rplus_lt_compat_r _ _ (- c') bd)) r))); ring_paths.
    + assert (lt : b - a < d' - c') by exact (Rplus_lt_compat _ _ _ _ bd (Ropp_lt_contravar _ _ ca)).
      assert (n1 : 0 ≤ length_sum l1) by exact (length_sum_nonneg l1 (fun p j => h' p
        (equiv_inlist_app l1 l2 p (inl j)))).
      assert (n2 : 0 ≤ length_sum l2) by exact (length_sum_nonneg l2 (fun p j => h' p
        (equiv_inlist_app l1 l2 p (inr j)))).
      refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rplus_le_compat _ _ _ _ n1
                (Rplus_le_compat _ _ _ _ (Rlt_le_incl _ _ lt) n2)))); ring_paths.
Qed.
