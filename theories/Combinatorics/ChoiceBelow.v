(** Finite choice below a bound: from merely a witness for each [k <
    m], merely one function giving all of them ([choice_below]), built
    by induction on [m] with [below_or], which follows [g] below [m]
    and returns [y] from [m] on. No choice principle is assumed, since
    the choices are finitely many.

    Moved on 2026-10-31 from [Topology/UrysohnStages], where it chose
    the opens of a stage of Urysohn's lemma, so that [Logic/] can use
    it for bounded quantification ([Logic/DioMany]). Original, written
    for that file's proof of Urysohn's lemma, whose source is in its
    header.

    The largest value below a bound ([max_below], [le_max_below]) was
    moved here on 2026-10-31 from [Complexity/PolyBound], so that
    [Logic/DioBoundedAll] can bound the entries it codes.

    Contents:
    1. Choices below a bound
    2. The largest value below a bound

    Layer: Combinatorics.
    Dependencies: HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.

(** * 1. Choices below a bound *)

(** [g k] below [m], and [y] from [m] on. *)
Definition below_or {Y : Type} (m : nat) (y : Y) (g : nat -> Y) (k : nat) : Y
  := match leq_dichotomy (S k) m with inl _ => g k | inr _ => y end.

Example below_or_two : (below_or 2 0%nat S 1, below_or 2 0%nat S 2) = (2%nat, 0%nat) := idpath.

(** Finitely many mere choices give merely a choice function. *)
Lemma choice_below {Y : Type} (y0 : Y) (P : nat -> Y -> Type) (m : nat)
  (h : forall k, (k < m)%nat -> merely {y : Y & P k y})
  : merely {g : nat -> Y & forall k, (k < m)%nat -> P k (g k)}.
Proof.
  induction m as [| m IH].
  - exact (tr (fun _ => y0; fun k l => Empty_rec (not_lt_zero_r k l))).
  - pose proof (IH (fun k l => h k (leq_succ_r l))) as hg. pose proof (h m (leq_refl _)) as hy.
    strip_truncations. destruct hg as [g hg], hy as [y hy].
    refine (tr (below_or m y g; fun k l => _)). unfold below_or.
    destruct (leq_dichotomy (S k) m) as [l' | g']; [exact (hg k l') |].
    exact (transport (fun j => P j y) (leq_antisym (leq_pred' g') (leq_pred' l)) hy).
Qed.

(** * 2. The largest value below a bound *)

(** The largest of [f 0], ..., [f (m - 1)], and [0] for [m = 0]. *)
Fixpoint max_below (f : nat -> nat) (m : nat) : nat
  := match m with
     | O => O
     | S m => nat_max (max_below f m) (f m)
     end.

Example max_below_id : max_below (fun n => n) 3 = 2%nat := idpath.

Lemma le_max_below (f : nat -> nat) (m n : nat) : (n < m)%nat -> (f n <= max_below f m)%nat.
Proof.
  induction m as [|m IH]; intro h.
  - contradiction (not_lt_zero_r _ h).
  - cbn. destruct (leq_succ_dichotomy h) as [p | l].
    + rewrite (ap nat_pred p : n = m). exact (leq_nat_max_r _ _).
    + exact (leq_trans (IH l) (leq_nat_max_l _ _)).
Qed.
