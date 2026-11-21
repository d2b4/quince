(** Iteration of an equivalence by a binary integer: [binint_iter f n]
    is [f] applied [n] times, its inverse for negative [n]; iterating
    by the successor or the predecessor applies [f] or its inverse once
    more, on either side.

    Re-proved from Coq-HoTT Spaces.BinInt.Equiv onto the Quince tower,
    with upstream's proofs, over Numbers/BinInt's constructors [Zneg],
    [Z0], [Zpos]. Differences: upstream's [iter_binint_pred_l] and
    [iter_binint_pred_r] are [binint_iter_pred_l] and
    [binint_iter_pred_r], as the successor's lemmas are named. The
    kernel's [int_iter] is the same iteration over [Int].

    Contents:
    1. Iteration by binary integers
    2. Iteration and the successor and predecessor

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Spaces.BinInt.Equiv; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 95 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Numbers Require Import Pos PosOps PosLaws BinInt
  BinIntOps BinIntLaws.

Local Set Universe Minimization ToSet.
Local Open Scope positive_scope.
Local Open Scope binint_scope.

(** * 1. Iteration by binary integers *)

Definition binint_iter {A} (f : A -> A) `{!IsEquiv f} (n : BinInt) : A -> A
  := match n with
      | Zneg n => fun x => pos_iter f^-1 n x
      | Z0 => idmap
      | Zpos n => fun x => pos_iter f n x
     end.

Example binint_iter_succ_neg_two : binint_iter equiv_binint_succ (-2) 5 = 3
  := idpath.

(** Iteration by arbitrary integers requires the endofunction to be an equivalence, so that we can define a negative iteration by using its inverse. *)


(** * 2. Iteration and the successor and predecessor *)

Definition binint_iter_succ_l {A} (f : A -> A) `{IsEquiv _ _ f}
  (n : BinInt) (a : A)
  : binint_iter f (binint_succ n) a = f (binint_iter f n a).
Proof.
  destruct n as [n| |n]; trivial.
  + revert n f H a.
    srapply pos_peano_ind.
    { intros f H a.
      symmetry.
      apply eisretr. }
    hnf; intros n p f H a.
    refine (ap (fun x => _ x _) _ @ _).
    1: rewrite binint_neg_pos_succ.
    1: exact (eisretr binint_succ (Zneg n)).
    apply moveL_equiv_M.
    cbn; symmetry.
    srapply pos_iter_succ_l.
  + cbn.
    rewrite pos_add_1_r.
    srapply pos_iter_succ_l.
Qed.

Definition binint_iter_succ_r {A} (f : A -> A) `{IsEquiv _ _ f}
  (n : BinInt) (a : A) : binint_iter f (binint_succ n) a = binint_iter f n (f a).
Proof.
   destruct n as [n| |n]; trivial.
+ revert n f H a.
  srapply pos_peano_ind.
  { intros f H a.
    symmetry.
    apply eissect. }
  hnf; intros n p f H a.
  rewrite binint_neg_pos_succ.
  refine (ap (fun x => _ x _) _ @ _).
  1: exact (eisretr binint_succ (Zneg n)).
  cbn; rewrite pos_add_1_r.
  rewrite pos_iter_succ_r.
  rewrite eissect.
  reflexivity.
+ cbn.
  rewrite pos_add_1_r.
  srapply pos_iter_succ_r.
Qed.

Definition binint_iter_pred_l {A} (f : A -> A) `{IsEquiv _ _ f}
  (n : BinInt) (a : A)
: binint_iter f (binint_pred n) a = f^-1 (binint_iter f n a).
Proof.
  destruct n as [n| |n]; trivial.
  + cbn; rewrite pos_add_1_r.
    by rewrite pos_iter_succ_l.
  + revert n.
    srapply pos_peano_ind.
    - cbn; symmetry; apply eissect.
    - hnf; intros p q.
      rewrite <- pos_add_1_r.
      change (binint_pred (Zpos (p + 1)%pos))
        with (binint_pred (binint_succ (Zpos p))).
      rewrite binint_pred_succ.
      change (Zpos (p + 1)%pos)
        with (binint_succ (Zpos p)).
      rewrite binint_iter_succ_l.
      symmetry.
      apply eissect.
Qed.

Definition binint_iter_pred_r {A} (f : A -> A) `{IsEquiv _ _ f}
  (n : BinInt) (a : A)
: binint_iter f (binint_pred n) a = binint_iter f n (f^-1 a).
Proof.
  revert f H n a.
  destruct n as [n| |n]; trivial;
  induction n as [|n nH] using pos_peano_ind; trivial.
  2: hnf; intros; apply symmetry, eisretr.
  all: rewrite <- pos_add_1_r.
  all: intro a.
  1: change (Zneg (n + 1)%pos) with (binint_pred (Zneg n)).
  2: change (Zpos (n + 1)%pos) with (binint_succ (Zpos n)).
  1: rewrite <- 2 binint_neg_pos_succ.
  1: cbn; apply pos_iter_succ_r.
  rewrite binint_pred_succ.
  rewrite binint_iter_succ_r.
  rewrite eisretr.
  reflexivity.
Qed.
