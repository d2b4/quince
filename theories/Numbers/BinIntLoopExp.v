(** Powers of a loop by binary integers: [loopexp_pos p n], the
    [n]-fold concatenation of [p] for positive [n], and
    [binint_loopexp p z], with [p⁻¹] for negative [z]; powers of the
    inverse are inverses, [ap] commutes with powers, a positive power
    commutes with [p], and a sum of positive exponents gives the
    concatenation.

    Re-proved from Coq-HoTT Spaces.BinInt.LoopExp (lines 1–105) onto the
    Quince tower, with upstream's proofs, over Numbers/BinInt's
    constructors [Zneg], [Z0], [Zpos]. Differences: upstream's [loopexp]
    and [ap_loopexp] are [binint_loopexp] and [ap_binint_loopexp],
    since the kernel's Spaces.Int has a [loopexp] and an [ap_loopexp]
    over [Int]. Upstream's note that [binint_loopexp] could be an
    iteration of [equiv_concat_r p x] is not kept. The integer sum is
    Numbers/BinIntLoopExpAdd.

    Contents:
    1. Powers of a loop
    2. Inverses, functoriality and concatenation

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Spaces.BinInt.LoopExp (lines 1–105);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 93 upstream lines;
    mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Numbers Require Import Pos PosOps PosNumerals PosLaws BinInt.

Local Set Universe Minimization ToSet.
Local Open Scope positive_scope.
Local Open Scope binint_scope.

(** * 1. Powers of a loop *)

Definition loopexp_pos {A : Type} {x : A} (p : x = x) (n : Pos) : (x = x).
Proof.
  revert n.
  srapply pos_peano_ind.
  + exact p.
  + intros n q.
    exact (q @ p).
Defined. (* data: the iterated concatenation *)

Example loopexp_pos_three {A : Type} {x : A} (p : x = x)
  : loopexp_pos p 3%pos = (p @ p) @ p := idpath.

Definition binint_loopexp {A : Type} {x : A} (p : x = x) (z : BinInt) : (x = x)
  := match z with
       | Zneg n => loopexp_pos p^ n
       | Z0 => 1
       | Zpos n => loopexp_pos p n
     end.

Example binint_loopexp_neg_two {A : Type} {x : A} (p : x = x)
  : binint_loopexp p (-2) = p^ @ p^ := idpath.


(** * 2. Inverses, functoriality and concatenation *)

Lemma loopexp_pos_inv {A : Type} {x : A} (p : x = x) (n : Pos)
  : loopexp_pos p^ n = (loopexp_pos p n)^.
Proof.
  revert n.
  srapply pos_peano_ind; cbn; trivial.
  unfold loopexp_pos.
  intros n q.
  rewrite 2 pos_peano_ind_beta_pos_succ, q.
  refine ((inv_pp _ _)^ @ _).
  apply ap.
  clear q.
  revert n.
  srapply pos_peano_ind; cbn; trivial.
  intros n q.
  by rewrite pos_peano_ind_beta_pos_succ, concat_p_pp, q.
Qed.

Definition ap_loopexp_pos {A B} (f : A -> B) {x : A} (p : x = x) (n : Pos)
  : ap f (loopexp_pos p n) = loopexp_pos (ap f p) n.
Proof.
  revert n.
  srapply pos_peano_ind; cbn; trivial.
  unfold loopexp_pos.
  intros n q.
  rewrite 2 pos_peano_ind_beta_pos_succ.
  by rewrite ap_pp, q.
Qed.

Definition ap_binint_loopexp {A B} (f : A -> B) {x : A} (p : x = x) (z : BinInt)
: ap f (binint_loopexp p z) = binint_loopexp (ap f p) z.
Proof.
  destruct z as [n| |n]; trivial.
  + cbn.
    rewrite loopexp_pos_inv, ap_V, loopexp_pos_inv.
    apply ap.
    apply ap_loopexp_pos.
  + apply ap_loopexp_pos.
Qed.

Lemma loopexp_pos_concat {A : Type} {x : A} (p : x = x) (a : Pos)
  : loopexp_pos p a @ p = p @ loopexp_pos p a.
Proof.
  induction a as [|a aH] using pos_peano_ind; trivial.
  unfold loopexp_pos.
  rewrite pos_peano_ind_beta_pos_succ.
  change ((loopexp_pos p a @ p) @ p = p @ (loopexp_pos p a @ p)).
  by rewrite concat_p_pp, aH.
Qed.

Lemma loopexp_pos_add {A : Type} {x : A} (p : x = x) (a b : Pos)
  : loopexp_pos p (a + b)%pos = loopexp_pos p a @ loopexp_pos p b.
Proof.
  revert a b.
  induction a as [|a aH] using pos_peano_ind;
  induction b as [|b bH] using pos_peano_ind;
  trivial.
  + rewrite pos_add_1_l in *.
    unfold loopexp_pos.
    rewrite pos_peano_ind_beta_pos_succ.
    change (loopexp_pos p (pos_succ b) @ p
      = p @ loopexp_pos p (pos_succ b)).
    rewrite bH; cbn.
    by rewrite concat_pp_p, loopexp_pos_concat.
  + rewrite pos_add_1_r in *.
    unfold loopexp_pos.
    by rewrite pos_peano_ind_beta_pos_succ.
  + rewrite pos_add_succ_l.
    unfold loopexp_pos.
    rewrite 2 pos_peano_ind_beta_pos_succ.
    change (loopexp_pos p (a + pos_succ b)%pos @ p
      = (loopexp_pos p a @ p) @ loopexp_pos p (pos_succ b)).
    by rewrite aH, 2 concat_pp_p, loopexp_pos_concat.
Qed.
