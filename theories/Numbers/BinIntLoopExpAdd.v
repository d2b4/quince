(** Powers of a loop by binary integers turn the integers' addition
    into concatenation: [binint_loopexp p (a + b)] is
    [binint_loopexp p a @ binint_loopexp p b]. Under univalence, the
    power of the path of an equivalence transports as the iterate of
    the equivalence.

    Re-proved from Coq-HoTT Spaces.BinInt.LoopExp (lines 106–198) onto
    the Quince tower, with upstream's proofs. Differences: upstream's
    [loopexp_binint_pos_sub_l], [loopexp_binint_pos_sub_r],
    [loopexp_add], [equiv_path_loopexp] and [loopexp_path_universe] are
    [binint_loopexp_pos_sub_l], [binint_loopexp_pos_sub_r],
    [binint_loopexp_add], [equiv_path_binint_loopexp] and
    [binint_loopexp_path_universe], beside the kernel Spaces.Int's
    lemmas over [Int].

    Contents:
    1. Powers of a sum
    2. Powers and univalence

    Layer: Numbers.
    Dependencies: Pos, PosOps, PosNumerals, PosLaws, BinInt, BinIntOps,
    BinIntPosSub, BinIntIter, BinIntLoopExp; HoTT Basics, Types.Universe.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.Universe.
From Quince.Numbers Require Import Pos PosOps PosNumerals PosLaws BinInt
  BinIntOps BinIntPosSub BinIntIter BinIntLoopExp.

Local Set Universe Minimization ToSet.
Local Open Scope positive_scope.
Local Open Scope binint_scope.

(** * 1. Powers of a sum *)

Lemma binint_loopexp_pos_sub_l {A : Type} {x : A} (p : x = x) (a b : Pos)
  : binint_loopexp p (binint_pos_sub a b) = loopexp_pos p^ b @ loopexp_pos p a.
Proof.
  symmetry.
  revert a b.
  induction a as [|a aH] using pos_peano_ind;
  induction b as [|b bH] using pos_peano_ind.
  + apply concat_Vp.
  + cbn; rewrite binint_pos_sub_succ_r.
    unfold loopexp_pos.
    rewrite pos_peano_ind_beta_pos_succ.
    by rewrite concat_pp_p, concat_Vp, concat_p1.
  + rewrite binint_pos_sub_succ_l; cbn.
    unfold loopexp_pos.
    rewrite pos_peano_ind_beta_pos_succ.
    rewrite loopexp_pos_concat.
    by rewrite concat_p_pp, concat_Vp, concat_1p.
  + rewrite binint_pos_sub_succ_succ.
    unfold loopexp_pos.
    rewrite 2 pos_peano_ind_beta_pos_succ.
    change ((loopexp_pos p^ b @ p^) @ (loopexp_pos p a @ p)
      = binint_loopexp p (binint_pos_sub a b)).
    rewrite (loopexp_pos_concat p).
    rewrite concat_pp_p, (concat_p_pp p^ p).
    rewrite concat_Vp, concat_1p.
    apply aH.
Qed.

Lemma binint_loopexp_pos_sub_r {A : Type} {x : A} (p : x = x) (a b : Pos)
  : binint_loopexp p (binint_pos_sub a b) = loopexp_pos p a @ loopexp_pos p^ b.
Proof.
  symmetry.
  revert a b.
  induction a as [|a aH] using pos_peano_ind;
  induction b as [|b bH] using pos_peano_ind.
  + apply concat_pV.
  + cbn; rewrite binint_pos_sub_succ_r.
    unfold loopexp_pos.
    rewrite pos_peano_ind_beta_pos_succ.
    change (p @ (loopexp_pos p^ b @ p^) = binint_loopexp p (Zneg b)).
    rewrite loopexp_pos_concat.
    by rewrite concat_p_pp, concat_pV, concat_1p.
  + rewrite binint_pos_sub_succ_l; cbn.
    unfold loopexp_pos.
    rewrite pos_peano_ind_beta_pos_succ.
    change ((loopexp_pos p a @ p) @ p^ = loopexp_pos p a).
    by rewrite concat_pp_p, concat_pV, concat_p1.
  + rewrite binint_pos_sub_succ_succ.
    unfold loopexp_pos.
    rewrite 2 pos_peano_ind_beta_pos_succ.
    change ((loopexp_pos p a @ p) @ (loopexp_pos p^ b @ p^)
      = binint_loopexp p (binint_pos_sub a b)).
    rewrite (loopexp_pos_concat p^).
    rewrite concat_pp_p, (concat_p_pp p p^).
    rewrite concat_pV, concat_1p.
    apply aH.
Qed.

Lemma binint_loopexp_add {A : Type} {x : A} (p : x = x) a b
  : binint_loopexp p (a + b) = binint_loopexp p a @ binint_loopexp p b.
Proof.
  destruct a as [a| |a], b as [b| |b]; trivial;
  try apply loopexp_pos_add; cbn.
  1,6: symmetry; apply concat_p1.
  2,3: symmetry; apply concat_1p.
  1: apply binint_loopexp_pos_sub_l.
  apply binint_loopexp_pos_sub_r.
Qed.

(** * 2. Powers and univalence *)

(** Under univalence, exponentiation of loops corresponds to iteration of auto-equivalences. *)

Definition equiv_path_binint_loopexp
           {A : Type} (p : A = A) (z : BinInt) (a : A)
  : equiv_path A A (binint_loopexp p z) a = binint_iter (equiv_path A A p) z a.
Proof.
  destruct z as [n| |n]; trivial.
  all: induction n as [|n IH]
    using pos_peano_ind; try reflexivity; cbn in *.
  all: unfold loopexp_pos; rewrite pos_peano_ind_beta_pos_succ.
  all: unfold pos_iter; rewrite pos_peano_rec_beta_pos_succ.
  all: refine (transport_pp _ _ _ _ @ _); cbn; apply ap, IH.
Qed.

Definition binint_loopexp_path_universe `{Univalence}
           {A : Type} (f : A <~> A) (z : BinInt) (a : A)
  : transport idmap (binint_loopexp (path_universe f) z) a
  = binint_iter f z a.
Proof.
  revert f. equiv_intro (equiv_path A A) p.
  refine (_ @ equiv_path_binint_loopexp p z a).
  refine (ap (fun q => equiv_path A A (binint_loopexp q z) a) _).
  apply eissect.
Qed.
