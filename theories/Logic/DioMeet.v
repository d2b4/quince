(** The digit-wise AND is Diophantine: [Dfun f → Dfun g → Dfun (λν.
    f ν & g ν)] ([dfun_meet]), and so is orthogonality [x ⊥ y]
    ([drel_orth]). The digit-wise order [≼] is Diophantine at any two
    Diophantine functions ([drel_bitle_fun]), through the parity of a
    binomial coefficient as in [drel_bitle]. [c = a & b] holds exactly
    when [a = c + x] and [b = c + y] for some [x], [y] with [c ≼ a], [c
    ≼ b] and [x ≼ x + y] ([nat_meet_iff]), so [meet_rel] states it
    with [=], [+] and [≼] only ([meet_rel_iff]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 5.2, p. 35:15: "bitwise operators are derived
    from [≼] in combination with regular addition [+], in particular,
    the digit by digit AND operation called projection". The source
    gives no formula for it; the one here is [nat_meet_iff].

    Contents:
    1. The digit-wise order at any functions
    2. The digit-wise AND is Diophantine

    Layer: Logic.
    Dependencies: Logic DioLogic, DioFun, DioPell, DioBinomial;
    Combinatorics BinomialCoefficient, BinomialParity, NatCongruence,
    BinaryMeet; HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Combinatorics Require Import BinomialCoefficient BinomialParity NatCongruence
  BinaryMeet.
From Quince.Logic Require Import DioLogic DioFun DioPell DioBinomial.

Local Open Scope nat_scope.

(** * 1. The digit-wise order at any functions *)

(** [f ≼ g] is [C(g, f) ≡ 1 (mod 2)]. *)
Theorem drel_bitle_fun {f g : (nat -> nat) -> nat} (hf : Dfun f) (hg : Dfun g)
  : Drel (fun ν => nat_bitle (f ν) (g ν)).
Proof.
  refine (drel_equiv (R := fun ν => merely (nat_cong 2 (nat_choose (g ν) (f ν)) 1)) _ _).
  - intro ν. split.
    + intro h. exact (tr (snd (nat_choose_odd_iff _ _) h)).
    + intro m. exact (fst (nat_choose_odd_iff _ _) (nat_cong_two_stable _ m)).
  - exact (drel_cong (dfun_cst 2) (dfun_choose hg hf) (dfun_cst 1)).
Defined. (* data: the formula is built *)

(** Variables: [x] is [0], [y] is [1]. *)
Theorem drel_orth : Drel (fun ν => nat_meet (ν 0) (ν 1) = 0).
Proof.
  refine (drel_equiv (fun ν => nat_orth_iff (ν 0) (ν 1)) _).
  exact (drel_bitle_fun (dfun_var 0) (dfun_add (dfun_var 0) (dfun_var 1))).
Defined. (* data: the formula is built *)

(** * 2. The digit-wise AND is Diophantine *)

(** [c = a & b] with [=], [+] and [≼]. *)
Definition meet_rel (a b c : nat) : Type
  := hexists (fun x => hexists (fun y =>
       prod (a = c + x)
       (prod (b = c + y)
       (prod (nat_bitle c a)
       (prod (nat_bitle c b)
             (nat_bitle x (x + y))))))).

Lemma meet_rel_iff (a b c : nat) : c = nat_meet a b <-> meet_rel a b c.
Proof.
  split.
  - intro e. destruct (fst (nat_meet_iff a b c) e) as [x [y r]]. exact (tr (x; tr (y; r))).
  - intro r. strip_truncations. destruct r as [x r]. strip_truncations.
    exact (snd (nat_meet_iff a b c) (x; r)).
Qed.

(** [12 & 10 = 8]: [12 = 8 + 4], [10 = 8 + 2], and [4 ⊥ 2]. *)
Example meet_rel_example : meet_rel 12 10 8 := fst (meet_rel_iff 12 10 8) idpath.

(** Variables: [c] is [0], [a] is [1], [b] is [2]. *)
Theorem drel_meet : Drel (fun ν => ν 0 = nat_meet (ν 1) (ν 2)).
Proof.
  refine (drel_equiv (fun ν => meet_rel_iff (ν 1) (ν 2) (ν 0)) _).
  unfold meet_rel. dio_rel_with ltac:(refine (drel_bitle_fun _ _); dio_fun).
Defined. (* data: the formula is built *)

Theorem dfun_meet {f g : (nat -> nat) -> nat} (hf : Dfun f) (hg : Dfun g)
  : Dfun (fun ν => nat_meet (f ν) (g ν)).
Proof.
  refine (dfun_bin (fun i j k =>
    df_ren (fun p => match p with 0 => i | 1 => j | _ => k end) drel_meet.1) nat_meet _ hf hg).
  intros i j k ν. exact (iff_compose (df_sem_ren _ drel_meet.1 ν) (drel_meet.2 _)).
Defined. (* data: the formula is built *)
