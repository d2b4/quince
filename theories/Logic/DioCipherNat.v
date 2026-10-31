(** The cipher of [[0; 1; …; n − 1]] as a Diophantine relation. With
    [u] and [u′] the ciphers of [[1; …; 1]] and [[0; 1; …; 1]] in base
    [r = 2^(4q)] ([cipher_ones]), [y] is the cipher of [[0; 1; …; n −
    1]] exactly when [y = y & (2^q − 1)u] and [y + n·r^(2ⁿ⁺¹) = ((y +
    u)·u) & (r − 1)u′] ([Combinatorics/CipherNat], [cipher_nat_iff]);
    both are equations over [+], [·], powers and [&], so the relation
    is [drel_cipher_nat]. The bounded quantifier of (e4d4d) reads its
    variable [i < n] off this cipher at place [i + 1].

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 5.2, p. 35:16, and the statement of
    [CodeNat] in the authors' Coq library of undecidability (MPL-2.0,
    commit 11c41e06, [theories/H10/Matija/cipher.v]), read for its
    statement only.

    Contents:
    1. The system
    2. The relation is Diophantine

    Layer: Logic.
    Dependencies: Logic DioLogic, DioFun, DioPell, DioPow, DioMeet,
    DioCipher, DioCipherCode; Combinatorics NatPow, SparseCipher,
    CipherMask, CipherNat, BinaryMeet; HoTT Basics, Types, Truncations.Core,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatPow SparseCipher CipherMask CipherNat BinaryMeet.
From Quince.Logic Require Import DioLogic DioFun DioPell DioPow DioMeet DioCipher DioCipherCode.

Local Open Scope nat_scope.

(** * 1. The system *)

(** [r − 1] is [p] with [p + 1 = r], and [2ⁿ⁺¹] is [2·2ⁿ]. *)
Theorem cipher_nat_sys_iff (y u u' q n : nat)
  : prod (cipher_ones q n u u') (y = cipher (nat_pow 2 (4 * q)) vec_pred n)
    <-> prod (cipher_ones q n u u')
          (prod (y = nat_meet y ((nat_pow 2 q - 1) * u))
             (hexists (fun p => prod (p + 1 = nat_pow 2 (4 * q))
                                  (y + n * nat_pow (nat_pow 2 (4 * q)) (2 * nat_pow 2 n)
                                   = nat_meet ((y + u) * u) (p * u'))))).
Proof.
  split.
  - intros [ho ey]. refine (ho, _). destruct ho as [hq [eu eu']]. destruct eu^, eu'^.
    destruct (fst (cipher_nat_iff q n y hq) ey) as [ec eq].
    exact (ec, fst (pred_ex_iff _ (nat_pow_two_pos _) (fun p => _ = nat_meet _ (p * _))) eq).
  - intros [ho [ec m]]. refine (ho, _). destruct ho as [hq [eu eu']]. destruct eu^, eu'^.
    exact (snd (cipher_nat_iff q n y hq)
             (ec, snd (pred_ex_iff _ (nat_pow_two_pos _) (fun p => _ = nat_meet _ (p * _))) m)).
Qed.

(** For [q = 3] and [n = 1], [u] and [u′] in base [2¹²], [[0]] has
    cipher [0]. *)
Example cipher_nat_sys_example
  : prod (cipher_ones 3 1 (cipher (nat_pow 2 12) vec_one 1) (cipher (nat_pow 2 12) vec_one' 2))
      (0 = cipher (nat_pow 2 12) vec_pred 1)
  := (cipher_ones_example, idpath).

(** * 2. The relation is Diophantine *)

Local Ltac dio_fun_meet :=
  first [ exact (dfun_var _) | exact (dfun_cst _)
        | refine (dfun_add _ _); dio_fun_meet | refine (dfun_mul _ _); dio_fun_meet
        | refine (dfun_pow _ _); dio_fun_meet | refine (dfun_meet _ _); dio_fun_meet ].

(** Variables: [y] is [0], [u] is [1], [u′] is [2], [q] is [3], [n] is
    [4]. *)
Theorem drel_cipher_nat
  : Drel (fun ν => prod (cipher_ones (ν 3) (ν 4) (ν 1) (ν 2))
                      (ν 0 = cipher (nat_pow 2 (4 * ν 3)) vec_pred (ν 4))).
Proof.
  refine (drel_equiv (fun ν => cipher_nat_sys_iff (ν 0) (ν 1) (ν 2) (ν 3) (ν 4)) _).
  refine (drel_and (drel_ren (fun p => match p with 0 => 1 | 1 => 2 | 2 => 3 | _ => 4 end)
                      drel_cipher_ones) (drel_and _ _)).
  - exact (drel_ren (fun p => match p with 0 => 0 | 1 => 3 | _ => 1 end) drel_cipher_code).
  - dio_rel_with ltac:(refine (drel_feq _ _); dio_fun_meet).
Defined. (* data: the formula is built *)
