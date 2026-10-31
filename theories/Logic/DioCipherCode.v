(** The tests on ciphers that eliminate a bounded quantifier, as
    Diophantine relations of the cipher [u] of [[1; …; 1]] and the
    cipher [u′] of [[0; 1; …; 1]] in base [2^(4q)]:
    - [a = a & (2^q − 1)u], which holds exactly when [a] is the cipher
      of a vector below [2^q] ([Combinatorics/CipherCode],
      [cipher_code_iff]), is [drel_cipher_code];
    - [au & (r − 1)u′ = bc & (r − 1)u′], which on such ciphers says
      that the entries of [a] are the products of those of [b] and [c]
      ([cipher_mask_iff_pow]), is [drel_cipher_mul].
    A constant vector [x·u] and a sum [a = b + c] are already
    polynomial equations. The subtractions are removed by [p + 1 = x]
    ([pred_ex_iff]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 5.2, p. 35:16, and the statements of
    [Code_dio] and [Code_mult] in the authors' Coq library of
    undecidability (MPL-2.0, commit 11c41e06,
    [theories/H10/Matija/cipher.v]), read for their statements only.

    Contents:
    1. Subtraction of one
    2. The tests as Diophantine relations

    Layer: Logic.
    Dependencies: Logic DioLogic, DioFun, DioPell, DioPow, DioMeet;
    Combinatorics NatPow, SparseCipher, BinaryMeet; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatPow SparseCipher BinaryMeet.
From Quince.Logic Require Import DioLogic DioFun DioPell DioPow DioMeet.

Local Open Scope nat_scope.

(** * 1. Subtraction of one *)

Lemma pred_ex_iff (x : nat) (hx : 0 < x) (P : nat -> Type) `{forall p, IsHProp (P p)}
  : P (x - 1) <-> hexists (fun p => ((p + 1 = x)%nat * P p)%type).
Proof.
  split.
  - intro h. exact (tr (x - 1; (nat_add_sub_l_cancel hx, h))).
  - intro m. strip_truncations. destruct m as [p [e h]].
    exact (transport P ((ap (fun t => t - 1) e)^ @ nat_add_sub_cancel_r p 1)^ h).
Qed.

Example pred_ex_example : hexists (fun p => ((p + 1 = 8)%nat * (p = 7))%type)
  := fst (pred_ex_iff 8 _ (fun p => p = 7)) idpath.

(** * 2. The tests as Diophantine relations *)

Local Ltac dio_fun_meet :=
  first [ exact (dfun_var _) | exact (dfun_cst _)
        | refine (dfun_add _ _); dio_fun_meet | refine (dfun_mul _ _); dio_fun_meet
        | refine (dfun_pow _ _); dio_fun_meet | refine (dfun_meet _ _); dio_fun_meet ].

(** Variables: [a] is [0], [q] is [1], [u] is [2]. *)
Theorem drel_cipher_code : Drel (fun ν => ν 0 = nat_meet (ν 0) ((nat_pow 2 (ν 1) - 1) * ν 2)).
Proof.
  refine (drel_equiv (fun ν => pred_ex_iff (nat_pow 2 (ν 1)) (nat_pow_two_pos _)
                                 (fun p => ν 0 = nat_meet (ν 0) (p * ν 2))) _).
  dio_rel_with ltac:(refine (drel_feq _ _); dio_fun_meet).
Defined. (* data: the formula is built *)

(** Variables: [a], [b], [c] are [0], [1], [2], [u] is [3], [u′] is
    [4], [q] is [5]. *)
Theorem drel_cipher_mul
  : Drel (fun ν => nat_meet (ν 0 * ν 3) ((nat_pow 2 (4 * ν 5) - 1) * ν 4)
                   = nat_meet (ν 1 * ν 2) ((nat_pow 2 (4 * ν 5) - 1) * ν 4)).
Proof.
  refine (drel_equiv (fun ν => pred_ex_iff (nat_pow 2 (4 * ν 5)) (nat_pow_two_pos _)
                                 (fun p => nat_meet (ν 0 * ν 3) (p * ν 4)
                                           = nat_meet (ν 1 * ν 2) (p * ν 4))) _).
  dio_rel_with ltac:(refine (drel_feq _ _); dio_fun_meet).
Defined. (* data: the formula is built *)
