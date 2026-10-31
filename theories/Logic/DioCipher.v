(** The ciphers of [[1; …; 1]] and [[0; 1; …; 1]] are Diophantine in [q]
    and [n]: the relation "[n + 1 < q], [u] is the cipher of [n] ones
    and [u′] that of [0] and [n] ones, in base [r = 2^(4q)]"
    ([cipher_ones]) holds exactly when some [w] and [t] give
    - [1 + rw = r^(2ⁿ⁺¹+1) + w],
    - [u′ = u² & w],
    - [r² + u′ = u + r^(2ⁿ⁺¹)],
    - [u′ = r⁴t]
    ([cipher_ones_iff]), a system in [+], [·], powers and [&], so
    [drel_cipher_ones] follows from [dfun_pow] and [dfun_meet]. The
    forward direction is [Combinatorics/CipherOnes], the converse
    [Combinatorics/CipherOnesUnique].

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 5.2, p. 35:16, where [u] and [u′] are
    "obtained by masking [u²] with [w] and [2w]", and the statement of
    [seqs_of_ones_dio] in the authors' Coq library of undecidability
    (MPL-2.0, commit 11c41e06, [theories/H10/Matija/cipher.v]), read
    for its statement only. The library's system also has [u² = u′ +
    (u² & 2w)] and needs [0 < n]; neither is needed here, and [r − 1]
    is avoided by writing [1 + (r − 1)w = rᴸ] as [1 + rw = rᴸ + w].

    Contents:
    1. The relation and its system
    2. The relation is Diophantine

    Layer: Logic.
    Dependencies: Logic DioLogic, DioFun, DioPell, DioPow, DioMeet;
    Combinatorics NatPow, CipherOnesUnique, CipherOnes, SparseCipher,
    CipherMask, BaseDigits, BinaryMeet, NatNormalize; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatPow CipherOnesUnique CipherOnes SparseCipher CipherMask
  BaseDigits BinaryMeet NatNormalize.
From Quince.Logic Require Import DioLogic DioFun DioPell DioPow DioMeet.

Local Open Scope nat_scope.

(** * 1. The relation and its system *)

(** [u] and [u′] for [q] and [n], in base [2^(4q)]. *)
Definition cipher_ones (q n u u' : nat) : Type
  := prod (n + 1 < q)
     (prod (u = cipher (nat_pow 2 (4 * q)) vec_one n)
           (u' = cipher (nat_pow 2 (4 * q)) vec_one' (S n))).

Example cipher_ones_example
  : cipher_ones 3 1 (cipher (nat_pow 2 12) vec_one 1) (cipher (nat_pow 2 12) vec_one' 2)
  := (_, (idpath, idpath)).

Definition cipher_sys (q n u u' : nat) : Type
  := prod (n + 1 < q)
     (hexists (fun w =>
        prod (1 + nat_pow 2 (4 * q) * w
              = nat_pow (nat_pow 2 (4 * q)) (2 * nat_pow 2 n + 1) + w)
        (prod (u' = nat_meet (u * u) w)
        (prod (nat_pow 2 (4 * q) * nat_pow 2 (4 * q) + u'
               = u + nat_pow (nat_pow 2 (4 * q)) (2 * nat_pow 2 n))
              (hexists (fun t => u' = nat_pow (nat_pow 2 (4 * q)) 4 * t)))))).

Theorem cipher_ones_iff (q n u u' : nat) : cipher_ones q n u u' <-> cipher_sys q n u u'.
Proof.
  assert (er : S (nat_pow 2 (4 * q) - 1) = nat_pow 2 (4 * q))
    by exact (nat_add_sub_r_cancel (nat_pow_two_pos _)).
  assert (eL : 2 * nat_pow 2 n + 1 = S (nat_pow 2 (S n))) by exact (nat_add_comm _ 1).
  split.
  - intros [hq [eu eu']]. refine (hq, _).
    assert (hq' : S n < q) by exact (transport (fun x => x < q) (nat_add_comm n 1) hq).
    assert (hk : 2 <= 4 * q).
    { exact (leq_trans (leq_succ (leq_succ (leq_zero_l 2)))
               (nat_mul_l_monotone 4 (leq_trans (leq_succ (leq_zero_l n)) (leq_succ_l hq')))). }
    destruct (cipher_one_sq_meet (4 * q) n hk) as [em _].
    rewrite eu, eu'.
    refine (tr (_; (_, (em^, (cipher_one_shift _ n, tr (cipher_one'_div _ n)))))).
    rewrite eL. pose proof (all_ones_eq (nat_pow 2 (4 * q) - 1) (S (nat_pow 2 (S n)))) as e.
    set (R := nat_pow 2 (4 * q) - 1) in *. rewrite <- er, <- e. nat_norm.
  - intros [hq s]. strip_truncations. destruct s as [w [ew [e1 [e3 e4]]]].
    assert (hq' : S n < q) by exact (transport (fun x => x < q) (nat_add_comm n 1) hq).
    rewrite eL in ew.
    assert (ew' : 1 + (nat_pow 2 (4 * q) - 1) * w
                  = nat_pow (nat_pow 2 (4 * q)) (S (nat_pow 2 (S n)))).
    { refine (isinj_nat_add_r w _ _ (_ @ ew)). clear - er.
      set (R := nat_pow 2 (4 * q) - 1) in *. rewrite <- er. nat_norm. }
    strip_truncations.
    exact (hq, cipher_one_unique_pow q n u u' w hq' ew' e1^ e3 e4).
Qed.

(** * 2. The relation is Diophantine *)

(** A [Dfun] for a polynomial with powers and [&]. *)
Local Ltac dio_fun_meet :=
  first [ exact (dfun_var _) | exact (dfun_cst _)
        | refine (dfun_add _ _); dio_fun_meet | refine (dfun_mul _ _); dio_fun_meet
        | refine (dfun_pow _ _); dio_fun_meet | refine (dfun_meet _ _); dio_fun_meet ].

(** Variables: [u] is [0], [u′] is [1], [q] is [2], [n] is [3]. *)
Theorem drel_cipher_ones : Drel (fun ν => cipher_ones (ν 2) (ν 3) (ν 0) (ν 1)).
Proof.
  refine (drel_equiv (fun ν => cipher_ones_iff (ν 2) (ν 3) (ν 0) (ν 1)) _).
  unfold cipher_sys.
  dio_rel_with ltac:(first [ refine (drel_feq _ _); dio_fun_meet
                           | refine (drel_lt _ _); dio_fun_meet ]).
Defined. (* data: the formula is built *)
