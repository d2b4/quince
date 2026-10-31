(** Each elementary constraint of [Logic/DioElem] as a test on the
    ciphers of its variables, in base [r = 2^(4q)] with [u] the cipher
    of [[1; …; 1]] and [u′] that of [[0; 1; …; 1]] ([cipher_ones]).
    Variable [x] has the cipher [C x] of [(b x 1, …, b x n)], the bound
    variable the cipher [y] of [[0; …; n − 1]], and the other
    parameters are read in [ν] ([dc_ctest]):
    - [x = m] is [C x = m·u], with [m < 2^q];
    - [x = v] is [C x = C v];
    - [x = x₀] (the bound variable) is [C x = y];
    - [x = xⱼ₊₁] is [C x = ν(j)·u], with [ν(j) < 2^q];
    - [x = v + w] is [C x = C v + C w];
    - [x = v·w] is [(C x·u) & (r − 1)u′ = (C v·C w) & (r − 1)u′].
    For digits below [2^q], the test holds exactly when the constants
    and parameters it names are below [2^q] ([dc_small]) and the
    constraint holds at every place [i] from [1] to [n], with the bound
    variable [i − 1] ([dc_ctest_iff], [dcs_ctest_iff] for a list). The
    test is Diophantine wherever its arguments sit in the valuation
    ([drel_dc_ctest], [drel_dcs_ctest]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 5.2, p. 35:16, which eliminates the bounded
    quantifier over a list of elementary constraints by encoding [+]
    and [×] as their sparse cipher counterparts and gives no further
    detail; the tests for constants, equalities and parameters, and
    the side conditions [m < 2^q], are written here.

    Contents:
    1. Constant ciphers
    2. The tests
    3. A test holds exactly when its constraint holds at every place
    4. The tests are Diophantine

    Layer: Logic.
    Dependencies: Combinatorics NatPow, SparseCipher, CipherMask,
    CipherCode, CipherNat; Logic DioLogic, DioFun, DioPell, DioPow, DioMeet,
    DioElem, DioCipher, DioCipherCode; Hierarchy List; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Combinatorics Require Import NatPow SparseCipher CipherMask CipherCode CipherNat
  BinaryMeet.
From Quince.Logic Require Import DioLogic DioFun DioPell DioPow DioMeet DioElem DioCipher
  DioCipherCode.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Constant ciphers *)

(** For digits below [2^q], [m·u] is the cipher of [b] exactly when
    every digit of [b] is [m]. *)
Lemma cipher_const_iff (q n m : nat) (b : nat -> nat) (hm : m < nat_pow 2 q)
  (hb : forall i, b i < nat_pow 2 q)
  : cipher (nat_pow 2 (4 * q)) b n = m * cipher (nat_pow 2 (4 * q)) vec_one n
    <-> (forall i, 0 < i -> i <= n -> b i = m).
Proof.
  rewrite cipher_const.
  exact (cipher_eq_iff _ n b (fun _ => m)
           (fun i => lt_lt_leq_trans (hb i) (nat_pow_two_le_cipher q))
           (fun _ => lt_lt_leq_trans hm (nat_pow_two_le_cipher q))).
Qed.

(** For [n < q] and digits below [2^q], [b] has the cipher of
    [[0; …; n − 1]] exactly when its digit at place [i] is [i − 1]. *)
Lemma cipher_pred_iff (q n : nat) (b : nat -> nat) (hq : n < q)
  (hb : forall i, b i < nat_pow 2 q)
  : cipher (nat_pow 2 (4 * q)) b n = cipher (nat_pow 2 (4 * q)) vec_pred n
    <-> (forall i, 0 < i -> i <= n -> b i = vec_pred i).
Proof.
  assert (hnq : n < nat_pow 2 (4 * q))
    by exact (lt_lt_leq_trans (lt_trans hq (nat_lt_pow_two q)) (nat_pow_two_le_cipher q)).
  destruct (cipher_bounded n (nat_pow 2 (4 * q)) vec_pred (nat_pow_two_pos _)
              (fun i _ hin => lt_leq_lt_trans (vec_pred_le i) (lt_leq_lt_trans hin hnq)))
    as [c [hc ec]].
  rewrite (cipher_ext _ n vec_pred c (fun i hi hin => (ec i hi hin)^)).
  refine (iff_compose (cipher_eq_iff _ n b c
                         (fun i => lt_lt_leq_trans (hb i) (nat_pow_two_le_cipher q)) hc) _).
  split; intros h i hi hin.
  - exact (h i hi hin @ ec i hi hin).
  - exact (h i hi hin @ (ec i hi hin)^).
Qed.

Example cipher_pred_example : cipher 4 (fun i => i - 1) 2 = cipher 4 vec_pred 2 := idpath.

(** * 2. The tests *)

(** [C] gives the ciphers of the existential variables, [y] that of
    the bound variable, [ν] the other parameters. *)
Definition dc_ctest (c : dcstr) (C : nat -> nat) (y u u' q : nat) (ν : nat -> nat) : Type
  := match c with
     | dc_cst x m => (C x = m * u) * (m < nat_pow 2 q)
     | dc_eq x v => C x = C v
     | dc_par x 0 => C x = y
     | dc_par x (S j) => (C x = ν j * u) * (ν j < nat_pow 2 q)
     | dc_add x v w => C x = C v + C w
     | dc_mul x v w => nat_meet (C x * u) ((nat_pow 2 (4 * q) - 1) * u')
                       = nat_meet (C v * C w) ((nat_pow 2 (4 * q) - 1) * u')
     end.

Example dc_ctest_add : dc_ctest (dc_add 0 1 2) (vcons 3 (vcons 1 (fun _ => 2))) 0 0 0 0 (fun _ => 0)
  := idpath.

(** The constants and parameters a constraint names are below [2^q]. *)
Definition dc_small (c : dcstr) (q : nat) (ν : nat -> nat) : Type
  := match c with
     | dc_cst _ m => m < nat_pow 2 q
     | dc_par _ (S j) => ν j < nat_pow 2 q
     | _ => Unit
     end.

Example dc_small_par : dc_small (dc_par 0 1) 2 (fun _ => 3) := leq_refl 4.

Fixpoint dcs_ctest (l : list dcstr) (C : nat -> nat) (y u u' q : nat) (ν : nat -> nat) : Type
  := match l with
     | nil => Unit
     | c :: l => dc_ctest c C y u u' q ν * dcs_ctest l C y u u' q ν
     end.

Example dcs_ctest_example
  : dcs_ctest [dc_eq 0 1, dc_par 0 0] (fun _ => 5) 5 0 0 0 (fun _ => 0) := (idpath, (idpath, tt)).

Fixpoint dcs_small (l : list dcstr) (q : nat) (ν : nat -> nat) : Type
  := match l with nil => Unit | c :: l => dc_small c q ν * dcs_small l q ν end.

Example dcs_small_example : dcs_small [dc_cst 0 1, dc_add 0 0 0] 1 (fun _ => 0)
  := (leq_refl 2, (tt, tt)).

(** * 3. A test holds exactly when its constraint holds at every place *)

(** Variable [x] has digits [b x], below [2^q]; place [i] holds entry
    [i − 1]. *)
Theorem dc_ctest_iff (c : dcstr) (q n y u u' : nat) (C : nat -> nat) (b : nat -> nat -> nat)
  (ν : nat -> nat) (ho : cipher_ones q n u u') (hy : y = cipher (nat_pow 2 (4 * q)) vec_pred n)
  (hb : forall x i, b x i < nat_pow 2 q)
  (hC : forall x, x < dc_bound c -> C x = cipher (nat_pow 2 (4 * q)) (b x) n)
  : dc_ctest c C y u u' q ν
    <-> dc_small c q ν
        * (forall i, 0 < i -> i <= n -> dc_sem c (fun x => b x i) (vcons (vec_pred i) ν)).
Proof.
  destruct ho as [hq [eu eu']]. destruct eu^, eu'^, hy^.
  assert (hq' : n < q)
    by exact (lt_trans (leq_refl _) (transport (fun t => t < q) (nat_add_comm n 1) hq)).
  assert (hq0 : 0 < q) by exact (lt_leq_lt_trans (leq_zero_l _) hq').
  assert (l1 : forall x v w : nat, x < S (nat_max x (nat_max v w)))
    by (intros; exact (leq_succ (leq_nat_max_l _ _))).
  assert (l2 : forall x v w : nat, v < S (nat_max x (nat_max v w)))
    by (intros; exact (leq_succ (leq_trans (leq_nat_max_l v w) (leq_nat_max_r _ _)))).
  assert (l3 : forall x v w : nat, w < S (nat_max x (nat_max v w)))
    by (intros; exact (leq_succ (leq_trans (leq_nat_max_r v w) (leq_nat_max_r _ _)))).
  destruct c as [x m|x v|x [|j]|x v w|x v w]; cbn [dc_ctest dc_small dc_sem dc_bound vcons] in *.
  - rewrite (hC x (leq_refl _)). split.
    + intros [e hm]. exact (hm, fst (cipher_const_iff q n m (b x) hm (hb x)) e).
    + intros [hm h]. exact (snd (cipher_const_iff q n m (b x) hm (hb x)) h, hm).
  - rewrite (hC x (leq_succ (leq_nat_max_l _ _))), (hC v (leq_succ (leq_nat_max_r _ _))).
    refine (iff_compose (cipher_eq_iff _ n (b x) (b v)
              (fun i => lt_lt_leq_trans (hb x i) (nat_pow_two_le_cipher q))
              (fun i => lt_lt_leq_trans (hb v i) (nat_pow_two_le_cipher q))) _).
    exact (fun h => (tt, h), snd).
  - rewrite (hC x (leq_refl _)).
    refine (iff_compose (cipher_pred_iff q n (b x) hq' (hb x)) _).
    exact (fun h => (tt, h), snd).
  - rewrite (hC x (leq_refl _)). split.
    + intros [e hm]. exact (hm, fst (cipher_const_iff q n (ν j) (b x) hm (hb x)) e).
    + intros [hm h]. exact (snd (cipher_const_iff q n (ν j) (b x) hm (hb x)) h, hm).
  - rewrite (hC x (l1 x v w)), (hC v (l2 x v w)), (hC w (l3 x v w)).
    refine (iff_compose (cipher_add_iff_pow q n hq0 (b x) (b v) (b w) (hb x) (hb v) (hb w)) _).
    exact (fun h => (tt, h), snd).
  - rewrite (hC x (l1 x v w)), (hC v (l2 x v w)), (hC w (l3 x v w)).
    refine (iff_compose (cipher_mask_iff_pow q n hq0 (b x) (b v) (b w) (hb x) (hb v) (hb w)) _).
    exact (fun h => (tt, h), snd).
Qed.

Theorem dcs_ctest_iff (l : list dcstr) (q n y u u' : nat) (C : nat -> nat)
  (b : nat -> nat -> nat) (ν : nat -> nat) (ho : cipher_ones q n u u')
  (hy : y = cipher (nat_pow 2 (4 * q)) vec_pred n) (hb : forall x i, b x i < nat_pow 2 q)
  (hC : forall x, x < dcs_bound l -> C x = cipher (nat_pow 2 (4 * q)) (b x) n)
  : dcs_ctest l C y u u' q ν
    <-> dcs_small l q ν
        * (forall i, 0 < i -> i <= n -> dcs_sem l (fun x => b x i) (vcons (vec_pred i) ν)).
Proof.
  induction l as [|c l IH]; cbn [dcs_ctest dcs_small dcs_sem dcs_bound] in *.
  - exact (fun _ => (tt, fun _ _ _ => tt), fun _ => tt).
  - pose proof (dc_ctest_iff c q n y u u' C b ν ho hy hb
                  (fun x hx => hC x (lt_lt_leq_trans hx (leq_nat_max_l _ _)))) as [f g].
    destruct (IH (fun x hx => hC x (lt_lt_leq_trans hx (leq_nat_max_r _ _)))) as [f' g'].
    split.
    + intros [hc hl]. destruct (f hc) as [sc ac], (f' hl) as [sl al].
      exact ((sc, sl), fun i hi hin => (ac i hi hin, al i hi hin)).
    + intros [[sc sl] a].
      exact (g (sc, fun i hi hin => fst (a i hi hin)), g' (sl, fun i hi hin => snd (a i hi hin))).
Qed.

(** * 4. The tests are Diophantine *)

Local Ltac dio_fun_meet :=
  first [ exact (dfun_var _) | exact (dfun_cst _)
        | refine (dfun_add _ _); dio_fun_meet | refine (dfun_mul _ _); dio_fun_meet
        | refine (dfun_pow _ _); dio_fun_meet | refine (dfun_meet _ _); dio_fun_meet ].

(** The ciphers sit at [σ], the bound variable's at [y], [u], [u′] and
    [q] at their places, and the parameters at [τ]. *)
Theorem drel_dc_ctest (c : dcstr) (σ : nat -> nat) (y u u' q : nat) (τ : nat -> nat)
  : Drel (fun μ => dc_ctest c (μ o σ) (μ y) (μ u) (μ u') (μ q) (μ o τ)).
Proof.
  destruct c as [x m|x v|x [|j]|x v w|x v w]; cbn [dc_ctest].
  - dio_rel_with ltac:(first [ refine (drel_feq _ _); dio_fun_meet
                             | refine (drel_lt _ _); dio_fun_meet ]).
  - dio_rel_with ltac:(refine (drel_feq _ _); dio_fun_meet).
  - dio_rel_with ltac:(refine (drel_feq _ _); dio_fun_meet).
  - dio_rel_with ltac:(first [ refine (drel_feq _ _); dio_fun_meet
                             | refine (drel_lt _ _); dio_fun_meet ]).
  - dio_rel_with ltac:(refine (drel_feq _ _); dio_fun_meet).
  - exact (drel_ren (fun p => match p with 0 => σ x | 1 => σ v | 2 => σ w | 3 => u | 4 => u'
                                      | _ => q end) drel_cipher_mul).
Defined. (* data: the formula is built *)

Theorem drel_dcs_ctest (l : list dcstr) (σ : nat -> nat) (y u u' q : nat) (τ : nat -> nat)
  : Drel (fun μ => dcs_ctest l (μ o σ) (μ y) (μ u) (μ u') (μ q) (μ o τ)).
Proof.
  induction l as [|c l IH]; cbn [dcs_ctest].
  - exact drel_true.
  - exact (drel_and (drel_dc_ctest c σ y u u' q τ) IH).
Defined. (* data: the formula is built *)
