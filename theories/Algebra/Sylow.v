(** Sylow's first theorem. For a prime [p] and a finite group [G], every
    power [pⁿ] dividing [|G|] is the order of a subgroup; more, a
    subgroup of order [pⁿ] lies in one of order [pⁿ⁺ᵏ] whenever [pⁿ⁺ᵏ]
    divides [|G|], by the step of [SylowExtend] taken [k] times from it.
    A Sylow [p]-subgroup is one of order [pⁿ] with [pⁿ⁺¹] not dividing
    [|G|]; taking [n] largest, found by dividing [|G|] by [p] while [p]
    divides it, Sylow [p]-subgroups exist, and the index of each is prime
    to [p].

    Original. The statements are Mathlib's
    [Sylow.exists_subgroup_card_pow_prime_le],
    [Sylow.exists_subgroup_card_pow_prime] and the existence of a
    [Sylow p G] (GroupTheory.Sylow), with a Sylow subgroup by its order
    in place of a maximal [p]-subgroup, as for a finite group the two
    agree; nothing is copied.

    Contents:
    1. The largest power of [p] dividing a number
    2. Subgroups of every prime-power order
    3. Sylow subgroups

    Layer: Algebra.
    Dependencies: Subgroup, LeftCoset, Lagrange, SylowExtend; Combinatorics
    ClassCount; Hierarchy Operations, Notations, Monoid,
    AlgebraStructures; HoTT Basics, Types, Truncations, Spaces.Nat,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Finite.Finite.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Combinatorics Require Import ClassCount.
From Quince.Algebra Require Import Subgroup LeftCoset Lagrange SylowExtend.

Local Open Scope nat_scope.

(** * 1. The largest power of [p] dividing a number *)

Lemma max_prime_power (p : nat) (hp : 1 < p) (N : nat) (hN : 0 < N)
  : {n : nat & ((nat_pow p n | N) * ~ (nat_pow p (S n) | N))%type}.
Proof.
  assert (gen : forall b M, M <= b -> 0 < M
                 -> {n : nat & ((nat_pow p n | M) * ~ (nat_pow p (S n) | M))%type}).
  2: exact (gen N N (leq_refl N) hN).
  induction b as [|b IH]; intros M lb lM.
  - exact (Empty_rec (lt_irrefl 0 (lt_lt_leq_trans lM lb))).
  - destruct (dec (p | M)) as [[q hq]|nd].
    + assert (q0 : 0 < q).
      { destruct q as [|q]. 2: exact _. rewrite <- hq in lM. exact (Empty_rec (lt_irrefl 0 lM)). }
      assert (lq : q < M).
      { rewrite <- hq. refine (transport (fun k => k < q * p) (nat_mul_one_r q) _).
        exact (nat_mul_l_strictly_monotone q q0 hp). }
      destruct (IH q (leq_pred' (lt_lt_leq_trans lq lb)) q0) as [n [[k hk] nk]].
      exists (S n). split.
      * exists k. refine (_ @ ap (fun j => j * p) hk @ hq).
        refine (ap (nat_mul k) (nat_mul_comm _ _) @ _). exact (nat_mul_assoc _ _ _).
      * intros [j hj]. apply nk. exists j. apply (isinj_nat_mul_r p (lt_trans _ hp)).
        refine (_ @ hj @ hq^).
        refine ((nat_mul_assoc _ _ _)^ @ ap (nat_mul j) (nat_mul_comm _ _)).
    + exists 0. split.
      * exact (nat_divides_one_l M).
      * intro x. apply nd. exact (transport (fun k => (k | M)) (nat_mul_one_r p) x).
Defined. (* computes: the exponent *)

Example max_prime_power_12 : (max_prime_power 2 _ 12 _).1 = 2 := idpath.

Section Sylow.
  Context {ua : Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A} (p : Prime).

  (** * 2. Subgroups of every prime-power order *)

  (** A subgroup of order [pⁿ] lies in one of order [pⁿ⁺ᵏ] when [pⁿ⁺ᵏ] divides [|G|]. *)
  Theorem sylow_first_above (H : A -> Type) `{!IsSubgroup op e inv H}
    `{!Finite (subgroup_carrier H)} (n k : nat) (hH : fcard (subgroup_carrier H) = nat_pow p n)
    (d : (nat_pow p (n + k) | fcard A))
    : merely {K : subgroup_of_order op e inv (nat_pow p (n + k)) & forall x, H x -> K.1 x}.
  Proof.
    revert d. induction k as [|k IH]; intro d.
    - rewrite (nat_add_zero_r n). rewrite (nat_add_zero_r n) in d.
      exact (tr ((H; (_; (_; hH))); fun x hx => hx)).
    - rewrite (nat_add_succ_r n k). rewrite (nat_add_succ_r n k) in d.
      assert (d' : (nat_pow p (n + k) | fcard A)) by exact (nat_divides_trans _ d).
      pose proof (IH d') as K. strip_truncations. destruct K as [[K [iK [fK cK]]] hK].
      pose proof (sylow_extend K p (n + k) cK d) as L. strip_truncations.
      destruct L as [L hL]. exact (tr (L; fun x hx => hL x (hK x hx))).
  Qed.

  (** Sylow's first theorem, general form: a subgroup of order [pⁿ] for each [pⁿ] dividing [|G|]. *)
  Theorem sylow_first_pow (n : nat) (d : (nat_pow p n | fcard A))
    : merely (subgroup_of_order op e inv (nat_pow p n)).
  Proof.
    assert (c1 : fcard (subgroup_carrier (fun x : A => x = e)) = nat_pow p 0).
    { exact (fcard_equiv' (equiv_contr_unit (A := {x : A & x = e}))). }
    pose proof (sylow_first_above (fun x : A => x = e) 0 n c1 d) as K.
    strip_truncations. exact (tr K.1).
  Qed.

  (** * 3. Sylow subgroups *)

  (** A Sylow [p]-subgroup: of order [pⁿ], with [pⁿ⁺¹] not dividing [|G|]. *)
  Definition IsSylow (P : A -> Type) `{Finite (subgroup_carrier P)} : Type
    := {n : nat & ((fcard (subgroup_carrier P) = nat_pow p n) * ~ (nat_pow p (S n) | fcard A))%type}.

  Example issylow_fcard (P : A -> Type) `{Finite (subgroup_carrier P)} (s : IsSylow P)
    : fcard (subgroup_carrier P) = nat_pow p s.1 := fst s.2.

  Definition Sylow : Type
    := {P : A -> Type & {_ : IsSubgroup op e inv P & {_ : Finite (subgroup_carrier P) & IsSylow P}}}.

  Example sylow_issylow (P : Sylow) : @IsSylow P.1 P.2.2.1 := P.2.2.2.

  (** Sylow's first theorem: Sylow [p]-subgroups exist. *)
  Theorem sylow_exists : merely Sylow.
  Proof.
    destruct (max_prime_power p (gt_one_isprime (n := p)) (fcard A) (fcard_pos e)) as [n [dn ndn]].
    pose proof (sylow_first_pow n dn) as K. strip_truncations.
    destruct K as [K [iK [fK cK]]]. exact (tr (K; (iK; (fK; (n; (cK, ndn)))))).
  Qed.

  (** The index of a Sylow subgroup is prime to [p]. *)
  Lemma sylow_index (P : A -> Type) `{!IsSubgroup op e inv P} `{!Finite (subgroup_carrier P)}
    (s : IsSylow P) : ~ (p | index (op := op) (e := e) (inv := inv) P).
  Proof.
    intros [k hk]. apply (snd s.2). exists k.
    refine (_ @ (lagrange P)^). rewrite (fst s.2), <- hk.
    exact (nat_mul_assoc _ _ _).
  Qed.
End Sylow.
