(** Orders of products of commuting elements of a monoid. If [x y = y x]
    then powers of [x] commute with powers of [y] and
    [(x y)ⁿ = xⁿ yⁿ]. If [x] and [y] commute and have coprime orders [a]
    and [b], then [x y] has order [a b]: from [(x y)ʲ = e], raising to
    the power [b] gives [x^(b j) = e], so [a | b j] and [a | j] by
    Gauss's lemma; likewise [b | j], so [a b | j]. In a commutative
    monoid any two elements of positive orders [a] and [b] have a third
    whose positive order both divide, by strong induction on [b]: split
    [b = pᵏ u] with [p ∤ u], find [z] serving [a] and [u] (the order of
    [y^(pᵏ)]), split the order of [z] as [pʲ v]; if [k ≤ j], [z] serves,
    else [z^(pʲ) yᵘ], of order [v pᵏ], does; [prime_split] gives the
    splitting, from Sylow's [max_prime_power].

    Original. The statements are Mathlib's
    [Commute.orderOf_mul_eq_mul_orderOf_of_coprime]
    (GroupTheory/OrderOfElement.lean, line 484, read at [56a00585]),
    and the common multiple is the step of
    [Monoid.exists_orderOf_eq_exponent] (GroupTheory/Exponent.lean,
    line 441), for a commutative monoid with orders as the relation
    [IsOrderOf]; Algebra/OrderProduct reads it in a finite abelian
    group. Nothing is copied.

    Contents:
    1. Powers of commuting elements
    2. Coprime orders
    3. A common multiple of two orders

    Layer: Algebra.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Combinatorics Require Import NatDivision NatCoprime.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Power.
From Quince.Algebra Require Import Sylow ConjugateSubgroup SylowCount MonoidOrder.

Local Open Scope nat_scope.

Local Lemma lt_zero_mul (m n : nat) (hm : 0 < m) (hn : 0 < n) : 0 < m * n.
Proof.
  destruct m; [destruct (lt_irrefl 0 hm) |].
  destruct n; [destruct (lt_irrefl 0 hn) | exact _].
Qed.

Local Lemma lt_zero_prime_pow (p : Prime) (k : nat) : 0 < nat_pow p k.
Proof. induction k as [| k IH]; [exact _ | exact (lt_zero_mul _ _ (lt_zero_prime p) IH)]. Qed.

Section CommuteOrder.
  Context {A : Type} {op : A -> A -> A} {e : A} `{!IsMonoid op e}.

  Local Notation pow := (@npow A op e).
  Local Notation IsOrderOf := (@MonoidOrder.IsOrderOf A op e).
  Local Notation ord := (order_of (op := op) (e := e)).

  (** * 1. Powers of commuting elements *)

  Lemma commute_pow_r (x y : A) (c : op x y = op y x) (n : nat)
    : op x (pow y n) = op (pow y n) x.
  Proof.
    induction n as [| n IH].
    - exact (monoid_unit_r x @ (monoid_unit_l x)^).
    - change (pow y n.+1) with (op y (pow y n)).
      refine (sg_assoc _ _ _ @ ap (fun w => op w _) c @ (sg_assoc _ _ _)^ @ _).
      exact (ap (op y) IH @ sg_assoc _ _ _).
  Qed.

  Lemma commute_pow (x y : A) (c : op x y = op y x) (i j : nat)
    : op (pow x i) (pow y j) = op (pow y j) (pow x i).
  Proof. apply commute_pow_r. exact (commute_pow_r y x c^ i)^. Qed.

  Lemma pow_op_commute (x y : A) (c : op x y = op y x) (n : nat)
    : pow (op x y) n = op (pow x n) (pow y n).
  Proof.
    induction n as [| n IH].
    - exact (monoid_unit_l e)^.
    - change (op (op x y) (pow (op x y) n) = op (op x (pow x n)) (op y (pow y n))).
      rewrite IH. refine ((sg_assoc _ _ _)^ @ ap (op x) _ @ sg_assoc _ _ _).
      refine (sg_assoc _ _ _ @ ap (fun w => op w _) _ @ (sg_assoc _ _ _)^).
      exact (commute_pow_r y x c^ n).
  Qed.

  (** * 2. Coprime orders *)

  (** If [(x y)ʲ = e] and [y] has order [b], then [x^(b j) = e]. *)
  Lemma pow_unit_of_op (x y : A) (b j : nat) (c : op x y = op y x) (hy : IsOrderOf y b)
    (r : pow (op x y) j = e) : pow x (b * j) = e.
  Proof.
    pose proof (ap (fun w => pow w b) r @ npow_one_l b) as rb. cbn in rb.
    rewrite (pow_op_commute x y c j), (pow_op_commute _ _ (commute_pow x y c j j) b) in rb.
    rewrite <- !npow_mul in rb. refine ((monoid_unit_r _)^ @ _ @ rb).
    exact (ap (op _) (snd (hy _) (nat_divides_mul_l' b j))^).
  Qed.

  Theorem isorderof_op_coprime (x y : A) (a b : nat) (c : op x y = op y x)
    (hx : IsOrderOf x a) (hy : IsOrderOf y b) (cop : nat_gcd a b = 1)
    : IsOrderOf (op x y) (a * b).
  Proof.
    intro j. split.
    - intro r. apply (nat_coprime_mul_divides a b j cop).
      + apply (nat_coprime_divides_mul a b j cop), (fst (hx _)).
        exact (pow_unit_of_op x y b j c hy r).
      + apply (nat_coprime_divides_mul b a j (nat_gcd_comm b a @ cop)), (fst (hy _)).
        exact (pow_unit_of_op y x a j c^ hx (ap (fun w => pow w j) c^ @ r)).
    - intro d. refine (pow_op_commute x y c j @ ap011 op (snd (hx j) _) (snd (hy j) _)
                       @ monoid_unit_l e).
      + exact (nat_divides_trans (nat_divides_mul_l' a b) d).
      + exact (nat_divides_trans (nat_divides_mul_r' a b) d).
  Qed.

  Theorem order_of_op_coprime `{ExcludedMiddle} (x y : A) (c : op x y = op y x)
    (cop : nat_gcd (ord x) (ord y) = 1) : ord (op x y) = ord x * ord y.
  Proof.
    exact (order_of_eq _ _ (isorderof_op_coprime x y _ _ c (isorderof_order_of x)
                              (isorderof_order_of y) cop)).
  Qed.

End CommuteOrder.

(** A positive [n] is [pᵏ u] with [p ∤ u]. *)
Lemma prime_split (p : Prime) (n : nat) (hn : 0 < n)
  : {k : nat & {u : nat & ((n = (nat_pow p k * u)%nat) * ~ (p | u))%type}}.
Proof.
  destruct (max_prime_power p gt_one_isprime n hn) as [k [[u hu] np]].
  exists k, u. split. 1: exact (hu^ @ nat_mul_comm _ _).
  intros [w hw]. apply np. exists w. refine (nat_mul_assoc _ _ _ @ _). destruct hw. exact hu.
Defined. (* computes: prime_split_12 reduces through it *)

(** If [p | n] then the part [u] of [n = pᵏ u] prime to [p] is below [n]. *)
Lemma prime_split_lt (p : Prime) (n k u : nat) (hn0 : 0 < n) (dp : (p | n))
  (hn : n = nat_pow p k * u) (nu : ~ (p | u)) : u < n.
Proof.
  apply lt_iff_not_geq. intro g. apply nu.
  pose proof (leq_antisym (leq_divides u n hn0 (nat_pow p k; hn^)) g) as q.
  destruct q^. exact dp.
Qed.

Example prime_split_12 : (prime_split (2; isprime_2) 12 _).1 = 2 := idpath.

Section CommonOrder.
  Context {A : Type} {op : A -> A -> A} {e : A} `{!IsCommutativeMonoid op e}.

  Local Notation pow := (@npow A op e).
  Local Notation IsOrderOf := (@MonoidOrder.IsOrderOf A op e).

  (** * 3. A common multiple of two orders *)

  (** Some element has a positive order that [a] and [b] divide. *)
  Definition CommonMultipleOrder (a b : nat) : Type
    := {z : A & {c : nat & (IsOrderOf z c * (0 < c) * (a | c) * (b | c))%type}}.

  (** The step: [y] has order [pᵏ u] with [p ∤ u], and [z] has a positive
      order that [a] and [u] divide. *)
  Lemma common_multiple_order_step (p : Prime) (k u a : nat) (y z : A) (cz : nat)
    (hy : IsOrderOf y (nat_pow p k * u)) (nu : ~ (p | u))
    (hz : IsOrderOf z cz) (hcz : 0 < cz) (ha : (a | cz)) (hu : (u | cz))
    : CommonMultipleOrder a (nat_pow p k * u).
  Proof.
    destruct (prime_split p cz hcz) as [j [v [hc nv]]].
    pose proof (gt_zero_divides _ _ (v; nat_mul_comm _ _ @ hc^) hcz) as hpj.
    pose proof (gt_zero_divides _ _ (nat_pow p j; hc^) hcz) as hv.
    assert (uv : (u | v)).
    { apply (divides_cancel_prime_pow p u v j nu). rewrite hc in hu.
      exact (transport (fun w => (u | w)) (nat_mul_comm _ _) hu). }
    destruct (dec (k <= j)) as [l | l].
    - exists z, cz. refine (hz, hcz, ha, _). rewrite hc.
      exact (nat_divides_mul_monotone _ _ _ _ (nat_pow_divides_le p k j l) uv).
    - exists (op (pow z (nat_pow p j)) (pow y u)), (v * nat_pow p k).
      rewrite hc in hz, ha.
      pose proof (isorderof_pow_divisor z _ v hpj hz) as ox.
      pose proof (isorderof_pow_divisor y u _ (gt_zero_divides _ _ uv hv)
                    (transport (IsOrderOf y) (nat_mul_comm _ _) hy)) as oy.
      refine (isorderof_op_coprime _ _ v _ (commonoid_comm _ _) ox oy
                (nat_coprime_pow_r v p (nat_coprime_prime_r p v nv) k), _, _, _).
      + exact (lt_zero_mul _ _ hv (lt_zero_prime_pow p k)).
      + refine (nat_divides_trans ha (transport (fun w => (_ | w)) (nat_mul_comm _ _) _)).
        exact (nat_divides_mul_monotone _ _ _ _
                 (nat_pow_divides_le p j k (leq_succ_l (fst lt_iff_not_geq l))) (nat_divides_refl v)).
      + refine (transport (fun w => (_ | w)) (nat_mul_comm _ _) _).
        exact (nat_divides_mul_monotone _ _ _ _ (nat_divides_refl _) uv).
  Qed.

  Theorem common_multiple_order (x : A) (a : nat) (hx : IsOrderOf x a) (ha : 0 < a)
    (y : A) (b : nat) (hy : IsOrderOf y b) (hb : 0 < b) : CommonMultipleOrder a b.
  Proof.
    revert y hy hb. induction b as [b IH] using nat_ind_strong. intros y hy hb.
    destruct (dec (1 < b)) as [l | l].
    - destruct (exists_prime_divisor b l) as [p dp].
      destruct (prime_split p b hb) as [k [u [hn nu]]].
      pose proof (prime_split_lt p b k u hb dp hn nu) as ub.
      rewrite hn in hy |- *.
      pose proof (gt_zero_divides _ _ (u; nat_mul_comm _ _) (hn # hb)) as hpk.
      pose proof (gt_zero_divides _ _ (nat_pow p k; idpath) (hn # hb)) as hu.
      destruct (IH u ub (pow y (nat_pow p k)) (isorderof_pow_divisor y _ u hpk hy) hu)
        as [z [cz [[[hz hcz] hac] huc]]].
      exact (common_multiple_order_step p k u a y z cz hy nu hz hcz hac huc).
    - exists x, a. refine (hx, ha, nat_divides_refl a, _).
      destruct b as [| [| b]];
        [destruct (lt_irrefl 0 hb) | exact (nat_divides_one_l a) | destruct (l _)].
  Qed.

End CommonOrder.

(** In the trivial monoid the unit serves any two divisors of [1]. *)
Example common_multiple_order_tt
  : CommonMultipleOrder (op := fun _ _ : Unit => tt) (e := tt) 1 1
  := (tt; (1; (isorderof_unit, _, nat_divides_refl 1, nat_divides_refl 1))).
