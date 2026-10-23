(** Orders of products in a finite abelian group, and an element whose
    order every order divides. If [x] has order [v] and [y] has order
    [pᵏ] with [p] a prime not dividing [v], then [x y] has order [v pᵏ]:
    a power [(x y)ʲ = e] gives [y^(j v) = e] and [x^(j pᵏ) = e], so [pᵏ]
    and [v] both divide [j]. From this, by strong induction on the order
    [n] of [b], any [a] and [b] have a [c] whose order both orders
    divide: split [n = pᵏ u] with [p ∤ u], take [c'] for [a] and [bᵖᵏ],
    of order [u], and split the order of [c'] as [pʲ v]; if [j < k],
    [c'^(pʲ) bᵘ] of order [v pᵏ] serves, else [c'] does. Folding over an
    enumeration of the group gives an element whose order every order
    divides, so its order [m] has [xᵐ = e] for every [x].

    Original. The statements are Mathlib's
    [orderOf_mul_eq_mul_orderOf_of_coprime]
    (GroupTheory.OrderOfElement) for coprime orders [v] and [pᵏ], and
    [Monoid.exists_orderOf_eq_exponent] (GroupTheory.Exponent) in the
    form that every order divides the one found; nothing is copied.

    Contents:
    1. Prime powers
    2. The order of a product
    3. A common multiple of two orders
    4. An element whose order every order divides

    Layer: Algebra.
    Dependencies: ConjugateSubgroup, ElementOrder, Sylow, SylowCount;
    Hierarchy Operations,
    Notations, Monoid, Group, Power; HoTT Basics, Types, Truncations,
    Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Spaces.Nat.Division
  Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Power.
From Quince.Algebra Require Import ConjugateSubgroup ElementOrder Sylow SylowCount.

Local Open Scope nat_scope.

(** * 1. Prime powers *)

(** [pᵏ | j v] with [p ∤ v] gives [pᵏ | j]. *)
Lemma prime_pow_cancel (p : Prime) (v : nat) (nd : ~ (p | v))
  : forall k j : nat, (nat_pow p k | j * v) -> (nat_pow p k | j).
Proof.
  intro k. induction k as [| k IH]; intros j d. 1: exact (nat_divides_one_l j).
  destruct (nat_divides_prime_l p j v (nat_divides_trans (nat_divides_mul_l' p (nat_pow p k)) d))
    as [[i hi] | pv].
  2: destruct (nd pv).
  destruct hi, d as [t ht].
  assert (c : t * nat_pow p k * p = i * v * p).
  { refine ((nat_mul_assoc _ _ _)^ @ ap (nat_mul t) (nat_mul_comm _ _) @ ht @ _).
    refine ((nat_mul_assoc _ _ _)^ @ ap (nat_mul i) (nat_mul_comm _ _) @ nat_mul_assoc _ _ _). }
  destruct (IH i (t; isinj_nat_mul_r p (lt_zero_prime p) _ _ c)) as [s hs].
  exists s. destruct hs. refine (_ @ nat_mul_assoc _ _ _).
  exact (ap (nat_mul s) (nat_mul_comm _ _)).
Qed.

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


Section OrderProduct.
  Context `{Funext} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsAbGroup op e inv}
    `{Finite A}.

  Local Instance mult_op : Mult A := op.
  Local Instance one_op : One A := e.
  Local Instance iscommutativemonoid_op : IsCommutativeMonoid (A := A) mult one
    := iscommutativemonoid_isabgroup.

  Local Notation pow := (@npow A op e).
  Local Notation ord := (elem_order (op := op) (e := e) (inv := inv)).

  (** * 2. The order of a product *)

  (** If [xʲ = e] then [(x y)ʲ = yʲ]. *)
  Lemma pow_op_unit_l (x y : A) (j : nat) (q : pow x j = e) : pow (op x y) j = pow y j.
  Proof.
    refine (npow_mult_distrib x y j @ _). cbn. exact (ap (fun w => op w _) q @ monoid_unit_l _).
  Qed.

  Lemma pow_unit_mul_l (z : A) (m j : nat) (r : pow z j = e) : pow z (m * j) = e.
  Proof. exact (npow_mul z m j @ ap (fun w => pow w m) r @ npow_one_l m). Qed.

  Theorem elem_order_op_prime (p : Prime) (k : nat) (x y : A) (nd : ~ (p | ord x))
    (hy : ord y = nat_pow p k) : ord (op x y) = ord x * nat_pow p k.
  Proof.
    pose proof (fun j => pow_unit_iff_divides (inv := inv) y j) as iy. rewrite hy in iy.
    pose proof (fun j => pow_unit_iff_divides (inv := inv) x j) as ix.
    apply elem_order_unique.
    - refine (npow_mult_distrib x y _ @ _). cbn.
      refine (ap011 op (snd (ix _) (nat_divides_mul_l' _ _)) (snd (iy _) (nat_divides_mul_r' _ _))
              @ monoid_unit_l _).
    - intros j r.
      assert (dk : (nat_pow p k | j)).
      { apply (prime_pow_cancel p (ord x) nd).
        refine (transport (fun w => (_ | w)) (nat_mul_comm _ _) _). apply (fst (iy _)).
        refine ((pow_op_unit_l x y _ (snd (ix _) (nat_divides_mul_l' _ _)))^ @ _).
        exact (pow_unit_mul_l _ _ _ r). }
      destruct dk as [t ht]. destruct ht.
      apply nat_divides_mul_monotone. 2: exact (nat_divides_refl _).
      apply (divides_cancel_prime_pow p (ord x) t k nd). apply (fst (ix _)).
      refine ((pow_op_unit_l y x _ (snd (iy _) (nat_divides_mul_r' _ _)))^ @ _).
      exact (ap (fun w => pow w _) (abgroup_comm y x) @ r).
  Qed.

  (** * 3. A common multiple of two orders *)

  (** The orders of [a] and [b] both divide the order of [c]. *)
  Definition CommonOrder (a b c : A) : Type := (ord a | ord c) * (ord b | ord c).

  (** When the order of [c'] is [pʲ v] with [j ≤ k], [c'^(pʲ) bᵘ] has
      order [v pᵏ]. *)
  Lemma common_order_le (p : Prime) (k u j v : nat) (a b c' : A)
    (hb : ord b = nat_pow p k * u) (hc : ord c' = nat_pow p j * v) (nv : ~ (p | v))
    (uv : (u | v)) (ha : (ord a | ord c')) (jk : j <= k)
    : CommonOrder a b (op (pow c' (nat_pow p j)) (pow b u)).
  Proof.
    assert (ox : ord (pow c' (nat_pow p j)) = v) by exact (elem_order_pow c' _ v hc).
    assert (oy : ord (pow b u) = nat_pow p k)
      by exact (elem_order_pow b u _ (hb @ nat_mul_comm _ _)).
    pose proof (elem_order_op_prime p k _ _ (transport (fun w => ~ (p | w)) ox^ nv) oy) as ho.
    rewrite ox in ho. unfold CommonOrder. rewrite ho. split.
    - refine (nat_divides_trans ha _). rewrite hc.
      refine (transport (fun w => (_ | w)) (nat_mul_comm _ _) _).
      exact (nat_divides_mul_monotone _ _ _ _ (nat_pow_divides_le p j k jk) (nat_divides_refl v)).
    - rewrite hb. refine (transport (fun w => (_ | w)) (nat_mul_comm _ _) _).
      exact (nat_divides_mul_monotone _ _ _ _ (nat_divides_refl _) uv).
  Qed.

  (** The step: [b] has order [pᵏ u] with [p ∤ u], and [c'] serves [a]
      and an element of order [u]. *)
  Lemma common_order_step (p : Prime) (k u : nat) (a b c' : A) (hb : ord b = nat_pow p k * u)
    (nu : ~ (p | u)) (ha : (ord a | ord c')) (hu : (u | ord c')) : {c : A & CommonOrder a b c}.
  Proof.
    destruct (prime_split p (ord c') (elem_order_pos c')) as [j [v [hc nv]]].
    assert (uv : (u | v)).
    { apply (divides_cancel_prime_pow p u v j nu). rewrite hc in hu.
      exact (transport (fun w => (u | w)) (nat_mul_comm _ _) hu). }
    destruct (dec (k <= j)) as [l | l].
    - exists c'. split. 1: exact ha. rewrite hb, hc.
      exact (nat_divides_mul_monotone _ _ _ _ (nat_pow_divides_le p k j l) uv).
    - exists (op (pow c' (nat_pow p j)) (pow b u)).
      exact (common_order_le p k u j v a b c' hb hc nv uv ha (leq_succ_l (fst lt_iff_not_geq l))).
  Qed.

  Theorem common_order (a b : A) : {c : A & CommonOrder a b c}.
  Proof.
    revert b. assert (gen : forall n b, ord b = n -> {c : A & CommonOrder a b c}).
    2: exact (fun b => gen _ b idpath).
    refine (nat_ind_strong _ _). intros n IH b hb.
    pose proof (hb # elem_order_pos b) as n0.
    destruct (dec (1 < n)) as [l | l].
    - destruct (exists_prime_divisor n l) as [p dp].
      destruct (prime_split p n n0) as [k [u [hn nu]]].
      pose proof (elem_order_pow b _ u (hb @ hn)) as ob.
      destruct (IH u (prime_split_lt p n k u n0 dp hn nu) _ ob) as [c' [ha hu]].
      exact (common_order_step p k u a b c' (hb @ hn) nu ha (transport (fun w => (w | _)) ob hu)).
    - exists a. split. 1: exact (nat_divides_refl _). rewrite hb.
      destruct n as [| [| n]];
        [destruct (lt_irrefl 0 n0) | exact (nat_divides_one_l _) | destruct (l _)].
  Qed.

  (** * 4. An element whose order every order divides *)

  Lemma common_order_fin (N : nat) (f : Fin N -> A) : {c : A & forall i, (ord (f i) | ord c)}.
  Proof.
    induction N as [| N IH].
    - exists e. intros [].
    - destruct (IH (f o inl)) as [c hc]. destruct (common_order c (f (inr tt))) as [d [h1 h2]].
      exists d. intros [i | []]; [exact (nat_divides_trans (hc i) h1) | exact h2].
  Qed.

  Theorem exponent_element : merely {c : A & forall x, (ord x | ord c)}.
  Proof.
    pose proof (merely_equiv_fin A) as m. strip_truncations. apply tr.
    destruct (common_order_fin _ m^-1) as [c hc]. exists c. intro x.
    exact (transport (fun w => (ord w | ord c)) (eissect m x) (hc (m x))).
  Qed.

  Corollary pow_exponent_element : merely {c : A & forall x, pow x (ord c) = e}.
  Proof.
    pose proof exponent_element as m. strip_truncations. destruct m as [c hc].
    exact (tr (c; fun x => snd (pow_unit_iff_divides x _) (hc x))).
  Qed.

End OrderProduct.

(** In the trivial group [tt] serves itself. *)
Example common_order_unit `{Funext}
  : CommonOrder (op := fun _ _ : Unit => tt) (e := tt) (inv := fun _ => tt)
      (IsAbGroup0 := isabgroup_unit) tt tt tt
  := (nat_divides_refl _, nat_divides_refl _).
