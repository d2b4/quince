(** Digit-wise AND of natural numbers. [nat_meet a b] (written [a & b]
    in the source) keeps the binary digits that [a] and [b] both have.
    It peels digits with [nat_split] as long as [a] has any, by fuel
    ([nat_meet_fuel]); more fuel changes nothing
    ([nat_meet_fuel_stable]), so it is decided by the last digits and
    the halves ([nat_meet_even_even], [nat_meet_even_odd],
    [nat_meet_odd_even], [nat_meet_odd_odd]). Two numbers are
    orthogonal ([x ⊥ y]) when [nat_meet x y = 0]: then and only then
    adding them carries nothing, so [x ⊥ y ↔ x ≼ x + y]
    ([nat_orth_iff]). Every pair splits as [a = c + x], [b = c + y]
    with [c = a & b] and [c], [x], [y] pairwise orthogonal
    ([nat_meet_split]), and such a split determines [c]
    ([nat_meet_orth_add]). With [≼] this states [c = a & b] with [+]
    and [≼] only ([nat_meet_iff]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 5.2, p. 35:15, where the bitwise operators,
    "in particular the digit by digit AND", are said to be derived from
    [≼] and [+] without a proof.

    Contents:
    1. The digit-wise AND
    2. Orthogonality
    3. Splitting a pair through its AND

    Layer: Combinatorics.
    Dependencies: Combinatorics BinomialParity, NatDouble, NatNormalize;
    HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import BinomialParity NatDouble NatNormalize.

Local Open Scope nat_scope.

(** * 1. The digit-wise AND *)

(** [nat_meet_fuel k a b]: the AND of the last [k] binary digits. *)
Fixpoint nat_meet_fuel (k a b : nat) : nat
  := match k with
     | O => O
     | S k => match nat_split a, nat_split b with
              | inr a', inr b' => S (nat_double (nat_meet_fuel k a' b'))
              | inl a', inl b' | inl a', inr b' | inr a', inl b' => nat_double (nat_meet_fuel k a' b')
              end
     end.

(** [a] has at most [a] binary digits. *)
Definition nat_meet (a b : nat) : nat := nat_meet_fuel a a b.

(** [1100₂ & 1010₂ = 1000₂], [111₂ & 101₂ = 101₂], [101₂ & 10₂ = 0]. *)
Example nat_meet_example : (nat_meet 12 10, nat_meet 7 5, nat_meet 5 2) = (8, 5, 0)
  := idpath.

Definition nat_meet_fuel_succ (k a b : nat)
  : nat_meet_fuel (S k) a b
    = match nat_split a, nat_split b with
      | inr a', inr b' => S (nat_double (nat_meet_fuel k a' b'))
      | inl a', inl b' | inl a', inr b' | inr a', inl b' => nat_double (nat_meet_fuel k a' b')
      end
  := idpath.

Lemma nat_meet_fuel_zero_l (k b : nat) : nat_meet_fuel k 0 b = 0.
Proof.
  revert b; induction k as [| k IH]; intro b; [reflexivity |].
  cbn; destruct (nat_split b); rewrite IH; reflexivity.
Qed.

Definition nat_meet_zero_l (b : nat) : nat_meet 0 b = 0 := idpath.

Lemma nat_le_double (c : nat) : c <= nat_double c.
Proof. rewrite nat_double_plus. exact (leq_add_r _ _). Qed.

Lemma nat_half_le {a n : nat} : nat_double a <= S n -> a <= n.
Proof.
  destruct a as [| c]; intro h; [exact _ |].
  cbn in h. apply leq_pred' in h.
  exact (leq_trans (leq_succ (nat_le_double c)) h).
Qed.

(** Fuel beyond [a] changes nothing. *)
Lemma nat_meet_fuel_stable (n m a b : nat) (hn : a <= n) (hm : a <= m)
  : nat_meet_fuel n a b = nat_meet_fuel m a b.
Proof.
  revert m a b hn hm; induction n as [| n IH]; intros m a b hn hm.
  - destruct (path_zero_leq_zero_r _ hn)^. exact (nat_meet_fuel_zero_l _ _)^.
  - destruct m as [| m].
    + destruct (path_zero_leq_zero_r _ hm)^. exact (nat_meet_fuel_zero_l _ _).
    + pose proof (nat_split_inv a) as e. cbn.
      destruct (nat_split a) as [a' | a'], (nat_split b) as [b' | b']; cbn in e; destruct e;
        first [ rewrite (IH m a' b' (nat_half_le hn) (nat_half_le hm)); reflexivity
              | rewrite (IH m a' b' (nat_half_le (leq_succ_l hn)) (nat_half_le (leq_succ_l hm)));
                reflexivity ].
Qed.

Lemma nat_meet_fuel_enough {k a : nat} (b : nat) (h : a <= k)
  : nat_meet_fuel k a b = nat_meet a b.
Proof. exact (nat_meet_fuel_stable k a a b h (leq_refl a)). Qed.

Local Ltac nat_meet_step_tac a b :=
  refine ((nat_meet_fuel_enough _ (leq_succ_r (leq_refl _)))^ @ _);
  rewrite nat_meet_fuel_succ,
    ?(fst (nat_split_double a)), ?(snd (nat_split_double a)),
    ?(fst (nat_split_double b)), ?(snd (nat_split_double b));
  first [ rewrite (nat_meet_fuel_enough _ (nat_le_double a))
        | rewrite (nat_meet_fuel_enough _ (leq_succ_r (nat_le_double a))) ];
  reflexivity.

(** [nat_meet] is decided by the last digits and the halves. *)
Lemma nat_meet_even_even (a b : nat)
  : nat_meet (nat_double a) (nat_double b) = nat_double (nat_meet a b).
Proof. nat_meet_step_tac a b. Qed.

Lemma nat_meet_even_odd (a b : nat)
  : nat_meet (nat_double a) (S (nat_double b)) = nat_double (nat_meet a b).
Proof. nat_meet_step_tac a b. Qed.

Lemma nat_meet_odd_even (a b : nat)
  : nat_meet (S (nat_double a)) (nat_double b) = nat_double (nat_meet a b).
Proof. nat_meet_step_tac a b. Qed.

Lemma nat_meet_odd_odd (a b : nat)
  : nat_meet (S (nat_double a)) (S (nat_double b)) = S (nat_double (nat_meet a b)).
Proof. nat_meet_step_tac a b. Qed.

(** * 2. Orthogonality *)

Lemma nat_double_zero_iff (m : nat) : nat_double m = 0 <-> m = 0.
Proof.
  split; intro e; [exact (nat_double_inj m 0 e) | exact (ap nat_double e)].
Qed.

Lemma nat_half_lt {c : nat} (h : 0 < c) : c < nat_double c.
Proof.
  destruct c as [| c]; [destruct (not_lt_zero_r _ h) |].
  cbn. apply leq_succ. exact (leq_succ (nat_le_double c)).
Qed.

(** [1010₂ ⊥ 101₂]. *)
Example nat_orth_example : nat_meet 10 5 = 0 := idpath.

Local Ltac nat_double_eq := rewrite ?nat_double_plus; nat_norm.

Lemma nat_double_add_ee (a b : nat) : nat_double a + nat_double b = nat_double (a + b).
Proof. nat_double_eq. Qed.

Lemma nat_double_add_eo (a b : nat) : nat_double a + S (nat_double b) = S (nat_double (a + b)).
Proof. nat_double_eq. Qed.

Lemma nat_double_add_oe (a b : nat) : S (nat_double a) + nat_double b = S (nat_double (a + b)).
Proof. nat_double_eq. Qed.

Lemma nat_double_add_oo (a b : nat)
  : S (nat_double a) + S (nat_double b) = nat_double (S (a + b)).
Proof. nat_double_eq. Qed.

(** [x ⊥ y] exactly when adding them carries nothing, that is [x ≼ x + y]. *)
Theorem nat_orth_iff (x y : nat) : nat_meet x y = 0 <-> nat_bitle x (x + y).
Proof.
  revert y; induction x as [x IH] using nat_ind_strong; intro y.
  destruct (nat_parity x) as [[x' ex] | [x' ex]], (nat_parity y) as [[y' ey] | [y' ey]];
    destruct ex^, ey^.
  - destruct x' as [| x0]; [exact (fun _ => nat_bitle_zero_l _, fun _ => idpath) |].
    rewrite nat_meet_even_even, nat_double_add_ee.
    exact (iff_compose (nat_double_zero_iff _) (iff_compose (IH _ (nat_half_lt _) y')
             (iff_inverse (nat_bitle_even_even _ _)))).
  - destruct x' as [| x0]; [exact (fun _ => nat_bitle_zero_l _, fun _ => idpath) |].
    rewrite nat_meet_even_odd, nat_double_add_eo.
    exact (iff_compose (nat_double_zero_iff _) (iff_compose (IH _ (nat_half_lt _) y')
             (iff_inverse (nat_bitle_even_odd _ _)))).
  - rewrite nat_meet_odd_even, nat_double_add_oe.
    exact (iff_compose (nat_double_zero_iff _)
             (iff_compose (IH _ (leq_succ (nat_le_double x')) y')
                (iff_inverse (nat_bitle_odd_odd _ _)))).
  - rewrite nat_meet_odd_odd, nat_double_add_oo.
    split; intro h; [destruct (neq_nat_zero_succ _ h^) | destruct (nat_bitle_odd_even _ _ h)].
Qed.

(** * 3. Splitting a pair through its AND *)

Local Ltac nat_meet_rw :=
  rewrite ?nat_meet_even_even, ?nat_meet_even_odd, ?nat_meet_odd_even, ?nat_meet_odd_odd.

Local Ltac nat_add_rw :=
  rewrite ?nat_double_add_ee, ?nat_double_add_eo, ?nat_double_add_oe, ?nat_double_add_oo.

(** [a = (a & b) + x] and [b = (a & b) + y], all three pairwise orthogonal. *)
Lemma nat_meet_split (a b : nat)
  : {x : nat & {y : nat & prod (a = nat_meet a b + x) (prod (b = nat_meet a b + y)
      (prod (nat_meet (nat_meet a b) x = 0)
      (prod (nat_meet (nat_meet a b) y = 0) (nat_meet x y = 0))))}}.
Proof.
  revert b; induction a as [a IH] using nat_ind_strong; intro b.
  destruct (nat_parity a) as [[a' ea] | [a' ea]], (nat_parity b) as [[b' eb] | [b' eb]];
    destruct ea^, eb^.
  1, 2: destruct a' as [| a0]; [exact (_; (_; (idpath, (idpath, (idpath, (idpath, idpath)))))) |].
  1, 2: destruct (IH _ (nat_half_lt _) b') as [x' [y' [e1 [e2 [o1 [o2 o3]]]]]].
  3, 4: destruct (IH _ (leq_succ (nat_le_double a')) b') as [x' [y' [e1 [e2 [o1 [o2 o3]]]]]].
  all: nat_meet_rw.
  all: set (c' := nat_meet _ b') in *; clearbody c'.
  all: clear IH ea eb; rewrite e1, e2.
  1: exists (nat_double x'), (nat_double y').
  2: exists (nat_double x'), (S (nat_double y')).
  3: exists (S (nat_double x')), (nat_double y').
  4: exists (nat_double x'), (nat_double y').
  all: refine (_, (_, (_, (_, _)))); nat_add_rw; nat_meet_rw;
    first [ reflexivity | rewrite o1; reflexivity | rewrite o2; reflexivity
          | rewrite o3; reflexivity ].
Qed.

(** A split into pairwise orthogonal parts determines the AND. *)
Lemma nat_meet_orth_add (c x y : nat) (hcx : nat_meet c x = 0) (hcy : nat_meet c y = 0)
  (hxy : nat_meet x y = 0)
  : nat_meet (c + x) (c + y) = c.
Proof.
  revert x y hcx hcy hxy; induction c as [c IH] using nat_ind_strong; intros x y hcx hcy hxy.
  destruct (nat_parity c) as [[c' ec] | [c' ec]], (nat_parity x) as [[x' ex] | [x' ex]],
    (nat_parity y) as [[y' ey] | [y' ey]]; destruct ec^, ex^, ey^.
  1-4: destruct c' as [| c0]; [exact hxy |].
  all: revert hcx hcy hxy; nat_meet_rw; intros hcx hcy hxy.
  all: try match goal with h : S _ = 0 |- _ => destruct (neq_nat_zero_succ _ h^) end.
  all: apply (nat_double_inj _ 0) in hcx, hcy, hxy.
  all: nat_add_rw; nat_meet_rw.
  all: first [ rewrite (IH _ (nat_half_lt _) _ _ hcx hcy hxy); reflexivity
             | rewrite (IH _ (leq_succ (nat_le_double _)) _ _ hcx hcy hxy); reflexivity ].
Qed.

(** [c = a & b] with [+] and [≼] only. *)
Theorem nat_meet_iff (a b c : nat)
  : c = nat_meet a b
    <-> {x : nat & {y : nat & prod (a = c + x) (prod (b = c + y)
          (prod (nat_bitle c a) (prod (nat_bitle c b) (nat_bitle x (x + y)))))}}.
Proof.
  split.
  - intro e. destruct e^.
    destruct (nat_meet_split a b) as [x [y [e1 [e2 [o1 [o2 o3]]]]]].
    exact (x; (y; (e1, (e2, (transport (nat_bitle _) e1^ (fst (nat_orth_iff _ _) o1),
      (transport (nat_bitle _) e2^ (fst (nat_orth_iff _ _) o2), fst (nat_orth_iff x y) o3)))))).
  - intros [x [y [e1 [e2 [l1 [l2 l3]]]]]]. destruct e1^, e2^.
    exact (nat_meet_orth_add c x y (snd (nat_orth_iff _ _) l1) (snd (nat_orth_iff _ _) l2)
             (snd (nat_orth_iff _ _) l3))^.
Qed.
