(** Minsky machines without self loops as regular FRACTRAN programs
    (Lemma 6.2). Fix two sequences of primes [p] and [q], each
    injective and the two disjoint. A state [(i, v)] of a machine with
    registers below [n] is encoded as [p_i · q_0^{v_0} ⋯ q_{n-1}^{v_{n-1}}]
    ([mf_enc]). An instruction at label [i] becomes the fractions
    [p_{i+1} q_α / p_i] for [INC α], and [p_{i+1} / p_i q_α] then
    [p_j / p_i] for [DEC α j] ([mf_instr]); a machine becomes the
    fractions of its instructions in order ([mf_code]), a regular
    program ([fr_regular_mf_code]). Each step of the machine is one
    step of the program ([mf_code_step]); at a label outside the code
    the program stops ([mf_code_stop]); and so, since the program is
    deterministic, the machine halts from a state exactly when the
    program halts from its code ([mf_halts_iff]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 6.2, Lemma 6.2 and its proof, pp.
    35:18-35:19, after Conway, "FRACTRAN: a simple universal
    programming language for arithmetic" (1987), as the paper cites
    it. A fraction [p_j / p_i] whose label is not [i] never applies
    to the code of a state at [i], because [j ≠ i]: this is where a
    self loop would break the simulation.

    Contents:
    1. Prime factors
    2. The encoding
    3. The program
    4. One step and stopping
    5. Lemma 6.2

    Layer: Logic.
    Dependencies: Hierarchy List, Update; Combinatorics GraphPaths,
    NatDivides, NatDivModLaws, NatPrime; Logic Minsky, MinskySelfLoop, Fractran; HoTT Basics, Types,
    Types.Option, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Types.Option Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Update.
From Quince.Combinatorics Require Import GraphPaths NatDivides NatDivModLaws NatPrime.
From Quince.Logic Require Import Minsky MinskySelfLoop Fractran.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Prime factors *)

(** A prime that divides a prime is that prime. *)
Lemma mf_prime_divides_prime (r s : Prime) (d : (r | s)) : nat_of_prime r = s.
Proof.
  destruct (isprime (n := s) r d) as [e | e]; [| exact e].
  elim (lt_irrefl 1 (transport (fun m => 1 < m) e gt_one_isprime)).
Qed.

(** A prime that divides a power of a prime is that prime. *)
Lemma mf_prime_divides_pow (r s : Prime) (e : nat) (d : (r | nat_pow s e))
  : nat_of_prime r = s.
Proof.
  induction e as [| e IH].
  - elim (lt_irrefl 1 (lt_lt_leq_trans gt_one_isprime (leq_divides _ _ _ d))).
  - destruct (nat_divides_prime_l r s (nat_pow s e) d) as [d' | d'];
      [exact (mf_prime_divides_prime r s d') | exact (IH d')].
Qed.

Lemma mf_mul_pos (a b : nat) (ha : 0 < a) (hb : 0 < b) : 0 < a * b.
Proof.
  destruct a as [| a]; [elim (not_lt_zero_r _ ha) |].
  destruct b as [| b]; [elim (not_lt_zero_r _ hb) |].
  exact _.
Qed.

Lemma mf_swap (a b c : nat) : a * (b * c) = b * (a * c).
Proof.
  rewrite !nat_mul_assoc. exact (ap (fun t => t * c) (nat_mul_comm a b)).
Qed.

(** * 2. The encoding *)

(** [q_0^{v_0} ⋯ q_{n-1}^{v_{n-1}}]. *)
Fixpoint mf_regs (q : nat -> Prime) (n : nat) (v : nat -> nat) : nat
  := match n with
     | 0 => 1
     | S n => mf_regs q n v * nat_pow (q n) (v n)
     end.

Example mf_regs_example : mf_regs (fun _ => prime_seven) 2 (fun i => i) = 7 := idpath.

(** The code of a state. *)
Definition mf_enc (p q : nat -> Prime) (n : nat) (x : mm_state) : nat
  := p (fst x) * mf_regs q n (snd x).

Example mf_enc_example
  : mf_enc (fun _ => prime_seven) (fun _ => prime_seven) 1 (0, fun _ => 1) = 49 := idpath.

(** [mf_regs] reads only the registers below [n]. *)
Lemma mf_regs_ext (q : nat -> Prime) (n : nat) (v w : nat -> nat)
  (h : forall k, k < n -> v k = w k)
  : mf_regs q n v = mf_regs q n w.
Proof.
  induction n as [| n IH]; [reflexivity |]. cbn.
  rewrite (IH (fun k l => h k (leq_succ_r l))), (h n _). reflexivity.
Qed.

(** * 3. The program *)

Section Program.

  Context (p q : nat -> Prime).

  (** The fractions of the instruction at label [i]. *)
  Definition mf_instr (i : nat) (ι : mm_instr) : list (nat * nat)
    := match ι with
       | mm_inc α => [(p (S i) * q α, nat_of_prime (p i))]
       | mm_dec α j => [(nat_of_prime (p (S i)), p i * q α), (nat_of_prime (p j), nat_of_prime (p i))]
       end.

  (** The fractions of [(s, P)], label by label. *)
  Fixpoint mf_code (s : nat) (P : list mm_instr) : list (nat * nat)
    := match P with
       | nil => nil
       | ι :: P => mf_instr s ι ++ mf_code (S s) P
       end.

  Lemma fr_regular_app (A B : list (nat * nat)) (ha : fr_regular A) (hb : fr_regular B)
    : fr_regular (A ++ B).
  Proof.
    induction A as [| [a b] A IH]; [exact hb |].
    exact (fst ha, IH (snd ha)).
  Qed.

  Lemma fr_regular_mf_code (s : nat) (P : list mm_instr) : fr_regular (mf_code s P).
  Proof.
    revert s; induction P as [| ι P IH]; intro s; [exact tt |].
    refine (fr_regular_app _ _ _ (IH (S s))).
    destruct ι; cbn.
    - exact (lt_zero_prime _, tt).
    - exact (mf_mul_pos _ _ (lt_zero_prime _) (lt_zero_prime _), (lt_zero_prime _, tt)).
  Qed.

End Program.

Example mf_instr_example
  : mf_instr (fun _ => prime_seven) (fun _ => prime_seven) 0 (mm_inc 0) = [(49, 7)]
  := idpath.

Example mf_code_example
  : mf_code (fun _ => prime_seven) (fun _ => prime_seven) 1 (mm_dec 0 0 :: nil)
    = [(7, 49), (7, 7)]
  := idpath.

(** FRACTRAN over a concatenation. *)
Lemma fr_step_app_l (A B : list (nat * nat)) (x y : nat) (s : fr_step A x y)
  : fr_step (A ++ B) x y.
Proof.
  induction A as [| [a b] A IH]; [destruct s |].
  destruct s as [e | [n s]]; [exact (inl e) | exact (inr (n, IH s))].
Qed.

Lemma fr_step_app_r (A B : list (nat * nat)) (x y : nat) (h : fr_stop A x)
  (s : fr_step B x y)
  : fr_step (A ++ B) x y.
Proof.
  induction A as [| [a b] A IH]; [exact s |].
  destruct (fst (fr_stop_cons_iff a b A x) h) as [n h'].
  exact (inr (n, IH h')).
Qed.

Lemma fr_stop_app (A B : list (nat * nat)) (x : nat) (ha : fr_stop A x) (hb : fr_stop B x)
  : fr_stop (A ++ B) x.
Proof.
  induction A as [| [a b] A IH]; [exact hb |].
  destruct (fst (fr_stop_cons_iff a b A x) ha) as [n h'].
  exact (snd (fr_stop_cons_iff a b (A ++ B) x) (n, IH h')).
Qed.

(** * 4. One step and stopping *)

Section Simulation.

  Context (p q : nat -> Prime)
    (hp : forall i i', nat_of_prime (p i) = p i' -> i = i')
    (hq : forall j j', nat_of_prime (q j) = q j' -> j = j')
    (hpq : forall i j, nat_of_prime (p i) <> q j)
    (n : nat).

  Local Notation enc := (mf_enc p q n).
  Local Notation regs := (mf_regs q n).

  (** [p_k] divides no product of the [q]s. *)
  Lemma mf_p_regs (k : nat) (v : nat -> nat) : ~ (p k | regs v).
  Proof.
    unfold regs. induction n as [| m IH]; intro d; cbn in d.
    - exact (lt_irrefl 1 (lt_lt_leq_trans gt_one_isprime (leq_divides _ _ _ d))).
    - destruct (nat_divides_prime_l (p k) _ _ d) as [d' | d']; [exact (IH d') |].
      exact (hpq k m (mf_prime_divides_pow (p k) (q m) _ d')).
  Qed.

  (** [q_α] divides the product exactly when register [α] is not [0]. *)
  Lemma mf_q_regs (α : nat) (v : nat -> nat) (d : (q α | regs v)) : 0 < v α.
  Proof.
    unfold regs in d. induction n as [| m IH]; cbn in d.
    - elim (lt_irrefl 1 (lt_lt_leq_trans gt_one_isprime (leq_divides _ _ _ d))).
    - destruct (nat_divides_prime_l (q α) _ _ d) as [d' | d']; [exact (IH d') |].
      pose proof (hq _ _ (mf_prime_divides_pow (q α) (q m) _ d')) as e. destruct e.
      destruct (v α) as [| e]; [| exact _].
      elim (lt_irrefl 1 (lt_lt_leq_trans gt_one_isprime (leq_divides _ _ _ d'))).
  Qed.

  (** Taking one from register [α] below [n] divides by [q_α]. *)
  Lemma mf_regs_pred (α x : nat) (v : nat -> nat) (l : α < n) (e : v α = S x)
    : regs v = q α * regs (update v α x).
  Proof.
    induction n as [| m IH]; [elim (not_lt_zero_r _ l) |].
    change (mf_regs q m v * nat_pow (q m) (v m)
            = q α * (mf_regs q m (update v α x) * nat_pow (q m) (update v α x m))).
    destruct (equiv_leq_lt_or_eq (leq_pred' l)) as [l' | e'].
    - rewrite (IH l'), (update_other _ v α m x); [exact (nat_mul_assoc _ _ _)^ |].
      intro f; destruct f; exact (lt_irrefl _ l').
    - destruct e'. rewrite e, update_same, (mf_regs_ext q α (update v α x) v).
      + exact (mf_swap _ _ _)^.
      + intros k k'. refine (update_other _ v α k x _).
        intro f; destruct f; exact (lt_irrefl _ k').
  Qed.

  (** Adding one to register [α] below [n] multiplies by [q_α]. *)
  Lemma mf_regs_succ (α : nat) (v : nat -> nat) (l : α < n)
    : regs (update v α (S (v α))) = q α * regs v.
  Proof.
    rewrite (mf_regs_pred α (v α) _ l (update_same _ _ _ _)).
    refine (ap (fun t => q α * t) (mf_regs_ext q n _ _ _)). intros k _.
    rewrite !update_const. destruct (dec_paths α k) as [f | _]; [destruct f |]; reflexivity.
  Qed.

  (** [p_k] with [k] apart from [i] divides [a · p_i · R] only through
      [a]. *)
  Lemma mf_p_free (k i : nat) (ni : k <> i) (v : nat -> nat)
    (a : nat) (ha : ~ (p k | a))
    : ~ (p k | a * enc (i, v)).
  Proof.
    intro d. unfold mf_enc in d; cbn in d.
    destruct (nat_divides_prime_l (p k) _ _ d) as [d' | d']; [exact (ha d') |].
    destruct (nat_divides_prime_l (p k) _ _ d') as [d'' | d''].
    - exact (ni (hp _ _ (mf_prime_divides_prime (p k) (p i) d''))).
    - exact (mf_p_regs k v d'').
  Qed.

  (** The fractions of an instruction at a label [k] other than [i],
      not a self loop, do not apply at [i]. *)
  Lemma mf_instr_stop (k i : nat) (ι : mm_instr) (ni : k <> i)
    (nsl : forall α, ι <> mm_dec α k) (v : nat -> nat)
    : fr_stop (mf_instr p q k ι) (enc (i, v)).
  Proof.
    pose (nk := fun (s : Prime) (d : (p k | s)) => mf_prime_divides_prime (p k) s d).
    assert (hS : ~ (p k | p (S k))) by exact (fun d => neq_nat_succ' k (hp _ _ (nk _ d))).
    assert (hQ : forall α, ~ (p k | q α)) by exact (fun α d => hpq k α (nk _ d)).
    assert (den : forall a b, ~ (p k | a) -> ~ (p k * b | a)).
    { intros a b h d. exact (h (nat_divides_trans (nat_divides_mul_l' _ _) d)). }
    destruct ι as [α | α j]; cbn.
    - refine (snd (fr_stop_cons_iff _ _ _ _) (_, fr_stop_nil _)).
      apply mf_p_free; [exact ni |].
      intro d. destruct (nat_divides_prime_l (p k) _ _ d) as [d' | d']; [exact (hS d') | exact (hQ α d')].
    - refine (snd (fr_stop_cons_iff _ _ _ _) (_, snd (fr_stop_cons_iff _ _ _ _) (_, fr_stop_nil _))).
      + apply den, mf_p_free; [exact ni | exact hS].
      + apply mf_p_free; [exact ni |].
        intro d. destruct (nsl α (ap (mm_dec α) (hp _ _ (nk _ d))^)).
  Qed.

  (** The fractions of the instruction at [i] run it. *)
  Lemma mf_instr_step (i : nat) (ι : mm_instr) (l : mm_reg ι < n) (v : nat -> nat)
    : fr_step (mf_instr p q i ι) (enc (i, v)) (enc (mm_exec ι i v)).
  Proof.
    unfold mf_enc. destruct ι as [α | α j]; cbn [mf_instr mm_exec fst snd mm_reg] in *.
    - left. rewrite (mf_regs_succ α v l), (mf_swap (p i)), (mf_swap (p i)).
      exact (nat_mul_assoc _ _ _).
    - destruct (mm_nat_cases (v α)) as [z | [x z]]; rewrite z.
      + right. refine (_, inl (mf_swap _ _ _)). intros [k d]. cbn.
        rewrite (mf_swap k), (mf_swap (p (S i))) in d.
        pose proof (isinj_nat_mul_l _ (lt_zero_prime (p i)) _ _ d) as d'.
        destruct (nat_divides_prime_l (q α) _ _ ((k; d') : (q α | p (S i) * regs v)))
          as [d'' | d''].
        * exact (hpq _ _ (mf_prime_divides_prime (q α) (p (S i)) d'')^).
        * pose proof (mf_q_regs α v d'') as w. rewrite z in w. exact (not_lt_zero_r _ w).
      + left. rewrite (mf_regs_pred α x v l z), (mf_swap (p i) (q α)).
        rewrite <- (nat_mul_assoc (p i) (q α)). cbn [fst snd].
        rewrite (mf_swap (p i) (q α)), (mf_swap (p i) (p (S i))). exact (mf_swap _ _ _).
  Qed.

  (** The machine without its first instruction. *)
  Lemma mm_no_self_loops_tail (s : nat) (ι : mm_instr) (P : list mm_instr)
    (h : mm_no_self_loops s (ι :: P))
    : mm_no_self_loops (S s) P.
  Proof.
    intros i α e. destruct (dec_paths s i) as [d | d].
    - destruct d. rewrite (mm_at_below (S s) s P (leq_refl _)) in e. exact (mm_some_none e^).
    - exact (h i α (mm_at_tail s i ι P d @ e)).
  Qed.

  Lemma mm_regs_tail (s : nat) (ι : mm_instr) (P : list mm_instr) (h : mm_regs n s (ι :: P))
    : mm_regs n (S s) P.
  Proof.
    intros i κ e. destruct (dec_paths s i) as [d | d].
    - destruct d. rewrite (mm_at_below (S s) s P (leq_refl _)) in e. destruct (mm_some_none e^).
    - exact (h i κ (mm_at_tail s i ι P d @ e)).
  Qed.

  (** Each step of [(s, P)] is one step of its program. *)
  Lemma mf_code_step (s : nat) (P : list mm_instr) (hs : mm_no_self_loops s P)
    (hr : mm_regs n s P) (i : nat) (v : nat -> nat) (ι : mm_instr) (h : mm_at s P i = Some ι)
    : fr_step (mf_code p q s P) (enc (i, v)) (enc (mm_exec ι i v)).
  Proof.
    revert s hs hr h; induction P as [| κ P IH]; intros s hs hr h; [destruct (mm_some_none h^) |].
    cbn [mf_code]. destruct (dec_paths s i) as [d | d].
    - destruct d. rewrite mm_at_head in h. destruct (isinj_some h).
      exact (fr_step_app_l _ _ _ _ (mf_instr_step s κ (hr _ _ (mm_at_head _ _ _)) v)).
    - rewrite (mm_at_tail _ _ _ _ d) in h. apply fr_step_app_r.
      + exact (mf_instr_stop s i κ d (fun α e => hs s α (mm_at_head _ _ _ @ ap Some e)) v).
      + exact (IH (S s) (mm_no_self_loops_tail _ _ _ hs) (mm_regs_tail _ _ _ hr) h).
  Qed.

  (** At a label outside the code the program stops. *)
  Lemma mf_code_stop (s : nat) (P : list mm_instr) (hs : mm_no_self_loops s P)
    (i : nat) (v : nat -> nat) (h : mm_out s P i)
    : fr_stop (mf_code p q s P) (enc (i, v)).
  Proof.
    revert s hs h; induction P as [| κ P IH]; intros s hs h; [exact (fr_stop_nil _) |].
    cbn [mf_code]. destruct (dec_paths s i) as [d | d].
    - destruct d. unfold mm_out in h. rewrite mm_at_head in h. destruct (mm_some_none h).
    - unfold mm_out in h. rewrite (mm_at_tail _ _ _ _ d) in h. apply fr_stop_app.
      + exact (mf_instr_stop s i κ d (fun α e => hs s α (mm_at_head _ _ _ @ ap Some e)) v).
      + exact (IH (S s) (mm_no_self_loops_tail _ _ _ hs) h).
  Qed.

  (** * 5. Lemma 6.2 *)

  (** Lemma 6.2: a machine without self loops, with registers below
      [n], halts from a state exactly when its program halts from the
      state's code. *)
  Theorem mf_halts_iff (s : nat) (P : list mm_instr) (hs : mm_no_self_loops s P)
    (hr : mm_regs n s P) (x : mm_state)
    : mm_halts s P x <-> fr_halts (mf_code p q s P) (enc x).
  Proof.
    split; intro h; strip_truncations; destruct h as [y [r ho]]; strip_truncations.
    - refine (tr (enc y; (tr _, _))).
      + refine (gfoldr (B := fun u => gpaths (fr_step (mf_code p q s P)) (enc u) (enc y))
                  _ (gnil _) r).
        intros [i w] u' e g. unfold mm_step in e; cbn [fst snd] in e.
        destruct (mm_at_cases s P i) as [hP | [ι hP]]; rewrite hP in e; [destruct e |].
        destruct e. exact (gcons (mf_code_step s P hs hr i w ι hP) g).
      + destruct y as [i w]. exact (mf_code_stop s P hs i w ho).
    - refine (gfoldr (B := fun u => forall x, u = enc x -> mm_halts s P x) _ _ r x idpath).
      + intros u u' e IH [i w] ex.
        destruct (mm_at_cases s P i) as [hP | [ι hP]]; [exact (mm_halts_out s P (i, w) hP) |].
        apply (mm_halts_at s P i w ι hP). apply IH. rewrite ex in e.
        exact (fr_step_det _ (fr_regular_mf_code p q s P) _ _ _ e (mf_code_step s P hs hr i w ι hP)).
      + intros [i w] ey.
        destruct (mm_at_cases s P i) as [hP | [ι hP]]; [exact (mm_halts_out s P (i, w) hP) |].
        rewrite ey in ho. elim (ho _ (mf_code_step s P hs hr i w ι hP)).
  Qed.

End Simulation.
