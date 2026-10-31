(** Lemmas on the parts of the step-indexed evaluator of
    [MuRecursive]: gathering [k] results ([mu_seq]), primitive recursion
    ([mu_rec_eval]) and the search of minimisation ([mu_search]), each
    stable under more fuel and sound for the relational semantics, and
    bounds on finitely many fuels. [MuRecursiveEval] assembles them.

    Original, following Larchey-Wendling and Forster, "Hilbert's Tenth
    Problem in Coq (Extended Version)", arXiv 2003.04604v5, Figure 2,
    p. 35:24, for what each part computes; the lemmas are written
    fresh.

    Contents:
    1. Gathering results
    2. Recursion and search
    3. Bounds on fuel

    Layer: Logic.
    Dependencies: MuRecursive, SyntheticComputability; Hierarchy
    FinSets, FinSnoc; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc.
From Quince.Logic Require Import SyntheticComputability MuRecursive.

Local Open Scope nat_scope.

(** * 1. Gathering results *)

Lemma mu_seq_some {k : nat} (u : Fin k -> option nat) (w : Fin k -> nat)
  : mu_seq u = Some w -> forall p, u p = Some (w p).
Proof.
  induction k as [|k IH]; [intros _ p; destruct p|].
  cbn. recall (mu_seq (fun j => u (inl j))) as ov eqn:E. rewrite E.
  recall (u mu_last) as oa eqn:Ea. rewrite Ea.
  destruct ov as [w'|], oa as [a|]; intro h; try destruct (none_ne_some h).
  destruct (some_inj h). intros [j | []].
  - exact (IH _ w' E j).
  - exact Ea.
Qed.

Section Funext.

  Context `{Funext}.

  Lemma mu_seq_all {k : nat} (u : Fin k -> option nat) (w : Fin k -> nat)
    : (forall p, u p = Some (w p)) -> mu_seq u = Some w.
  Proof.
    induction k as [|k IH]; intro h.
    - cbn. apply ap, path_forall. intros [].
    - cbn. rewrite (IH _ (fun j => w (inl j)) (fun j => h (inl j))).
      rewrite (h mu_last). apply ap. exact (fin_snoc_eta w).
  Qed.

End Funext.

(** * 2. Recursion and search *)

Lemma mu_rec_eval_mono {k : nat} (F F' : (Fin k -> nat) -> option nat)
  (G G' : (Fin (S (S k)) -> nat) -> option nat)
  (hF : forall v x, F v = Some x -> F' v = Some x)
  (hG : forall v x, G v = Some x -> G' v = Some x) (v : Fin k -> nat)
  : forall n x, mu_rec_eval F G v n = Some x -> mu_rec_eval F' G' v n = Some x.
Proof.
  intro n; induction n as [|n IH]; intros x h; [exact (hF _ _ h)|].
  revert h; cbn. recall (mu_rec_eval F G v n) as ov eqn:E. rewrite E.
  destruct ov as [y|]; intro h; [|destruct (none_ne_some h)].
  rewrite (IH y E). exact (hG _ _ h).
Qed.

Lemma mu_search_mono (h h' : nat -> option nat)
  (hh : forall y z, h y = Some z -> h' y = Some z)
  : forall b y b' r, b <= b' -> mu_search h y b = Some r -> mu_search h' y b' = Some r.
Proof.
  intro b; induction b as [|b IH]; intros y b' r l e; [destruct (none_ne_some e)|].
  destruct b' as [|b']; [destruct (not_lt_zero_r _ l)|].
  revert e; cbn. recall (h y) as ov eqn:E. rewrite E.
  destruct ov as [[|z]|]; intro e.
  - rewrite (hh _ _ E). exact e.
  - rewrite (hh _ _ E). exact (IH _ _ _ (leq_pred' l) e).
  - destruct (none_ne_some e).
Qed.

Lemma mu_rec_eval_sound {k : nat} (F : (Fin k -> nat) -> option nat)
  (G : (Fin (S (S k)) -> nat) -> option nat) (RF : (Fin k -> nat) -> nat -> Type)
  (RG : (Fin (S (S k)) -> nat) -> nat -> Type)
  (hF : forall v x, F v = Some x -> RF v x) (hG : forall v x, G v = Some x -> RG v x)
  (v : Fin k -> nat)
  : forall n x, mu_rec_eval F G v n = Some x -> mu_rec_rel RF RG v n x.
Proof.
  intro n; induction n as [|n IH]; intros x h; [exact (hF _ _ h)|].
  revert h; cbn. recall (mu_rec_eval F G v n) as ov eqn:E. rewrite E.
  destruct ov as [y|]; intro h; [|destruct (none_ne_some h)].
  exact (y; (IH y E, hG _ _ h)).
Qed.

(** What a successful search returns. *)
Lemma mu_search_sound (h : nat -> option nat)
  : forall b y r, mu_search h y b = Some r
    -> (y <= r) * (h r = Some 0)
       * (forall y', y <= y' -> y' < r -> {z : nat & h y' = Some (S z)}).
Proof.
  intro b; induction b as [|b IH]; intros y r e; [destruct (none_ne_some e)|].
  revert e; cbn. recall (h y) as ov eqn:E. rewrite E.
  destruct ov as [[|z]|]; intro e.
  - destruct (some_inj e). refine (leq_refl _, E, _).
    intros y' l l'. destruct (lt_irrefl _ (lt_leq_lt_trans l l')).
  - destruct (IH (S y) r e) as [[l hr] hlt]. refine (leq_succ_l l, hr, _).
    intros y' l1 l2. destruct (equiv_leq_lt_or_eq l1) as [q|p].
    + exact (hlt y' q l2).
    + destruct p. exact (z; E).
  - destruct (none_ne_some e).
Qed.

(** The search reaches [d + y] when [h] is zero there, nonzero before,
    and the bound leaves room. *)
Lemma mu_search_complete (h : nat -> option nat)
  : forall d y b, h (d + y) = Some 0
    -> (forall e, e < d -> {z : nat & h (e + y) = Some (S z)})
    -> d < b -> mu_search h y b = Some (d + y).
Proof.
  intro d; induction d as [|d IH]; intros y b h0 hlt l;
    (destruct b as [|b]; [destruct (not_lt_zero_r _ l)|]).
  - cbn. rewrite h0. reflexivity.
  - cbn. destruct (hlt 0 _) as [z hz]. cbn in hz. rewrite hz.
    refine (_ @ ap Some (nat_add_succ_r d y)).
    apply IH.
    + exact (ap h (nat_add_succ_r d y) @ h0).
    + intros e le. destruct (hlt (S e) (lt_succ le)) as [z' hz'].
      exact (z'; ap h (nat_add_succ_r e y) @ hz').
    + exact (leq_pred' l).
Qed.

(** * 3. Bounds on fuel *)

(** A bound on finitely many fuels. *)
Lemma mu_fuel_bound {k : nat} (c : Fin k -> nat) : {C : nat & forall p, c p <= C}.
Proof.
  induction k as [|k IH].
  - exact (0; fun p => Empty_rec p).
  - destruct (IH (fun j => c (inl j))) as [C hC].
    exists (nat_max C (c mu_last)). intros [j | []].
    + exact (leq_trans (hC j) (leq_nat_max_l _ _)).
    + exact (leq_nat_max_r _ _).
Qed.

(** One fuel for every [y < x], when more fuel keeps what it has. *)
Lemma mu_fuel_below (x : nat) (P : nat -> nat -> Type)
  (hP : forall y c c', c <= c' -> P y c -> P y c')
  (h : forall y, y < x -> {c : nat & P y c})
  : {C : nat & forall y, y < x -> P y C}.
Proof.
  induction x as [|x IH].
  - exact (0; fun y l => Empty_rec (not_lt_zero_r _ l)).
  - destruct (IH (fun y l => h y (lt_succ_r l))) as [C hC].
    destruct (h x (leq_refl _)) as [cx px].
    exists (nat_max C cx). intros y l.
    destruct (leq_succ_dichotomy l) as [p|l'].
    + exact (transport (fun t => P t _) (ap nat_pred p)^
               (hP _ _ _ (leq_nat_max_r _ _) px)).
    + exact (hP _ _ _ (leq_nat_max_l _ _) (hC y l')).
Qed.
