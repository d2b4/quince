(** Monomial families of power series in several variables.
    [mdelta β] is the family with coefficient [1] at [β] and [0]
    elsewhere, the series of the monomial [x^β]. Products of monomials
    add their exponents ([mconv_mdelta]), the unit family [mone] is
    [mdelta 0] ([mone_mdelta]), and so powers of monomials are monomials
    ([mps_pow_mdelta], [mps_mpower_mdelta]). Summing against [mdelta]
    picks one term ([msum_mdelta]).

    Original, written in docs/hints/05-analysis.md, Power series (d),
    lemmas 6 and 7, which ask that [mone] be a unit for [mconv] and
    that [(mvar^β)_γ = [β = γ]] ([MultiVar.v]).

    Contents:
    1. Sums with one nonzero term
    2. Monomial families

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets FinSnoc.
From Quince.Reals Require Import Axioms Derived Sum.
From Quince.Combinatorics Require Import ListSum NatNormalize.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Analysis Require Import MultiIndex MultiCauchyProduct MultiPower MultiSubst.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Sums with one nonzero term *)

Lemma sum_f_R0_single (p m : nat) (c : R)
  : sum_f_R0 (fun j => if dec (p = j) then c else 0) m = if dec (p <= m)%nat then c else 0.
Proof.
  induction m as [| m IH].
  - change (0 + (if dec (p = 0%nat) then c else 0) = if dec (p <= 0)%nat then c else 0).
    destruct (dec (p = 0%nat)) as [e | ne]; destruct (dec (p <= 0)%nat) as [l | nl].
    + cring_paths.
    + destruct nl. rewrite e. exact (leq_refl _).
    + destruct ne. exact (path_zero_leq_zero_r _ l).
    + cring_paths.
  - rewrite tech5, IH.
    destruct (dec (p <= m)%nat) as [l | nl]; destruct (dec (p = S m)) as [e | ne];
      destruct (dec (p <= S m)%nat) as [l2 | nl2]; try cring_paths.
    + destruct (lt_irrefl _ (leq_trans (transport (fun t => (t <= m)%nat) e l) (leq_refl _))).
    + destruct (nl2 (leq_succ_r l)).
    + destruct (nl2 (leq_succ_r l)).
    + destruct (nl2 (transport (fun t => (t <= S m)%nat) e^ (leq_refl _))).
    + destruct (leq_succ_dichotomy l2) as [e | l]; [destruct (ne e) | destruct (nl l)].
Qed.

(** [Σ_(j ≤ m) [p = j] [q = m - j] c = [p + q = m] c]. *)
Lemma sum_f_R0_single_pair (p q m : nat) (c : R)
  : sum_f_R0 (fun j => if dec (p = j) then (if dec (q = m - j)%nat then c else 0) else 0) m
    = if dec (p + q = m)%nat then c else 0.
Proof.
  transitivity (sum_f_R0 (fun j => if dec (p = j) then (if dec (q = m - p)%nat then c else 0)
                                   else 0) m).
  { apply sum_eq; intros j _. destruct (dec (p = j)) as [e | _]; [rewrite e |]; reflexivity. }
  rewrite sum_f_R0_single.
  destruct (dec (p <= m)%nat) as [l | nl]; destruct (dec (q = m - p)%nat) as [e | ne];
    destruct (dec (p + q = m)%nat) as [e2 | ne2]; try reflexivity.
  - destruct ne2. rewrite e, nat_add_comm. exact (nat_add_sub_l_cancel l).
  - destruct ne. rewrite <- e2. symmetry. exact (nat_add_sub_cancel_l _ _).
  - destruct nl. rewrite <- e2. exact (leq_add_r _ _).
  - destruct nl. rewrite <- e2. exact (leq_add_r _ _).
Qed.

(** * 2. Monomial families *)

End Classical.

(** [mdelta β γ] is [1] when [β = γ] and [0] otherwise, decided one
    coordinate at a time. *)
Fixpoint mdelta (n : nat) : (Fin n -> nat) -> (Fin n -> nat) -> R
  := match n with
     | O => fun _ _ => 1
     | S n => fun β γ => if dec (β (inr tt) = γ (inr tt))
                         then mdelta n (fun i => β (inl i)) (fun i => γ (inl i)) else 0
     end.
Arguments mdelta {n} β γ.

Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Example mdelta_same : mdelta (fun _ : Fin 2 => 3%nat) (fun _ => 3%nat) = 1 := idpath.

Example mdelta_other
  : mdelta (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 1%nat) 0%nat)
           (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 0%nat) 0%nat) = 0
  := idpath.

Lemma mdelta_succ {n : nat} (β γ : Fin (S n) -> nat)
  : mdelta β γ = if dec (β (inr tt) = γ (inr tt))
                 then mdelta (fun i => β (inl i)) (fun i => γ (inl i)) else 0.
Proof. reflexivity. Qed.

Lemma mdelta_ext {n : nat} : forall (β β' γ γ' : Fin n -> nat),
  (forall i, β i = β' i) -> (forall i, γ i = γ' i) -> mdelta β γ = mdelta β' γ'.
Proof.
  induction n as [| n IH]; intros β β' γ γ' hβ hγ.
  - reflexivity.
  - rewrite !mdelta_succ, (hβ (inr tt)), (hγ (inr tt)).
    destruct (dec (β' (inr tt) = γ' (inr tt))); [| reflexivity].
    apply IH; intros i; [apply hβ | apply hγ].
Qed.

Lemma mone_mdelta {n : nat} : forall (γ : Fin n -> nat), mone γ = mdelta (fun _ => 0%nat) γ.
Proof.
  induction n as [| n IH]; intros γ.
  - reflexivity.
  - rewrite mdelta_succ, <- IH. unfold mone.
    change (mdeg γ) with (mdeg (fun i => γ (inl i)) + γ (inr tt))%nat.
    destruct (dec (mdeg (fun i => γ (inl i)) + γ (inr tt) = 0)%nat) as [e | ne];
    destruct (dec (0 = γ (inr tt))%nat) as [e2 | ne2];
    destruct (dec (mdeg (fun i => γ (inl i)) = 0)%nat) as [e3 | ne3]; try reflexivity;
    pose proof (equiv_nat_add_zero (mdeg (fun i => γ (inl i))) (γ (inr tt))) as E.
    + destruct (ne3 (fst (E^-1 e))).
    + destruct (ne2 (snd (E^-1 e))^).
    + destruct (ne2 (snd (E^-1 e))^).
    + destruct (ne (E (e3, e2^))).
Qed.

(** [x^p · x^q = x^(p + q)]. *)
Lemma mconv_mdelta (n : nat) : forall (p q γ : Fin n -> nat),
  mconv n (mdelta p) (mdelta q) γ = mdelta (fun i => (p i + q i)%nat) γ.
Proof.
  induction n as [| n IH]; intros p q γ.
  - change (1 * 1 = 1). cring_paths.
  - rewrite mdelta_succ, <- sum_f_R0_single_pair.
    change (mconv (S n) (mdelta p) (mdelta q) γ)
      with (sum_f_R0 (fun j => mconv n
              (fun α => if dec (p (inr tt) = j) then mdelta (fun i => p (inl i)) α else 0)
              (fun β => if dec (q (inr tt) = γ (inr tt) - j)%nat
                        then mdelta (fun i => q (inl i)) β else 0)
              (fun i => γ (inl i))) (γ (inr tt))).
    apply sum_eq; intros j _.
    destruct (dec (p (inr tt) = j)); destruct (dec (q (inr tt) = γ (inr tt) - j)%nat);
      [apply IH | apply mconv_zero; intros; cring_paths ..].
Qed.

(** [(x^v)^k = x^(k v)]. *)
Lemma mps_pow_mdelta {n : nat} (v : Fin n -> nat) (k : nat)
  : forall γ, mps_pow (mdelta v) k γ = mdelta (fun j => (k * v j)%nat) γ.
Proof.
  induction k as [| k IH]; intros γ.
  - exact (mone_mdelta γ).
  - change (mps_pow (mdelta v) (S k) γ) with (mconv n (mdelta v) (mps_pow (mdelta v) k) γ).
    rewrite (mconv_local n _ (mdelta v) _ (mdelta (fun j => (k * v j)%nat)) γ
               (fun _ _ => idpath) (fun δ _ => IH δ)).
    rewrite mconv_mdelta. apply mdelta_ext; intros; [nat_norm | reflexivity].
Qed.

(** [(x^(v_1))^(β_1) ⋯ (x^(v_N))^(β_N) = x^(β_1 v_1 + ⋯ + β_N v_N)]. *)
Lemma mps_mpower_mdelta (N : nat) {n : nat}
  : forall (v : Fin N -> Fin n -> nat) (β : Fin N -> nat) (γ : Fin n -> nat),
    mps_mpower N (fun i => mdelta (v i)) β γ
    = mdelta (fun j => @sum_fin nat nat_add 0%nat N (fun i => (β i * v i j)%nat)) γ.
Proof.
  induction N as [| N IH]; intros v β γ.
  - exact (mone_mdelta γ).
  - change (mps_mpower (S N) (fun i => mdelta (v i)) β γ)
      with (mconv n (mps_mpower N (fun i => mdelta (v (inl i))) (fun i => β (inl i)))
                    (mps_pow (mdelta (v (inr tt))) (β (inr tt))) γ).
    rewrite (mconv_local n _ (mdelta (fun j => @sum_fin nat nat_add 0%nat N
                                         (fun i => (β (inl i) * v (inl i) j)%nat)))
               _ (mdelta (fun j => (β (inr tt) * v (inr tt) j)%nat)) γ
               (fun δ _ => IH _ _ δ) (fun δ _ => mps_pow_mdelta _ _ δ)).
    rewrite mconv_mdelta. reflexivity.
Qed.

Lemma msum_mdelta (n : nat)
  : forall (e : nat) (F : (Fin n -> nat) -> R) (γ : Fin n -> nat),
    (forall α α', (forall i, α i = α' i) -> F α = F α')
    -> msum n e (fun β => F β * mdelta β γ) = if dec (mdeg γ = e) then F γ else 0.
Proof.
  induction n as [| n IH]; intros e F γ hF.
  - destruct e as [| e].
    + change (F (fun i => Empty_rec i) * 1 = if dec (0 = 0)%nat then F γ else 0).
      destruct (dec (0 = 0)%nat) as [_ | ne]; [| destruct (ne idpath)].
      rewrite (hF _ γ (fun i => Empty_rec i)). cring_paths.
    + change (0 = if dec (0 = S e)%nat then F γ else 0).
      destruct (dec (0 = S e)%nat) as [h | _]; [destruct (neq_nat_zero_succ _ h) | reflexivity].
  - rewrite msum_succ.
    change (mdeg γ) with (mdeg (fun i => γ (inl i)) + γ (inr tt))%nat.
    rewrite nat_add_comm, <- sum_f_R0_single_pair. apply sum_eq; intros k _.
    transitivity (msum n (e - k) (fun α => F (fin_snoc α k)
                    * (if dec (k = γ (inr tt)) then mdelta α (fun i => γ (inl i)) else 0))).
    { apply msum_ext; intros; reflexivity. }
    destruct (dec (k = γ (inr tt))) as [ek | nk]; destruct (dec (γ (inr tt) = k)) as [ek' | nk'].
    + rewrite (IH (e - k)%nat (fun α => F (fin_snoc α k)) (fun i => γ (inl i))).
      * destruct (dec (mdeg (fun i => γ (inl i)) = e - k)%nat); [| reflexivity].
        apply hF. intros [i | []]; [reflexivity | exact ek].
      * intros α α' h. apply hF. intros i. apply fin_snoc_ext. exact h.
    + destruct (nk' ek^).
    + destruct (nk ek'^).
    + refine (_ @ msum_zero n (e - k)). apply msum_ext; intros; cring_paths.
Qed.

(** Substituting the coordinates: [a ∘ (x_1, …, x_n) = a]. *)

End Classical.
