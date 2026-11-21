(** Finite-horizon optimality by backward induction. In a Markov
    decision process with finitely many states, finitely many and merely
    at least one action at each state, and discount [γ ≥ 0], there are
    finitely many decision rules and merely at least one, so finitely
    many lists of [n] rules. Backward induction computes the optimal
    [n]-step value from a distribution [p]: nothing for no steps, and
    for [n + 1] steps the maximum over the first rule of its expected
    reward plus [γ] times the optimal [n]-step value from the next
    distribution. It bounds the value of every list of [n] rules and is
    the value of one, which merely exists; so it is the maximum over the
    lists, and that maximum satisfies the recursion. Example: with one
    state and one action paid [r], one step is worth [r].

    Re-proved from FormalML CertRL/finite_time ([all_lists_upto],
    [all_lists_upto_total], [all_lists_upto_prod],
    [Rmax_list_prod_equivlist_split], [Rmax_list_dec_rule_split],
    [max_ltv_fin], [max_ltv_corec]; lines 21-192 and 292-406; Koundinya
    Vajjha, Avraham Shinnar, Barry Trager, Vasily Pestun, Nathan Fulton;
    IBM's FormalML project).
    Changes: the lists of [n] rules are the iterated product [rules n],
    finite by HoTT's [finite_prod] and [finite_forall], rather than an
    enumerated list of lists; the maximum over them is
    Analysis/FiniteArgmax's [amax], so upstream's splitting of a maximum
    over a product of lists is replaced by the bound and its attainment
    for the recursively defined [opt_fin]; the optimal list merely
    exists. The theorems take [ExcludedMiddle].

    Contents:
    1. Lists of rules of a given length
    2. Backward induction
    3. The maximum over lists of rules
    4. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module CertRL/finite_time (`all_lists_upto`,
    `all_lists_upto_total`, `all_lists_upto_prod`,
    `Rmax_list_prod_equivlist_split`, `Rmax_list_dec_rule_split`,
    `max_ltv_fin`, `max_ltv_corec`, lines 21-192 and 292-406 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 406 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Analysis Require Import FiniteArgmax.
From Quince.MDP Require Import Pmf PmfExpectation Mdp FiniteHorizon.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section BackwardInduction.

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ).

  Local Notation step_reward := (step_reward t reward).
  Local Notation step := (step t).
  Local Notation ltv_fin := (ltv_fin t reward γ).

  (** * 1. Lists of rules of a given length *)

  Fixpoint rules (n : nat) : Type :=
    match n with
    | O => Unit
    | S n' => DecRule (A := A) * rules n'
    end.

  Fixpoint rules_list {n : nat} : rules n -> list (DecRule (A := A)) :=
    match n with
    | O => fun _ => nil
    | S n' => fun r => fst r :: rules_list (snd r)
    end.

  Fixpoint finite_rules `{Funext} (n : nat) : Finite (rules n) :=
    match n with
    | O => finite_unit
    | S n' => @finite_prod _ _ _ (finite_rules n')
    end.
  Existing Instance finite_rules.

  Lemma rule_merely : merely (DecRule (A := A)).
  Proof. exact (finite_choice _ (fun _ => tt) inh). Qed.

  Lemma rules_merely (n : nat) : merely (rules n).
  Proof.
    induction n as [| n IH]; [exact (tr tt) |].
    strip_truncations. pose proof rule_merely as r. strip_truncations. exact (tr (r, IH)).
  Qed.

  (** * 2. Backward induction *)

  Definition first_value `{ua : Univalence} (V : Pmf X -> R) (p : Pmf X) (ρ : DecRule) : R
    := pmf_expect p (step_reward ρ) + γ * V (step ρ p).

  Fixpoint opt_fin `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (p : Pmf X) : R :=
    match n with
    | O => 0
    | S n' => amax (first_value (opt_fin n') p) rule_merely
    end.

  Theorem ltv_fin_le_opt_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (Π : rules n) (p : Pmf X)
    : ltv_fin p (rules_list Π) ≤ opt_fin n p.
  Proof.
    revert p. induction n as [| n IH]; intros p; [exact (Rle_refl _) |].
    destruct Π as [ρ Π]. rewrite ltv_fin_cons.
    refine (Rle_trans _ _ _ _ (amax_ge _ rule_merely ρ)). unfold first_value.
    apply Rplus_le_compat_l. exact (Rmult_le_compat_l _ _ _ hγ0 (IH Π _)).
  Qed.

  Theorem opt_fin_attained `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (p : Pmf X)
    : merely {Π : rules n & ltv_fin p (rules_list Π) = opt_fin n p}.
  Proof.
    revert p. induction n as [| n IH]; intros p; [exact (tr (tt; idpath)) |].
    pose proof (amax_attained (first_value (opt_fin n) p) rule_merely) as m.
    strip_truncations. destruct m as [ρ [_ e]].
    pose proof (IH (step ρ p)) as m. strip_truncations. destruct m as [Π e'].
    refine (tr ((ρ, Π); _)). cbn [opt_fin]. rewrite e. unfold first_value.
    rewrite <- e'. reflexivity.
  Qed.

  (** * 3. The maximum over lists of rules *)

  Definition max_ltv_fin `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (p : Pmf X) : R
    := amax (fun Π : rules n => ltv_fin p (rules_list Π)) (rules_merely n).

  Theorem max_ltv_fin_opt `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (p : Pmf X) : max_ltv_fin n p = opt_fin n p.
  Proof.
    apply Rle_antisym.
    - apply amax_le. intros Π. exact (ltv_fin_le_opt_fin n Π p).
    - pose proof (opt_fin_attained n p) as m. strip_truncations. destruct m as [Π e].
      rewrite <- e. exact (amax_ge _ (rules_merely n) Π).
  Qed.

  Theorem max_ltv_corec `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (p : Pmf X)
    : max_ltv_fin (S n) p = amax (first_value (max_ltv_fin n) p) rule_merely.
  Proof.
    rewrite max_ltv_fin_opt. cbn [opt_fin]. apply amax_ext. intros ρ.
    unfold first_value. rewrite max_ltv_fin_opt. reflexivity.
  Qed.

  Theorem optimal_rules_merely `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (p : Pmf X)
    : merely {Π : rules n & forall Π' : rules n,
                 ltv_fin p (rules_list Π') ≤ ltv_fin p (rules_list Π)}.
  Proof.
    pose proof (opt_fin_attained n p) as m. strip_truncations. destruct m as [Π e].
    refine (tr (Π; fun Π' => _)). rewrite e. exact (ltv_fin_le_opt_fin n Π' p).
  Qed.

End BackwardInduction.

(** * 4. Examples *)

Example rules_list_two `{Funext} {X : Type} {A : X -> Type} (ρ σ : DecRule (A := A))
  : rules_list (n := 2) (ρ, (σ, tt)) = ρ :: σ :: nil.
Proof. reflexivity. Qed.

(** One state, one action paid [r]: one step is worth [r]. *)
Example opt_fin_one `{lem : ExcludedMiddle} `{ua : Univalence} (r γ : R)
  : opt_fin (A := fun _ : Unit => Unit) (fun _ => tr tt) (fun _ _ => pmf_ret tt)
      (fun _ _ _ => r) γ 1 (pmf_ret tt)
    = r.
Proof.
  cbn [opt_fin].
  assert (g : IsArgmax (first_value (fun _ _ => pmf_ret tt) (fun _ _ _ => r) γ (fun _ => 0)
                          (pmf_ret tt)) (fun _ => tt)).
  { intros ρ. assert (e : ρ = fun _ => tt) by (apply path_forall; intros []; destruct (ρ tt);
                                               reflexivity).
    rewrite e. exact (Rle_refl _). }
  rewrite (amax_at _ _ _ g). unfold first_value. rewrite pmf_expect_ret.
  unfold step_reward. rewrite pmf_expect_ret. cring_paths.
Qed.

Example max_ltv_fin_one `{lem : ExcludedMiddle} `{ua : Univalence} (r γ : R) (hγ0 : 0 ≤ γ)
  : max_ltv_fin (A := fun _ : Unit => Unit) (fun _ => tr tt) (fun _ _ => pmf_ret tt)
      (fun _ _ _ => r) γ 1 (pmf_ret tt)
    = r.
Proof. rewrite max_ltv_fin_opt; [exact (opt_fin_one r γ) | exact hγ0]. Qed.
