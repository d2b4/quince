(** The class of MDPs of Azar, Munos and Kappen's lower bound. Start
    states [s : S] offer the actions [Ac]; the pair [z = (s, a)] moves
    to its own rewarding state [stay z], which pays [1] at every step,
    stays with probability [p z] and otherwise falls into its own
    absorbing state [sink z], which pays nothing. The rewarding and
    absorbing states have one action. The optimal value is [1/(1 - γp z)]
    at [stay z], [0] at [sink z] and the best of [γ/(1 - γp(s, a))] at
    [s], since that function is a fixed point of the optimal Bellman
    operator; so the optimal Q-function is [γ/(1 - γp z)] at every pair
    of a start state. A draw from [stay z] is a Bernoulli draw: it
    stays with probability [p z]. Example: the two-point mass function
    gives [b] the weight [q].

    Original; nothing copied. The class is figure 1 of Azar, Munos and
    Kappen (2013), "Minimax PAC bounds on the sample complexity of
    reinforcement learning with a generative model", authors'
    manuscript hal-00831875v1, section 4.2, pp. 18-19, with the closed
    form of [Q*] on p. 19.

    Contents:
    1. A two-point mass function
    2. The class of MDPs
    3. The optimal value and Q-function
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations List CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import FiniteArgmax.
From Quince.MDP Require Import Pmf PmfExpectation BellmanOptimal QValues.
Local Open Scope hierarchy_scope.

(** * 1. A two-point mass function *)

(** The mass function giving [b] the weight [q] and [c] the rest. *)
Definition pmf_two `{lem : ExcludedMiddle} `{ua : Univalence}
    {B : Type} (q : R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b c : B) : Pmf B.
Proof.
  refine (Build_Pmf [(q, b), (1 - q, c)] (hq0, (_, tt)) _).
  - change (0 ≤ 1 - q). linarith.
  - cbn. cring_paths.
Defined. (* data: its outcomes are computed with *)

Lemma pmf_two_expect `{lem : ExcludedMiddle} `{ua : Univalence}
    {B : Type} (q : R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b c : B) (f : B -> R)
  : pmf_expect (pmf_two q hq0 hq1 b c) f = q * f b + (1 - q) * f c.
Proof. cbn. cring_paths. Qed.

(** * 2. The class of MDPs *)

Section HardChain.

  Context {S Ac : Type} `{Finite S} `{Finite Ac} (inhA : merely Ac)
    (p : S * Ac -> R) (hp0 : forall z, 0 ≤ p z) (hp1 : forall z, p z ≤ 1).

  (** The start states, then the rewarding and the absorbing state of
      each pair. *)
  Definition hc_state : Type := S + (S * Ac) + (S * Ac).

  Definition hc_start (s : S) : hc_state := inl (inl s).
  Definition hc_stay (z : S * Ac) : hc_state := inl (inr z).
  Definition hc_sink (z : S * Ac) : hc_state := inr z.

  Definition hc_action (x : hc_state) : Type :=
    match x with
    | inl (inl _) => Ac
    | _ => Unit
    end.

  Global Instance finite_hc_action (x : hc_state) : Finite (hc_action x).
  Proof. destruct x as [[s | z] | z]; exact _. Defined. (* data: an instance *)

  Definition hc_inh (x : hc_state) : merely (hc_action x) :=
    match x return merely (hc_action x) with
    | inl (inl _) => inhA
    | _ => tr tt
    end.

  Definition hc_trans `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : hc_state) : hc_action x -> Pmf hc_state :=
    match x return hc_action x -> Pmf hc_state with
    | inl (inl s) => fun a => pmf_ret (hc_stay (s, a))
    | inl (inr z) => fun _ => pmf_two (p z) (hp0 z) (hp1 z) (hc_stay z) (hc_sink z)
    | inr z => fun _ => pmf_ret (hc_sink z)
    end.

  (** A step from a rewarding state pays [1]; every other step pays nothing. *)
  Definition hc_reward (x : hc_state) (a : hc_action x) (x' : hc_state) : R :=
    match x with
    | inl (inr _) => 1
    | _ => 0
    end.

  (** A draw from [stay z] stays with probability [p z]. *)
  Lemma hc_stay_draw `{lem : ExcludedMiddle} `{ua : Univalence} (z : S * Ac)
    : pmf_expect (hc_trans (hc_stay z) tt)
        (fun x => match x with inl (inr _) => 1 | _ => 0 end) = p z.
  Proof. cbn. cring_paths. Qed.

  (** * 3. The optimal value and Q-function *)

  Context `{Funext} (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Local Notation V := (opt_value hc_inh hc_trans hc_reward γ hγ0 hγ1).

  Lemma hc_denom_pos `{lem : ExcludedMiddle} `{ua : Univalence} (z : S * Ac) : 0 < 1 - γ * p z.
  Proof.
    pose proof (Rmult_le_compat_l _ _ _ hγ0 (hp1 z)). linarith.
  Qed.

  (** The candidate optimal value. *)
  Definition hc_value `{lem : ExcludedMiddle} `{ua : Univalence} (x : hc_state) : R :=
    match x with
    | inl (inl s) => amax (fun a => γ / (1 - γ * p (s, a))) inhA
    | inl (inr z) => / (1 - γ * p z)
    | inr _ => 0
    end.

  Lemma amax_unit `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : Unit -> R) : amax g (tr tt) = g tt.
  Proof. apply amax_at. intros []. exact (Rle_refl _). Qed.

  Theorem hc_value_fixed `{lem : ExcludedMiddle} `{ua : Univalence}
      : bellman_max_op hc_inh hc_trans hc_reward γ hc_value = hc_value.
  Proof.
    apply path_forall. intros [[s | z] | z]; unfold bellman_max_op, act_value.
    - apply amax_ext. intros a. cbn. cring_paths.
    - refine (amax_unit _ @ _). cbn.
      pose proof (hc_denom_pos z) as d.
      cfield_paths. repeat split; positivity.
    - refine (amax_unit _ @ _). cbn. cring_paths.
  Qed.

  Theorem hc_opt_value `{lem : ExcludedMiddle} `{ua : Univalence} : V = hc_value.
  Proof. exact (opt_value_unique _ _ _ _ _ _ _ hc_value_fixed)^. Qed.

  (** The optimal Q-function at a start state: [γ/(1 - γp(s, a))]. *)
  Theorem hc_opt_q `{lem : ExcludedMiddle} `{ua : Univalence} (s : S) (a : Ac)
    : opt_q hc_inh hc_trans hc_reward γ hγ0 hγ1 (hc_start s; a) = γ / (1 - γ * p (s, a)).
  Proof.
    rewrite opt_q_act_value, hc_opt_value. unfold act_value. cbn. cring_paths.
  Qed.

End HardChain.

(** * 4. Examples *)

Example pmf_two_outcomes `{lem : ExcludedMiddle} `{ua : Univalence}
    (q : R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
  : pmf_outcomes (pmf_two q hq0 hq1 true false) = [(q, true), (1 - q, false)]%list := idpath.

Example hc_reward_stay {S Ac : Type} (z : S * Ac) (x' : hc_state)
  : hc_reward (hc_stay z) tt x' = 1 := idpath.

Example hc_action_start {S Ac : Type} (s : S) : hc_action (Ac := Ac) (hc_start s) = Ac := idpath.

Example hc_value_sink `{lem : ExcludedMiddle} `{ua : Univalence}
    {S Ac : Type} `{Finite Ac} (inhA : merely Ac) (p : S * Ac -> R) (γ : R) (z : S * Ac)
  : hc_value inhA p γ (hc_sink z) = 0 := idpath.

Example hc_inh_stay {S Ac : Type} (inhA : merely Ac) (z : S * Ac)
  : hc_inh inhA (hc_stay z) = tr tt := idpath.
