(** Optimal policies. Contraction coinduction: for a monotone
    contraction [F] on real functions over a finite type, in
    Topology/SupMetric's metric, a function below its image is below
    the fixed point of [F], and a function above its image is above it;
    the iterates of [F] from it are monotone and tend to the fixed
    point. Applied to the optimal Bellman operator, whose fixed point is
    the optimal value: the long-term value of every decision rule is at
    most the optimal value. A decision rule is greedy for a value
    function when it picks, at each state, an action of largest value
    against it; one merely exists, by finite choice over the states. A
    rule greedy for the optimal value has the optimal value as its
    long-term value, so an optimal decision rule merely exists. Example:
    in a process with one action at each state every rule is greedy.

    Re-proved from FormalML CertRL/mdp ([monotone_le_preserv],
    [monotone_ge_preserv], [contraction_coinduction_Rfct_le],
    [contraction_coinduction_Rfct_ge], [ltv_Rfct_le_fixpt], [greedy],
    [greedy_argmax_is_max], [exists_fixpt_policy]; lines 992-1084 and
    1453-1516; Koundinya Vajjha, Avraham Shinnar, Barry Trager, Vasily
    Pestun, Nathan Fulton; IBM's FormalML project).
    Changes: coinduction through Topology/Contraction's
    [banach_iter_lim] and an ε-argument at each point, rather than the
    closedness of order intervals in Coquelicot's uniform space; the
    greedy rule is a predicate [IsGreedy] with merely a witness, by the
    kernel's finite choice, since an argmax is not unique and there is
    no chosen list of actions to take the first from.

    Contents:
    1. Contraction coinduction
    2. Every value below the optimal value
    3. Greedy rules are optimal
    4. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module CertRL/mdp (`monotone_le_preserv`,
    `monotone_ge_preserv`, `contraction_coinduction_Rfct_le`,
    `contraction_coinduction_Rfct_ge`, `ltv_Rfct_le_fixpt`, `greedy`,
    `greedy_argmax_is_max`, `exists_fixpt_policy`, lines 992-1084 and
    1453-1516 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 1737
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import FiniteArgmax.
From Quince.Topology Require Import MetricLimit Contraction SupMetric.
From Quince.MDP Require Import Pmf Mdp BellmanPolicy BellmanOptimal.
Local Open Scope hierarchy_scope.

(** * 1. Contraction coinduction *)

Section Coinduction.

  (** The iterates from [W] tend to [V] at each point. *)
  Lemma iter_near_fixed `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H0 : Finite X} (F : (X -> R) -> X -> R) (k : R)
      `{IsContraction0 : !IsContraction sup_dist k F} (V : X -> R) (fV : F V = V)
      (W : X -> R) (x : X) (e : R) (p : 0 < e)
    : merely {n : nat & Rdist (V x) (nat_iter n F W x) < e}.
  Proof.
    pose proof (banach_iter_lim sup_dist k F W) as l.
    rewrite (fixed_point_unique sup_dist k F _ V
               (banach_fixed_point sup_dist k F (tr W)).2 fV) in l.
    refine (Trunc_functor (-1) _ (fst (is_lim_sequence_metric_iff sup_dist _ _) l e p)).
    intros [N h]. exact (N; Rle_lt_trans _ _ _ (coord_le_sup_dist _ _ x) (h N (leq_refl N))).
  Qed.

  Theorem contraction_coinduction_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H0 : Finite X} (F : (X -> R) -> X -> R) (k : R)
      `{IsContraction0 : !IsContraction sup_dist k F}
      (mono : forall W W', (forall x, W x ≤ W' x) -> forall x, F W x ≤ F W' x) (V : X -> R)
      (fV : F V = V) (W : X -> R) (h : forall x, W x ≤ F W x) (x : X)
    : W x ≤ V x.
  Proof.
    assert (up : forall n x, W x ≤ nat_iter n F W x).
    { assert (step : forall n x, nat_iter n F W x ≤ nat_iter (S n) F W x).
      { intros n. induction n as [| n IH]; [exact h |]. exact (mono _ _ IH). }
      intros n. induction n as [| n IH]; intros y; [exact (Rle_refl _) |].
      exact (Rle_trans _ _ _ (IH y) (step n y)). }
    destruct (Rle_lt_dec (W x) (V x)) as [l | l]; [exact l |].
    assert (p : 0 < (W x - V x) / 2) by linarith.
    refine (Trunc_rec (fun q => _) (iter_near_fixed F k V fV W x _ p)). destruct q as [n q].
    pose proof (up n x). pose proof (Rle_abs (nat_iter n F W x - V x)).
    unfold Rdist in q. rewrite Rabs_minus_sym in q. linarith.
  Qed.

  Theorem contraction_coinduction_ge `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H0 : Finite X} (F : (X -> R) -> X -> R) (k : R)
      `{IsContraction0 : !IsContraction sup_dist k F}
      (mono : forall W W', (forall x, W x ≤ W' x) -> forall x, F W x ≤ F W' x) (V : X -> R)
      (fV : F V = V) (W : X -> R) (h : forall x, F W x ≤ W x) (x : X)
    : V x ≤ W x.
  Proof.
    assert (down : forall n x, nat_iter n F W x ≤ W x).
    { assert (step : forall n x, nat_iter (S n) F W x ≤ nat_iter n F W x).
      { intros n. induction n as [| n IH]; [exact h |]. exact (mono _ _ IH). }
      intros n. induction n as [| n IH]; intros y; [exact (Rle_refl _) |].
      exact (Rle_trans _ _ _ (step n y) (IH y)). }
    destruct (Rle_lt_dec (V x) (W x)) as [l | l]; [exact l |].
    assert (p : 0 < (V x - W x) / 2) by linarith.
    refine (Trunc_rec (fun q => _) (iter_near_fixed F k V fV W x _ p)). destruct q as [n q].
    pose proof (down n x). pose proof (Rle_abs (V x - nat_iter n F W x)).
    unfold Rdist in q. linarith.
  Qed.

End Coinduction.

Section OptimalPolicy.

  Context {X : Type} `{Finite X} {A : X -> Type} `{forall s, Finite (A s)}
    (inh : forall s, merely (A s)) (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1).

  Local Notation ltv σ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation V := (opt_value inh t reward γ hγ0 hγ1).
  Local Notation Fmax := (bellman_max_op inh t reward γ).

  Local Instance iscontraction_fmax `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsContraction sup_dist γ Fmax
    := iscontraction_bellman_max_op inh t reward γ hγ0 hγ1.

  (** * 2. Every value below the optimal value *)

  Theorem ltv_le_opt_value `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) (s : X) : ltv σ s ≤ V s.
  Proof.
    refine (contraction_coinduction_le Fmax γ
              (bellman_max_op_mono inh t reward γ hγ0) V
              (opt_value_fixed inh t reward γ hγ0 hγ1) (ltv σ) _ s).
    intros x. refine (transport (fun w => w ≤ _) (ltv_bellman t reward γ hγ0 hγ1 σ x) _).
    exact (bellman_op_le_max inh t reward γ σ _ x).
  Qed.

  (** * 3. Greedy rules are optimal *)

  Definition IsGreedy (W : X -> R) (σ : DecRule) : Type
    := forall s, IsArgmax (act_value t reward γ W s) (σ s).

  Lemma greedy_merely `{lem : ExcludedMiddle} `{ua : Univalence}
      (W : X -> R) : merely {σ : DecRule & IsGreedy W σ}.
  Proof.
    refine (Trunc_functor (-1) _
              (finite_choice _ (fun _ => tt)
                 (fun s => argmax_merely (act_value t reward γ W s) (inh s)))).
    intros f. exact (fun s => (f s).1; fun s => (f s).2).
  Qed.

  Theorem greedy_ltv `{lem : ExcludedMiddle} `{ua : Univalence}
      (σ : DecRule) (g : IsGreedy V σ) : ltv σ = V.
  Proof.
    symmetry. apply (bellman_fixed_unique t reward γ hγ0 hγ1 σ).
    apply path_forall. intros s.
    refine (_ @ ap10 (opt_value_fixed inh t reward γ hγ0 hγ1) s).
    exact (amax_at _ (inh s) (σ s) (g s))^.
  Qed.

  Theorem optimal_rule_merely `{lem : ExcludedMiddle} `{ua : Univalence}
    : merely {σ : DecRule & ((ltv σ = V) * (forall τ s, ltv τ s ≤ ltv σ s))%type}.
  Proof.
    refine (Trunc_functor (-1) _ (greedy_merely V)). intros [σ g].
    refine (σ; (greedy_ltv σ g, fun τ s => _)).
    rewrite (greedy_ltv σ g). exact (ltv_le_opt_value τ s).
  Qed.

End OptimalPolicy.

(** * 4. Examples *)

Example isgreedy_one_action `{ua : Univalence} (r γ : R) (W : Unit -> R)
  : IsGreedy (A := fun _ : Unit => Unit) (fun _ _ => pmf_ret tt) (fun _ _ _ => r) γ W
      (fun _ => tt).
Proof. intros [] []. exact (Rle_refl _). Qed.
