(** Tietze's extension theorem, bounded case (Badzioch's Theorem 11.1).
    In a normal space [X] with a closed subset [A], a continuous
    [f : A -> [-1, 1]] extends to a continuous [F : X -> [-1, 1]]
    ([tietze_bounded]).

    The partial sums [S n] are continuous on [X], within
    [b n = (2/3)^n] of [f] on [A] and bounded by [1 - b n]
    ([tietze_inv]); [S (n + 1)] adds to [S n] the step of TietzeStep for
    [f - S n] and [c = b n], which moves it by at most [b n / 3]. The
    sums are chosen one after another, by dependent choice on
    [nat * (X -> R)]. They telescope ([tietze_tele]), so at each point
    they are Cauchy and have a limit [F x] within [b n] of [S n]
    ([tietze_lim_near]): the convergence is uniform, [F] is continuous
    (RealSpace's [continuous_uniform_lim]), equal to [f] on [A] and
    bounded by [1]. Badzioch normalises to [[0, 1]] and sums the steps
    as a series; here the partial sums are the sequence. The range is
    [[-1, 1]] only, where Badzioch's 11.1 takes any [[a, b]]. The
    theorem takes [PropResizing], [Univalence] and [ExcludedMiddle],
    and dependent choice on [nat * dyadic_stage X] for Urysohn's lemma
    besides the one on [nat * (X -> R)].

    Original, following Badzioch, MTH 427/527 Introduction to Topology I
    (lecture notes, University at Buffalo, dated 2018-08-07): Theorem
    11.1 (p. 71) and its proof (p. 73).

    Contents:
    1. Triangle inequalities
    2. Limits of telescoping sequences
    3. The partial sums
    4. Tietze's theorem, bounded case

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations DependentChoice CRingTactic.
From Quince.Reals Require Import Axioms Derived Abs AbsTriangle Dist Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import PowLimit CauchyComplete.
From Quince.Topology Require Import Space Compact ContinuousMap RealMetric Normal
  UrysohnStages RealSpace Subspace TietzeStep.

Local Open Scope hierarchy_scope.

(** * 1. Triangle inequalities *)

Lemma Rabs_sym `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R) : Rabs (a - b) = Rabs (b - a).
Proof.
  assert (e : a - b = - (b - a)) by cring_paths. rewrite e. exact (Rabs_Ropp _).
Qed.

Lemma Rabs_sub_triang `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b c : R) : Rabs (a - b) ≤ Rabs (a - c) + Rabs (c - b).
Proof.
  assert (e : a - b = (a - c) + (c - b)) by cring_paths. rewrite e. exact (Rabs_triang _ _).
Qed.

(** The bound [(2/3)^n] *)

(** [(2/3)^n]. *)
Definition tietze_bound `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : R := pow (2 / 3) n.

Example tietze_bound_two `{lem : ExcludedMiddle} `{ua : Univalence}
    : tietze_bound 2 = 2 / 3 * (2 / 3 * 1) := idpath.

Lemma tietze_bound_pos `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : 0 < tietze_bound n.
Proof. apply pow_lt. linarith. Qed.

(** [(2/3)^n] falls below every positive real. *)
Lemma tietze_bound_small `{lem : ExcludedMiddle} `{ua : Univalence}
    (e : R) (he : 0 < e) : merely {n : nat & tietze_bound n < e}.
Proof.
  assert (p : 0 < 2 / 3) by linarith. assert (q : 2 / 3 < 1) by linarith.
  pose proof (pow_lt_1_zero_pos _ p q e he) as h. strip_truncations. destruct h as [N h].
  refine (tr (N; _)). pose proof (h N (leq_refl _)) as l. unfold Rdist in l.
  pose proof (Rle_abs (pow (2 / 3) N - 0)). unfold tietze_bound. linarith.
Qed.

(** * 2. Limits of telescoping sequences *)

Section TietzeLimit.

  Context {X : Type} `{IsTopology X} (u : nat -> X -> R).

  #[local] Existing Instance open_R.

  Lemma tietze_tele `{lem : ExcludedMiddle} `{ua : Univalence}
      (step : forall n x, Rabs (u (S n) x - u n x) ≤ tietze_bound n / 3)
      (n m : nat) (l : (n <= m)%nat) (x : X)
    : Rabs (u m x - u n x) ≤ tietze_bound n - tietze_bound m.
  Proof.
    induction l as [| m l IH].
    - assert (e : u n x - u n x = 0) by cring_paths. rewrite e, Rabs_R0. linarith.
    - pose proof (Rabs_sub_triang (u (S m) x) (u n x) (u m x)). pose proof (step m x).
      change (tietze_bound (S m)) with (2 / 3 * tietze_bound m). linarith.
  Qed.

  Lemma tietze_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      (step : forall n x, Rabs (u (S n) x - u n x) ≤ tietze_bound n / 3)
      (x : X) : Cauchy_crit (fun n => u n x).
  Proof.
    intros e he. assert (p : 0 < e / 2) by linarith.
    pose proof (tietze_bound_small _ p) as h. strip_truncations. destruct h as [N hN].
    refine (tr (N; fun n m ln lm => _)). unfold Rdist.
    pose proof (Rabs_sub_triang (u n x) (u m x) (u N x)) as t.
    rewrite (Rabs_sym (u N x) (u m x)) in t.
    pose proof (tietze_tele step N n ln x). pose proof (tietze_tele step N m lm x).
    pose proof (tietze_bound_pos n). pose proof (tietze_bound_pos m). linarith.
  Qed.

  Definition tietze_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (step : forall n x, Rabs (u (S n) x - u n x) ≤ tietze_bound n / 3)
      (x : X) : R := (R_complete _ (tietze_cauchy step x)).1.

  (** The limit is within [(2/3)^n] of the [n]-th term. *)
  Lemma tietze_lim_near `{lem : ExcludedMiddle} `{ua : Univalence}
      (step : forall n x, Rabs (u (S n) x - u n x) ≤ tietze_bound n / 3)
      (n : nat) (x : X) : Rabs (tietze_lim step x - u n x) ≤ tietze_bound n.
  Proof.
    unfold tietze_lim. destruct (R_complete _ (tietze_cauchy step x)) as [L hL]. cbn [proj1].
    destruct (Rle_lt_dec (Rabs (L - u n x)) (tietze_bound n)) as [le | lt]; [exact le |].
    assert (p : 0 < Rabs (L - u n x) - tietze_bound n) by linarith.
    pose proof (hL _ p) as h. strip_truncations.
    destruct h as [N h]. pose proof (h (N + n)%nat (leq_add_r N n)) as l. unfold Rdist in l.
    pose proof (tietze_tele step n (N + n) (leq_add_l n N) x).
    pose proof (Rabs_sub_triang L (u n x) (u (N + n)%nat x)) as t.
    rewrite (Rabs_sym L (u (N + n)%nat x)) in t.
    pose proof (tietze_bound_pos (N + n)). linarith.
  Qed.

  Lemma continuous_tietze_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      (step : forall n x, Rabs (u (S n) x - u n x) ≤ tietze_bound n / 3)
      (cu : forall n, IsContinuous (u n)) : IsContinuous (tietze_lim step).
  Proof.
    apply (continuous_uniform_lim u cu). intros e he.
    pose proof (tietze_bound_small e he) as h. strip_truncations. destruct h as [n hn].
    refine (tr (n; fun x => _)). rewrite Rabs_sym. pose proof (tietze_lim_near step n x). linarith.
  Qed.

End TietzeLimit.

(** * 3. The partial sums *)

Section Tietze.

  #[local] Instance open_A
      {X : Type} {H0 : Open X} (A : X -> HProp) : Open {x : X & A x} := open_sub A.
  #[local] Instance istopology_A `{ua : Univalence}
      {X : Type} {H0 : Open X} `{H1 : !IsTopology X} (A : X -> HProp)
      : IsTopology {x : X & A x} := istopology_sub A.
  #[local] Existing Instance open_R.

  (** [s] is continuous, within [(2/3)^n] of [f] on [A], and bounded by [1 - (2/3)^n]. *)
  Definition tietze_inv `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H0 : Open X} (A : X -> HProp) (f : {x : X & A x} -> R)
      (n : nat) (s : X -> R) : Type
    := IsContinuous s * (forall p, Rabs (f p - s p.1) ≤ tietze_bound n)
       * (forall x, Rabs (s x) ≤ 1 - tietze_bound n).

  Global Instance ishprop_tietze_inv `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H0 : Open X} `{H1 : !IsTopology X} (A : X -> HProp) (f : {x : X & A x} -> R)
      (n : nat) (s : X -> R) : IsHProp (tietze_inv A f n s).
  Proof. unfold tietze_inv. exact _. Qed.

  (** Step [n] keeps the invariant and moves by at most [(2/3)^n / 3]. *)
  Definition tietze_rel `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H0 : Open X} `{H1 : !IsTopology X} (A : X -> HProp) (f : {x : X & A x} -> R)
      (n : nat) (s s1 : X -> R) : HProp
    := Build_HProp (tietze_inv A f n s
                    -> (tietze_inv A f) (S n) s1 * forall x, Rabs (s1 x - s x) ≤ tietze_bound n / 3).

  Lemma tietze_inv_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H0 : Open X} `{H1 : !IsTopology X} (A : X -> HProp) (f : {x : X & A x} -> R)
      (cf : IsContinuous f) (hf : forall p, Rabs (f p) ≤ 1)
    : tietze_inv A f 0 (fun _ => 0).
  Proof.
    refine ((continuous_space_const 0, fun p => _), fun x => _); cbn.
    - assert (e : f p - 0 = f p) by cring_paths. rewrite e. exact (hf p).
    - rewrite Rabs_R0. unfold tietze_bound. cbn. linarith.
  Qed.

  (** The next partial sum adds the step of [f - s] with bound [(2/3)^n]. *)
  Lemma tietze_next `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {X : Type} {H0 : Open X} `{H1 : !IsTopology X} (A : X -> HProp)
      (cA : closed A) (f : {x : X & A x} -> R) (cf : IsContinuous f) `{IsNormal0 : !IsNormal X}
      `{H2 : !HasDependentChoice (nat * dyadic_stage X)}
      (n : nat) (s : X -> R) (hs : tietze_inv A f n s)
    : merely {s1 : X -> R & (tietze_rel A f) n s s1}.
  Proof.
    destruct hs as [[cs fs] bs].
    pose proof (tietze_step A cA (fun p => f p - s p.1)
                  (continuous_space_minus f _ cf (continuous_restrict A s))
                  _ (tietze_bound_pos n) fs) as h.
    strip_truncations. destruct h as [h [[ch bh] gh]].
    pose (s1 := (fun x => s x + h x) : X -> R).
    refine (tr (s1; fun _ => ((continuous_space_plus s h cs ch, fun p => _), fun x => _,
                              fun x => _))); unfold s1.
    - change (tietze_bound (S n)) with (2 / 3 * tietze_bound n).
      assert (e : f p - (s p.1 + h p.1) = f p - s p.1 - h p.1) by cring_paths. rewrite e.
      pose proof (gh p) as l. cbn in l. linarith.
    - change (tietze_bound (S n)) with (2 / 3 * tietze_bound n).
      pose proof (Rabs_triang (s x) (h x)). pose proof (bs x). pose proof (bh x). linarith.
    - assert (e : s x + h x - s x = h x) by cring_paths. rewrite e. exact (bh x).
  Qed.

  (** The limit of the partial sums is [f] on [A]: they are within [(2/3)^n] of both. *)
  Lemma tietze_lim_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H0 : Open X} (A : X -> HProp) (f : {x : X & A x} -> R) (u : nat -> X -> R)
    (step : forall n x, Rabs (u (S n) x - u n x) ≤ tietze_bound n / 3)
    (iu : forall n, (tietze_inv A f) n (u n)) (p : {x : X & A x})
    : tietze_lim u step p.1 = f p.
  Proof.
    assert (b : forall n, Rabs (f p - tietze_lim u step p.1) ≤ 2 * tietze_bound n).
    { intros n. pose proof (Rabs_sub_triang (f p) (tietze_lim u step p.1) (u n p.1)) as t.
      rewrite (Rabs_sym (u n p.1)) in t. pose proof (snd (fst (iu n)) p).
      pose proof (tietze_lim_near u step n p.1). linarith. }
    destruct (Rle_lt_dec (Rabs (f p - tietze_lim u step p.1)) 0) as [z | pz].
    - pose proof (Rabs_eq_0 _ (Rle_antisym _ _ z (Rabs_pos _))). linarith.
    - assert (q : 0 < Rabs (f p - tietze_lim u step p.1) / 2) by linarith.
      pose proof (tietze_bound_small _ q) as h. strip_truncations. destruct h as [n hn].
      pose proof (b n). linarith.
  Qed.

  (** * 4. Tietze's theorem, bounded case *)

  (** Badzioch's Theorem 11.1, for [[-1, 1]]. *)
  Theorem tietze_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {X : Type} {H0 : Open X} `{H1 : !IsTopology X} (A : X -> HProp)
      (cA : closed A) (f : {x : X & A x} -> R) (cf : IsContinuous f) `{IsNormal0 : !IsNormal X}
      `{H2 : !HasDependentChoice (nat * dyadic_stage X)} `{HasDependentChoice (nat * (X -> R))}
    (hf : forall p, Rabs (f p) ≤ 1)
    : merely {F : X -> R & IsContinuous F * (forall x, Rabs (F x) ≤ 1)
                           * (forall p, F p.1 = f p)}%type.
  Proof.
    assert (ent : forall n s, merely {s1 : X -> R & (tietze_rel A f) n s s1}).
    { intros n s. destruct (LEM (tietze_inv A f n s) _) as [i | ni].
      - exact (tietze_next A cA f cf n s i).
      - exact (tr (s; fun i => Empty_rec (ni i))). }
    pose proof (dependent_choice_staged (tietze_rel A f) ent (fun _ => 0)) as h. strip_truncations.
    destruct h as [u [u0 hu]].
    assert (iu : forall n, (tietze_inv A f) n (u n)).
    { intros n. induction n as [| n IH].
      - rewrite u0. exact (tietze_inv_zero A f cf hf).
      - exact (fst (hu n IH)). }
    pose (step := fun n => snd (hu n (iu n))).
    refine (tr (tietze_lim u step; ((continuous_tietze_lim u step (fun n => fst (fst (iu n))),
                                    fun x => _), fun p => _))).
    - pose proof (tietze_lim_near u step 0 x) as l. rewrite u0 in l.
      assert (e : tietze_lim u step x - 0 = tietze_lim u step x) by cring_paths.
      rewrite e in l. exact l.
    - exact (tietze_lim_eq A f u step iu p).
  Qed.

End Tietze.
