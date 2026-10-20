(** The value of exact softmax policy gradient on a bandit eventually
    exceeds every sub-optimal reward, from any start and for any step
    [0 < η < 2]. Take [ρ] the least reward below [r(a⋆)] that the value
    never passes. Every reward below [ρ] is passed, so at a common time
    by a common margin, and the value stalls at or below [ρ]: absurd by
    BanditStall. So every sub-optimal reward is passed, at one time for
    all of them. Mei et al. obtain this from the asymptotic convergence
    of Agarwal et al.; BanditPotential's potential replaces it. No new
    definitions, so no examples.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, lemma 5 (page 4), whose proof cites the asymptotic
    convergence of Agarwal, Kakade, Lee and Mahajan (2021); the argument
    here differs; nothing copied.

    Contents:
    1. Every sub-optimal reward is passed

    Layer: MDP.
    Dependencies: BanditStall, BanditMonotone, BanditLists, BanditAscent, BanditSmooth,
    BanditSoftmax, SoftmaxPolicy, SoftmaxPartial, SoftmaxGradient,
    StochasticPolicy; Analysis Exp; Combinatorics ListSum; Reals Axioms,
    Ring, Order, Inequalities, Abs, AbsTriangle, MinMax; Numbers
    Linarith; Hierarchy Operations, Notations, Orders, Ring, OrderedRing,
    OrderedField, RangeSum; HoTT Basics, Types, Truncations, Spaces.List,
    Spaces.Nat, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.List.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField
  RangeSum.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.MDP Require Import StochasticPolicy SoftmaxPolicy SoftmaxPartial SoftmaxGradient
  BanditSoftmax BanditSmooth BanditAscent BanditLists BanditMonotone BanditStall.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Every sub-optimal reward is passed *)

Section Eventually.

  Context `{Funext} `{ExcludedMiddle} {B : Type} (l : list B) (ne : l <> nil) (r : B -> R)
    (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ 1)
    (η : R) (hη0 : 0 < η) (hη2 : η < 2)
    (astar : B) (ia : InList astar l) (hopt : forall b, InList b l -> r b ≤ r astar)
    (θ1 : B -> R).

  Local Notation th t := (bandit_iter l r η θ1 t).
  Local Notation V t := (bandit_value l r (th t)).
  Local Notation p t := (bandit_pi l (th t)).
  Local Notation g t := (bandit_grad l r (th t)).
  Local Notation G t := (list_sum (list_map (fun b => g t b * g t b) l)).
  Local Notation K := (INR (length l)).

  Local Notation value_mono_le := (BanditMonotone.value_mono_le l ne r hr0 hr1 η hη0 hη2 θ1).
  Local Notation G_nonneg := (BanditMonotone.G_nonneg l r η θ1).
  Local Notation coef_pos := (BanditMonotone.coef_pos η hη0 hη2).
  Local Notation grad_sum := (BanditMonotone.grad_sum l ne r hr0 hr1 η hη0 hη2 θ1).


  (** Take [ρ] the least reward below [r(a⋆)] that the value never
      passes: every reward below [ρ] is passed, by a margin from a common
      time, and the stall at [ρ] is absurd. *)
  Theorem bandit_value_passes (b : B) (ib : InList b l) (hb : r b < r astar)
    : merely {t : nat & r b < V t}.
  Proof.
    destruct (LEM (merely {t : nat & r b < V t}) _) as [y | n]; [exact y |].
    apply Empty_rec.
    pose (P := fun a => ((r a < r astar) * (forall t, V t ≤ r a))%type).
    assert (dP : forall a, P a + (P a -> Empty)) by (intros a; exact (LEM (P a) _)).
    destruct (list_least l P dP r) as [none | [b0 [[ib0 [hb0 hV0]] mb0]]].
    - apply (none b ib). split; [exact hb |]. intros t.
      destruct (Rle_lt_dec (V t) (r b)) as [k | k]; [exact k |]. destruct (n (tr (t; k))).
    - assert (ex : forall a, InList a l -> merely {t : nat & r a < r b0 -> r a < V t}).
      { intros a i. destruct (Rle_lt_dec (r b0) (r a)) as [k | k].
        - exact (tr (O; fun q => Empty_rec (Rlt_not_le _ _ q k))).
        - destruct (LEM (merely {t : nat & r a < V t}) _) as [y | m].
          + strip_truncations. destruct y as [t q]. exact (tr (t; fun _ => q)).
          + apply Empty_rec.
            assert (pa : P a).
            { split; [exact (Rlt_trans _ _ _ k hb0) |]. intros t.
              destruct (Rle_lt_dec (V t) (r a)) as [q | q]; [exact q |]. destruct (m (tr (t; q))). }
            destruct (Rlt_not_le _ _ k (mb0 a i pa)). }
      pose proof (list_common_time l (fun a t => r a < r b0 -> r a < V t)
                    (fun a s t le h q => Rlt_le_trans _ _ _ (h q) (value_mono_le s t le)) ex) as ct.
      strip_truncations. destruct ct as [t0 h0].
      destruct (list_pos_lower l (fun a => match Rle_lt_dec (r b0) (r a) with
                                           | inl _ => 1 | inr _ => V t0 - r a end)) as [ε0 [hε0 hεb]].
      { intros a i. destruct (Rle_lt_dec (r b0) (r a)) as [k | k]; [exact Rlt_0_1 |].
        pose proof (h0 a i k). linarith. }
      refine (stall_absurd l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 (r b0) hb0 hV0 t0 (Rmin ε0 1)
                (Rmin_pos _ _ hε0 Rlt_0_1) (Rmin_r _ _) _).
      intros a i q. pose proof (hεb a i) as k. pose proof (Rmin_l ε0 1) as k'.
      destruct (Rle_lt_dec (r b0) (r a)) as [k'' | k'']; [destruct (Rlt_not_le _ _ q k'') |].
      linarith.
  Qed.

  (** At one time the value has passed every sub-optimal reward. *)
  Corollary bandit_value_passes_all
    : merely {t : nat & forall b, InList b l -> r b < r astar -> r b < V t}.
  Proof.
    refine (list_common_time l (fun b t => r b < r astar -> r b < V t)
              (fun b s t le h q => Rlt_le_trans _ _ _ (h q) (value_mono_le s t le)) _).
    intros b i. destruct (Rle_lt_dec (r astar) (r b)) as [k | k].
    - exact (tr (O; fun q => Empty_rec (Rlt_not_le _ _ q k))).
    - pose proof (bandit_value_passes b i k) as m. strip_truncations. destruct m as [t q].
      exact (tr (t; fun _ => q)).
  Qed.

End Eventually.
