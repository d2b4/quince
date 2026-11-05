(** A finite partition exists on a compact set of a Hausdorff [M] with a countable base
    ([exists_partition_on]), so for every compactly supported form ([exists_partition]). It comes
    from the sequence of [smooth_partition_of_unity], not the partition indexed by the cover: an
    entry is a chart with its bump, the list may repeat a chart, and those bumps below [N] that
    are [0] are dropped ([bump_list]). The cover by the sets where [ρₘ = 0] for [m ≥ N] is indexed
    by [nat], which keeps [IsCompact] at the universe Heine-Borel uses.

    Original, over [Differential/Partition] and [PartitionIntegral]. Michor, *Topics in
    Differential Geometry* (2008), author's PDF, Theorem 1.5 (p. 5), and 10.3 (p. 125).

    Contents:
    1. Sums that stop
    2. The bumps below [N]

    Layer: Differential.
    Dependencies: Chart, Atlas, ManifoldForm, SmoothForm, Orientation, BumpCover, Partition,
    LabelSum, ChartIntegral, CompactIntegrable, FormChart, ChartSum, PartitionIntegral; Measure SigmaAlgebra, Borel,
    MeasurableReal, IndicatorReal, Integrable, IntegralLinear, VecSigma, LebesgueVec; Topology
    Space, FilterLimit, Compact, Interior; Algebra FreeModule; Reals Axioms, Derived, Ring, Order;
    Hierarchy FinSets, Operations, Notations, Subsets, Projective, RangeSum, List; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Universes.TruncType, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Projective RangeSum List.
From Quince.Reals Require Import Axioms Derived Ring Order.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space FilterLimit Compact Interior.
From Quince.Measure Require Import SigmaAlgebra Borel MeasurableReal IndicatorReal Integrable
  IntegralLinear VecSigma LebesgueVec.
From Quince.Differential Require Import Chart Atlas ManifoldForm FormChart SmoothForm Orientation
  BumpCover Partition LabelSum ChartIntegral CompactIntegrable ChartSum PartitionIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Sums that stop *)

Lemma sum_range_tail_zero (f : nat -> R) (N0 N : nat) (hN : (N0 <= N)%nat)
  (h : forall m, (N0 <= m)%nat -> f m = 0) : sum_range f N = sum_range f N0.
Proof.
  induction hN as [| N hN IH].
  - reflexivity.
  - change (sum_range f N + f N = sum_range f N0). rewrite (h N hN), IH. ring_paths.
Qed.

Fixpoint nat_list_max {J : Type} (g : J -> nat) (l : list J) : nat
  := match l with
     | nil => 0%nat
     | cons j m => nat_max (g j) (nat_list_max g m)
     end.

Example nat_list_max_two : nat_list_max idmap (cons 1%nat (cons 2%nat nil)) = 2%nat := idpath.

Lemma leq_nat_list_max {J : Type} (g : J -> nat) (l : list J) (j : J) (ij : InList j l)
  : (g j <= nat_list_max g l)%nat.
Proof.
  induction l as [| a l IH].
  - destruct ij.
  - destruct ij as [p | ij].
    + destruct p. exact (leq_nat_max_l _ _).
    + exact (leq_trans (IH ij) (leq_nat_max_r _ _)).
Qed.

(** * 2. The bumps below [N] *)

Section Exists.

  Context `{ExcludedMiddle} `{PropResizing} `{Univalence} `{HasTrChoice 0 nat} {M : Type}
    `{IsTopology M} `{!IsHausdorff M} `{!IsSecondCountable M} {n : nat} {I : Type} `{IsHSet I}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}.

  Local Notation mult := (mform_mult psi Vc).
  Local Notation top := (chart_top Uc phi psi Vc).
  Local Notation cint := (chart_integral Uc phi psi Vc).
  Local Notation pint := (partition_integral Uc phi psi Vc).
  Local Notation IsPart := (IsPartitionOf Uc psi Vc).
  Local Notation IsCS := (IsCompactlySupported psi Vc).

  (** The bumps of a sequence below [N], dropping those that are [0]. *)
  Fixpoint bump_list (rho : nat -> M -> R)
    (hb : forall k, (forall z, rho k z = 0) + {j : I & IsBumpIn psi Vc (Uc j) (rho k)}) (N : nat)
    : list (I * (M -> R))
    := match N with
       | O => nil
       | S N => match hb N with
                | inl _ => bump_list rho hb N
                | inr b => cons (b.1, rho N) (bump_list rho hb N)
                end
       end.

  Example bump_list_zero : bump_list (fun _ _ => 0) (fun _ => inl (fun _ => idpath)) 2 = nil
    := idpath.

  Lemma bump_list_bump (rho : nat -> M -> R)
    (hb : forall k, (forall z, rho k z = 0) + {j : I & IsBumpIn psi Vc (Uc j) (rho k)}) (N : nat)
    (e : I * (M -> R)) (ie : InList e (bump_list rho hb N))
    : IsBumpIn psi Vc (Uc (fst e)) (snd e).
  Proof.
    induction N as [| N IH].
    - destruct ie.
    - change (InList e (match hb N with
                        | inl _ => bump_list rho hb N
                        | inr b => cons (b.1, rho N) (bump_list rho hb N)
                        end)) in ie.
      destruct (hb N) as [z | b].
      + exact (IH ie).
      + destruct ie as [p | ie].
        * destruct p. exact b.2.
        * exact (IH ie).
  Qed.

  Lemma bump_list_sum (rho : nat -> M -> R)
    (hb : forall k, (forall z, rho k z = 0) + {j : I & IsBumpIn psi Vc (Uc j) (rho k)}) (N : nat)
    (p : M) : sum_list (fun e => snd e p) (bump_list rho hb N) = sum_range (fun m => rho m p) N.
  Proof.
    induction N as [| N IH].
    - reflexivity.
    - change (sum_list (fun e => snd e p) (match hb N with
                        | inl _ => bump_list rho hb N
                        | inr b => cons (b.1, rho N) (bump_list rho hb N)
                        end) = sum_range (fun m => rho m p) N + rho N p).
      destruct (hb N) as [z | b].
      + rewrite IH, (z p). ring_paths.
      + change (rho N p + sum_list (fun e => snd e p) (bump_list rho hb N)
                = sum_range (fun m => rho m p) N + rho N p).
        rewrite IH. ring_paths.
  Qed.

  (** On a compact set, finitely many bumps in charts sum to [1]. *)
  Theorem exists_partition_on (K : M -> HProp) (cK : IsCompact K)
    : merely {t : list (I * (M -> R))
        & ((forall e, InList e t -> IsBumpIn psi Vc (Uc (fst e)) (snd e))
           * (forall p, K p -> sum_list (fun e => snd e p) t = 1))%type}.
  Proof.
    pose proof (smooth_partition_of_unity Uc phi psi Vc Uc
                  (fun i => chart_open_dom (IsChart := atlas_chart i)) atlas_cover) as c.
    strip_truncations. destruct c as [rho [[[_ _] hb] hr]].
    pose (Z := fun (N : nat) (y : M) => Build_HProp
                 ((forall m, (N <= m)%nat -> rho m y = 0)
                  * (sum_range (fun m => rho m y) N = 1))%type).
    assert (cov : covers (fun N => interior (Z N)) K).
    { intros x _. refine (Trunc_functor (-1) _ (hr x)). intros [O [N [[[oO ox] hz] h1]]].
      refine (N; neighborhood_interior _ _ (tr (O; (oO, ox, fun y oy => _)))).
      exact (fun m hm => hz m y oy hm, h1 y oy). }
    pose proof (cK nat (fun N => interior (Z N)) (fun N => open_interior (Z N)) cov) as f.
    strip_truncations. destruct f as [l hl].
    refine (tr (bump_list rho hb (nat_list_max idmap l); (bump_list_bump rho hb _, fun p kp => _))).
    rewrite bump_list_sum.
    pose proof (hl p kp) as q. strip_truncations. destruct q as [N [iN op]].
    destruct (interior_subset (Z N) p op) as [hz h1].
    exact (sum_range_tail_zero _ N _ (leq_nat_list_max idmap l N iN) hz @ h1).
  Qed.

  Lemma ispartitionof_on (K : M -> HProp) (t : list (I * (M -> R)))
    (hb : forall e, InList e t -> IsBumpIn psi Vc (Uc (fst e)) (snd e))
    (h1 : forall p, K p -> sum_list (fun e => snd e p) t = 1)
    (w : manifold_form psi Vc n) (hw : IsSupportedIn psi Vc w K)
    : IsPart w t.
  Proof.
    refine (hb, fun p v => _).
    destruct (LEM (K p) _) as [kp | nk].
    - rewrite (h1 p kp). ring_paths.
    - rewrite (hw p nk v). ring_paths.
  Qed.

  Theorem exists_partition (w : manifold_form psi Vc n) (hc : IsCS w)
    : merely {t : list (I * (M -> R)) & IsPart w t}.
  Proof.
    refine (Trunc_rec _ hc). intros [K [cK hK]].
    refine (Trunc_functor (-1) _ (exists_partition_on K cK)). intros [t [hb h1]].
    exact (t; ispartitionof_on K t hb h1 w hK).
  Qed.

End Exists.
