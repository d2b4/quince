(** The upcrossing states of a process, and its positive part above a
    level. Run the upcrossing automaton of Upcrossings along each path
    [k ↦ Y k x] of an adapted process. The state at time [n] depends on
    [Y 0, ..., Y n] only, so the set [upc_set n] of paths in an
    upcrossing at [n] lies in [F n]. On a measure with every set of
    finite measure, [Z = (Y - a)⁺] is a process when [Y] is, and a
    submartingale when [Y] is one, since on [A ∩ {Y n > a}] its
    increment is that of [Y] and elsewhere on [A] it starts at [0].

    Re-proved from FormalML ProbTheory/MartingaleConvergence
    ([upcrossing_times_is_stop], [upcrossing_bound_is_predictable]; the
    module names no author; IBM's FormalML project).
    Changes: the automaton of Upcrossings rather than the upcrossing
    times; [(Y - a)⁺] a submartingale by integrals over the sets of the
    filtration rather than by the conditional Jensen inequality.

    Contents:
    1. The upcrossing states are predictable
    2. The positive part above [a]

    Layer: Probability.

    Provenance: FormalML; module ProbTheory/MartingaleConvergence
    (`upcrossing_times_is_stop`, `upcrossing_bound_is_predictable`, lines
    61-80 and 169-240 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886;
    3763 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order MinMax Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear IndicatorReal DominatedConvergence IntegrableSets
  CondExpSets.
From Quince.Probability Require Import Filtration Martingale Upcrossings.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section UpcrossingStates.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
    (hfin : forall U, mu U <> infty) (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F} (a b : R)
    (Y : nat -> X -> R).

  (** * 1. The upcrossing states are predictable *)

  Definition upc_set `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : X -> HProp
    := fun x => Build_HProp (upc_in a b (fun k => Y k x) n = true).

  Example upc_set_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) (h : Y O x ≤ a) : upc_set O x := upc_in_zero a b _ h.

  Lemma upc_set_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
      (mY : IsAdapted F Y) (n : nat) : F n (upc_set n).
  Proof.
    induction n as [| n IH].
    - refine (measurable_ext (H := F O) (preimage (Y O) (ray_le a)) _ _ _
                (@measurable_real_le X (F O) (Y O) _ _ (mY O) a)).
      + intros x l. change (Y O x ≤ a) in l. exact (upc_in_zero a b _ l).
      + intros x e. change ((if Rle_lt_dec (Y O x) a then true else false) = true) in e.
        destruct (Rle_lt_dec (Y O x) a) as [l | l]; [exact l | destruct (false_ne_true e)].
    - pose proof (filtration_succ n _ IH) as IH'.
      refine (measurable_ext (H := F (S n))
                ((upc_set n ⊓ level_lt (Y (S n)) b)
                 ⊔ (complement (upc_set n) ⊓ preimage (Y (S n)) (ray_le a))) _ _ _
                (measurable_join (H := F (S n)) _ _
                   (measurable_meet (H := F (S n)) _ _ IH'
                      (@measurable_real_lt X (F (S n)) _ (Y (S n)) _ _ (mY (S n)) b))
                   (measurable_meet (H := F (S n)) _ _ (measurable_compl (H := F (S n)) _ IH')
                      (@measurable_real_le X (F (S n)) (Y (S n)) _ _ (mY (S n)) a)))).
      + intros x s. strip_truncations. change (upc_in a b (fun k => Y k x) (S n) = true). cbn.
        destruct s as [[i l] | [ni l]].
        * change (upc_in a b (fun k => Y k x) n = true) in i. rewrite i.
          change (Y (S n) x < b) in l.
          destruct (Rle_lt_dec b (Y (S n) x)) as [l' | l']; [| reflexivity].
          apply Empty_rec. linarith.
        * change (upc_in a b (fun k => Y k x) n = true -> Empty) in ni. change (Y (S n) x ≤ a) in l.
          destruct (upc_in a b (fun k => Y k x) n); [destruct (ni idpath) |].
          destruct (Rle_lt_dec (Y (S n) x) a) as [l' | l']; [reflexivity |].
          apply Empty_rec. linarith.
      + intros x e. change (upc_in a b (fun k => Y k x) (S n) = true) in e. cbn in e.
        apply tr. change ((upc_in a b (fun k => Y k x) n = true) * (Y (S n) x < b)
                          + (upc_in a b (fun k => Y k x) n = true -> Empty) * (Y (S n) x ≤ a)).
        destruct (upc_in a b (fun k => Y k x) n).
        * left. split; [reflexivity |].
          destruct (Rle_lt_dec b (Y (S n) x)) as [l | l]; [destruct (false_ne_true e) | exact l].
        * right. split; [exact false_ne_true |].
          destruct (Rle_lt_dec (Y (S n) x) a) as [l | l]; [exact l | destruct (false_ne_true e)].
  Qed.

  (** * 2. The positive part above [a] *)

  Definition zpart `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (x : X) : R := upc_z a (fun k => Y k x) n.

  Example zpart_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (x : X) : zpart n x = Rmax (Y n x - a) 0 := idpath.

  Lemma integrable_const_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (c : R) : IsIntegrable mu (fun _ => c).
  Proof. exact (integrable_l2 mu hfin (fun _ => c) (IsLp0 := islp_const mu hfin c)). Qed.

  Global Instance isprocess_zpart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{!IsProcess mu F Y} : IsProcess mu F zpart.
  Proof.
    constructor.
    - intros n. pose proof (process_adapted mu F (Y := Y) n) as m.
      pose proof (measurable_real_plus (H := F n) (Y n) (fun _ => - a)
                    (IsMeasurableMap1 := measurable_real_const (H := F n) (- a))).
      exact (measurable_real_max (H := F n) (fun x => Y n x - a) (fun _ => 0)
               (IsMeasurableMap1 := measurable_real_const (H := F n) 0)).
    - intros n. pose proof (integrable_const_fin (- a)).
      pose proof (integrable_plus mu (Y n) (fun _ => - a)) as i.
      assert (mA : @IsMeasurableMap X R _ measurable_R (Y n))
        by exact (fun V mV => filtration_sub n _ (process_adapted mu F (Y := Y) n V mV)).
      pose proof (measurable_real_max (fun x => Y n x - a) (fun _ => 0)) as mz.
      refine (integrable_dominated mu (zpart n) (fun x => Y n x - a) _).
      intros x. unfold zpart, upc_z. destruct (Rle_lt_dec (Y n x - a) 0) as [l | l].
      + rewrite (Rmax_right _ _ l), Rabs_R0. exact (Rabs_pos _).
      + rewrite (Rmax_left _ _ (Rlt_le_incl _ _ l)). exact (Rle_refl _).
  Qed.

  Global Instance issubmartingale_zpart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{!IsSubMartingale mu F Y} : IsSubMartingale mu F zpart.
  Proof.
    constructor; [exact _ |]. intros n A hA.
    pose (B := level_gt (Y n) a).
    pose proof (@measurable_real_gt X (F n) _ (Y n) _ _ (process_adapted mu F (Y := Y) n) a) as hB.
    pose proof (measurable_meet (H := F n) A B hA hB) as hAB.
    pose proof (submartingale_step mu F (Y := Y) n (A ⊓ B) hAB) as s. unfold sint in s |- *.
    pose proof (filtration_sub n _ hAB) as mAB. pose proof (filtration_sub n _ hA) as mA.
    pose proof (integrable_rind mu (A ⊓ B) mAB (hfin _)) as iAB.
    pose proof (integrable_scal mu a (rind (A ⊓ B))) as iaAB.
    pose proof (integrable_mult_rind mu (Y n) (A ⊓ B) mAB).
    pose proof (integrable_mult_rind mu (Y (S n)) (A ⊓ B) mAB).
    pose proof (integrable_mult_rind mu (zpart n) A mA).
    pose proof (integrable_mult_rind mu (zpart (S n)) A mA).
    assert (e0 : (fun x => zpart n x * rind A x)
                 = (fun x => Y n x * rind (A ⊓ B) x - a * rind (A ⊓ B) x)).
    { apply path_forall; intros x. rewrite <- (rind_meet A B x). unfold zpart, upc_z.
      destruct (Rle_lt_dec (Y n x) a) as [l | l].
      - assert (nb : ~ B x) by (intros g; change (a < Y n x) in g; apply Empty_rec; linarith).
        assert (lz : Y n x - a ≤ 0) by linarith.
        rewrite (rind_out B x nb), (Rmax_right _ _ lz). cring_paths.
      - rewrite (rind_in B x l). rewrite (Rmax_left (Y n x - a) 0); [cring_paths | linarith]. }
    assert (l1 : integral mu (fun x => Y (S n) x * rind (A ⊓ B) x - a * rind (A ⊓ B) x)
                 ≤ integral mu (fun x => zpart (S n) x * rind A x)).
    { apply integral_mono; [exact _ .. |]. intros x. rewrite <- (rind_meet A B x). unfold zpart, upc_z.
      pose proof (Rmax_r (Y (S n) x - a) 0) as z0. pose proof (Rmax_l (Y (S n) x - a) 0) as z1.
      assert (e1 : forall u : R, u * 1 = u) by (intros; cring_paths).
      destruct (LEM (A x) _) as [ia | na].
      - rewrite (rind_in A x ia). destruct (LEM (B x) _) as [ib | nb].
        + rewrite (rind_in B x ib).
          assert (e : forall u : R, u * (1 * 1) - a * (1 * 1) = u - a) by (intros; cring_paths).
          rewrite e, e1. linarith.
        + rewrite (rind_out B x nb).
          assert (e : forall u : R, u * (1 * 0) - a * (1 * 0) = 0) by (intros; cring_paths).
          rewrite e, e1. exact z0.
      - rewrite (rind_out A x na).
        assert (e : forall u : R, u * (0 * rind B x) - a * (0 * rind B x) = 0) by (intros; cring_paths).
        assert (e' : forall u : R, u * 0 = 0) by (intros; cring_paths). rewrite e, e'. exact (Rle_refl 0). }
    rewrite e0, (integral_minus mu (fun x => Y n x * rind (A ⊓ B) x) (fun x => a * rind (A ⊓ B) x)).
    rewrite (integral_minus mu (fun x => Y (S n) x * rind (A ⊓ B) x) (fun x => a * rind (A ⊓ B) x))
      in l1.
    linarith.
  Qed.

End UpcrossingStates.
