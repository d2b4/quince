(** The scale of Tsitsiklis's theorem 1 (Machine Learning 16, 1994,
    p. 191, (12) to (14)). For a sequence [m] (the norms of the
    iterates), its running maximum [M] and a scale [G] starting
    at [max (M₀, G₀)] and moving up to [M_{t+1}] only when [M_{t+1}]
    passes [(1 + ε) Gₜ]: so [M ≤ (1 + ε) G], [G] is nondecreasing and at
    least [G₀], it stays fixed while [M_{t+1} ≤ (1 + ε) Gₜ], and when it
    rises it rises to a value at least [M]. These are the hypotheses
    of [MDP/TsitsiklisLemma3]. When [m] is adapted to a filtration, so
    are [M] and [G]. Examples: the running maximum and the scale of a
    constant sequence.

    Re-proved from FormalML QLearn/Tsitsiklis (the sequences [M] and
    [G] and the assertions on them inside [Tsitsiklis1]; lines 3239-3560
    read; the module names no author; IBM's FormalML project).
    Changes: [G] rises to [M_{t+1}] itself rather than to the least
    power [G₀ (1 + ε)ᵏ] above it, so its adaptedness is that of a
    maximum with an indicator rather than of a countable choice;
    the running maximum by recursion rather than over a list.

    Contents:
    1. The running maximum and the scale
    2. Adaptedness
    3. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Tsitsiklis (the sequences `M` and
    `G` and the assertions on them inside `Tsitsiklis1`, lines 3239-3560
    read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 11973 upstream
    lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  MeasurableReal IndicatorReal.
From Quince.Probability Require Import Filtration.

Local Open Scope hierarchy_scope.

(** * 1. The running maximum and the scale *)

Section Scale.
  Context (m : nat -> R) (G0 eps : R).

  Fixpoint runmax `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) : R
    := match t with
       | O => m O
       | S s => Rmax (runmax s) (m (S s))
       end.

  Fixpoint scale `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) : R
    := match t with
       | O => Rmax (runmax O) G0
       | S s => match Rle_lt_dec (runmax (S s)) ((1 + eps) * scale s) with
                | inl _ => scale s
                | inr _ => runmax (S s)
                end
       end.

  Lemma runmax_ge `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) : m t ≤ runmax t.
  Proof. destruct t as [| t]; [exact (Rle_refl _) | exact (Rmax_r _ _)]. Qed.

  Lemma runmax_step_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) (c : R) (h : runmax t ≤ c) (hm : m (S t) ≤ c) : runmax (S t) ≤ c.
  Proof. exact (Rmax_lub _ _ _ h hm). Qed.

  Context (hG0 : 0 ≤ G0) (heps : 0 ≤ eps).

  Lemma scale_ge `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) : G0 ≤ scale t.
  Proof.
    induction t as [| t IH]; [exact (Rmax_r _ _) |]. simpl.
    destruct (Rle_lt_dec (Rmax (runmax t) (m (S t))) ((1 + eps) * scale t)) as [l | l];
      [exact IH |].
    pose proof (Rmult_le_compat_l eps _ _ heps (Rle_trans _ _ _ hG0 IH)).
    assert (e : eps * 0 = 0) by cring_paths. rewrite e in X.
    assert (e2 : (1 + eps) * scale t = scale t + eps * scale t) by cring_paths. rewrite e2 in l.
    linarith.
  Qed.

  Lemma scale_mono `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) : scale t ≤ scale (S t).
  Proof.
    simpl. destruct (Rle_lt_dec (Rmax (runmax t) (m (S t))) ((1 + eps) * scale t)) as [l | l];
      [exact (Rle_refl _) |].
    pose proof (Rmult_le_compat_l eps _ _ heps (Rle_trans _ _ _ hG0 (scale_ge t))).
    assert (e : eps * 0 = 0) by cring_paths. rewrite e in X.
    assert (e2 : (1 + eps) * scale t = scale t + eps * scale t) by cring_paths. rewrite e2 in l.
    linarith.
  Qed.

  Lemma runmax_le_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) : runmax t ≤ (1 + eps) * scale t.
  Proof.
    pose proof (Rmult_le_compat_l eps _ _ heps (Rle_trans _ _ _ hG0 (scale_ge t))).
    assert (e : eps * 0 = 0) by cring_paths. rewrite e in X.
    assert (e2 : (1 + eps) * scale t = scale t + eps * scale t) by cring_paths. rewrite e2.
    destruct t as [| t].
    - pose proof (Rmax_l (runmax 0%nat) G0) as h0. change (runmax 0%nat ≤ scale 0%nat) in h0.
      linarith.
    - change (scale (S t)) with (match Rle_lt_dec (runmax (S t)) ((1 + eps) * scale t) with
                                 | inl _ => scale t | inr _ => runmax (S t) end) in *.
      destruct (Rle_lt_dec (runmax (S t)) ((1 + eps) * scale t)) as [l | l].
      + rewrite e2 in l. exact l.
      + linarith.
  Qed.

  Lemma scale_fix `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) (h : runmax (S t) ≤ (1 + eps) * scale t) : scale (S t) = scale t.
  Proof.
    change (match Rle_lt_dec (runmax (S t)) ((1 + eps) * scale t) with
            | inl _ => scale t | inr _ => runmax (S t) end = scale t).
    destruct (Rle_lt_dec (runmax (S t)) ((1 + eps) * scale t)) as [l | l];
      [reflexivity | exact (Empty_rec (Rlt_not_le _ _ l h))].
  Qed.

  Lemma scale_jump `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) (h : scale t < scale (S t)) : runmax (S t) ≤ scale (S t).
  Proof.
    change (scale (S t)) with (match Rle_lt_dec (runmax (S t)) ((1 + eps) * scale t) with
                               | inl _ => scale t | inr _ => runmax (S t) end) in *.
    destruct (Rle_lt_dec (runmax (S t)) ((1 + eps) * scale t)) as [l | l];
      [exact (Empty_rec (Rlt_irrefl _ h)) | exact (Rle_refl _)].
  Qed.
End Scale.

(** * 2. Adaptedness *)

#[local] Existing Instance measurable_R.

Section Adapted.
  Context {X : Type} `{IsSigmaAlgebra X} (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}
    (m : nat -> X -> R) (G0 eps : R) (hG0 : 0 ≤ G0) (heps : 0 ≤ eps).

  Local Notation M t := (fun x => runmax (fun s => m s x) t).
  Local Notation G t := (fun x => scale (fun s => m s x) G0 eps t).

  Lemma runmax_adapted `{lem : ExcludedMiddle} `{ua : Univalence}
      (mm : IsAdapted F m) : IsAdapted F (fun t x => runmax (fun s => m s x) t).
  Proof.
    intros n. induction n as [| n IH]; [exact (mm 0%nat) |].
    pose proof (measurable_filtration_le F n (S n) (leq_succ_r (leq_refl n)) _ IH).
    exact (measurable_real_max (H := F (S n)) _ _ (IsMeasurableMap1 := mm (S n))).
  Qed.

  (** The scale rises where [M_{t+1}] passes [(1 + ε) Gₜ]. *)
  Definition scale_rise `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) : X -> HProp
    := level_gt (fun x => M (S t) x - (1 + eps) * G t x) 0.

  Lemma scale_step_eq `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) (x : X)
    : G (S t) x = Rmax (G t x) (rind (scale_rise t) x * M (S t) x).
  Proof.
    pose proof (scale_ge (fun s => m s x) G0 eps hG0 heps t) as hS.
    change (match Rle_lt_dec (M (S t) x) ((1 + eps) * G t x) with
            | inl _ => G t x | inr _ => M (S t) x end
            = Rmax (G t x) (rind (scale_rise t) x * M (S t) x)).
    destruct (Rle_lt_dec (M (S t) x) ((1 + eps) * G t x)) as [l | l].
    - assert (n : ~ scale_rise t x).
      { intros r.
        change (0 < runmax (fun s => m s x) (S t) - (1 + eps) * scale (fun s => m s x) G0 eps t) in r.
        exact (Rlt_not_le _ _ (ltac:(linarith) : (1 + eps) * G t x < M (S t) x) l). }
      rewrite (rind_out _ x n).
      assert (e : 0 * M (S t) x = 0) by cring_paths. rewrite e.
      symmetry. apply Rmax_left. linarith.
    - assert (a : scale_rise t x).
      { change (0 < runmax (fun s => m s x) (S t) - (1 + eps) * scale (fun s => m s x) G0 eps t).
        linarith. }
      rewrite (rind_in _ x a).
      assert (e : 1 * M (S t) x = M (S t) x) by cring_paths. rewrite e.
      pose proof (Rmult_le_pos _ _ heps (Rle_trans _ _ _ hG0 hS)).
      assert (e2 : (1 + eps) * G t x = G t x + eps * G t x) by cring_paths. rewrite e2 in l.
      symmetry. apply Rmax_right. linarith.
  Qed.

  Lemma scale_adapted `{lem : ExcludedMiddle} `{ua : Univalence}
      (mm : IsAdapted F m) : IsAdapted F (fun t x => scale (fun s => m s x) G0 eps t).
  Proof.
    pose proof (runmax_adapted mm) as mM.
    intros n. induction n as [| n IH].
    - exact (measurable_real_max (H := F 0%nat) _ _ (IsMeasurableMap0 := mM 0%nat)
               (IsMeasurableMap1 := measurable_real_const (H := F 0%nat) G0)).
    - refine (transport (@IsMeasurableMap X R (F (S n)) _)
                (path_forall _ _ (fun x => (scale_step_eq n x)^)) _).
      pose proof (measurable_filtration_le F n (S n) (leq_succ_r (leq_refl n)) _ IH) as mG.
      pose proof (measurable_filtration_le F n (S n) (leq_succ_r (leq_refl n)) _ (mM n)) as mMn.
      assert (mA : F (S n) (scale_rise n)).
      { exact (measurable_real_gt (H := F (S n)) _ 0
                 (IsMeasurableMap0 := measurable_real_plus (H := F (S n)) _ _
                    (IsMeasurableMap0 := mM (S n))
                    (IsMeasurableMap1 := measurable_real_opp (H := F (S n)) _
                       (IsMeasurableMap0 := measurable_real_scal (H := F (S n)) (1 + eps) _
                          (IsMeasurableMap0 := mG))))). }
      exact (measurable_real_max (H := F (S n)) _ _ (IsMeasurableMap0 := mG)
               (IsMeasurableMap1 := measurable_real_mult (H := F (S n)) _ _
                  (IsMeasurableMap0 := measurable_rind (H := F (S n)) _ mA)
                  (IsMeasurableMap1 := mM (S n)))).
  Qed.
End Adapted.

(** * 3. Examples *)

Example runmax_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : R) (t : nat) : runmax (fun _ => c) t = c.
Proof.
  induction t as [| t IH]; [reflexivity |].
  change (Rmax (runmax (fun _ => c) t) c = c). rewrite IH. exact (Rmax_left _ _ (Rle_refl c)).
Qed.

(** A constant sequence below [G₀] never moves the scale. *)
Example scale_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (c G0 eps : R) (hG0 : 0 ≤ G0) (heps : 0 ≤ eps) (hc : c ≤ G0) (t : nat)
  : scale (fun _ => c) G0 eps t = G0.
Proof.
  induction t as [| t IH].
  - exact (Rmax_right _ _ hc).
  - rewrite (scale_fix _ _ _ t), IH; [reflexivity |]. rewrite runmax_const, IH.
    pose proof (Rmult_le_pos _ _ heps hG0).
    assert (e : (1 + eps) * G0 = G0 + eps * G0) by cring_paths. rewrite e. linarith.
Qed.
