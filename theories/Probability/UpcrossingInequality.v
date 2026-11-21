(** Doob's upcrossing inequality. The number [U n] of upcrossings of
    [[a, b]] completed by time [n] is a sum of indicators of sets of the
    filtration, so integrable on a measure with every set of finite
    measure. The gain of the automaton (Upcrossings) along a path is
    the transform of [Z = (Y - a)⁺] by the upcrossing states
    (UpcrossingStates, StoppedProcess) less [Z 0]; the transform by
    their complements is a submartingale with expectation at least
    [E Z 0], and the two transforms add to [Z n + Z 0]. So for a
    submartingale [Y], from [(b - a) U n ≤ gain],
    [(b - a) E U n ≤ E (Y n - a)⁺ - E (Y 0 - a)⁺].

    Re-proved from FormalML ProbTheory/MartingaleConvergence
    ([upcrossing_var], [upcrossing_bound_transform_ge],
    [upcrossing_inequality]; the module names no author; IBM's FormalML
    project).
    Changes: the automaton of Upcrossings rather than the upcrossing
    times; the count a real-valued integrable function rather than an
    extended non-negative one; no hypothesis [a < b].

    Contents:
    1. The count and the gain
    2. The upcrossing inequality

    Layer: Probability.

    Provenance: FormalML; module ProbTheory/MartingaleConvergence
    (`upcrossing_var`, `upcrossing_bound_transform_ge`,
    `upcrossing_inequality`, lines 1932-2460 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 3763 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear IndicatorReal DominatedConvergence.
From Quince.Probability Require Import Filtration Martingale StoppedProcess Upcrossings
  UpcrossingStates.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section UpcrossingInequality.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
    (hfin : forall U, mu U <> infty) (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F} (a b : R)
    (Y : nat -> X -> R).

  Local Notation upc_set := (upc_set a b Y).
  Local Notation zpart := (zpart a Y).
  Local Notation upc_set_measurable := (upc_set_measurable F a b Y).

  (** * 1. The count and the gain *)

  Definition upc_U `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (x : X) : R := upc_count a b (fun k => Y k x) n.

  Example upc_U_zero `{lem : ExcludedMiddle} `{ua : Univalence} (x : X) : upc_U O x = 0 := idpath.

  Definition upc_D `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : X -> HProp := upc_set n ⊓ complement (level_lt (Y (S n)) b).

  Lemma upc_U_succ `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (x : X) : upc_U (S n) x = upc_U n x + rind (upc_D n) x.
  Proof.
    unfold upc_U. cbn. apply ap. destruct (LEM (upc_D n x) _) as [[i l] | nd].
    - rewrite (rind_in (upc_D n) x (i, l)). change (upc_in a b (fun k => Y k x) n = true) in i.
      rewrite i. destruct (Rle_lt_dec b (Y (S n) x)) as [_ | l']; [reflexivity | destruct (l l')].
    - rewrite (rind_out (upc_D n) x nd).
      set (c := upc_in a b (fun k => Y k x) n).
      assert (E : upc_in a b (fun k => Y k x) n = c) by reflexivity. clearbody c.
      destruct c; [| reflexivity].
      destruct (Rle_lt_dec b (Y (S n) x)) as [l' | _]; [| reflexivity].
      apply Empty_rec. refine (nd (E, _)). intros g. change (Y (S n) x < b) in g. linarith.
  Qed.

  Lemma transform_upc_gain `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (x : X)
    : transform zpart upc_set n x = zpart O x + upc_gain a b (fun k => Y k x) n.
  Proof.
    induction n as [| n IH]; [cbn; cring_paths |].
    change (transform zpart upc_set n x + (zpart (S n) x - zpart n x) * rind (upc_set n) x
            = zpart O x + (upc_gain a b (fun k => Y k x) n
                           + (if upc_in a b (fun k => Y k x) n then zpart (S n) x - zpart n x else 0))).
    rewrite IH. set (c := upc_in a b (fun k => Y k x) n).
    assert (E : upc_in a b (fun k => Y k x) n = c) by reflexivity. clearbody c. destruct c.
    - rewrite (rind_in (upc_set n) x E). cring_paths.
    - assert (ns : ~ upc_set n x) by (intros h; exact (false_ne_true (E^ @ h))).
      rewrite (rind_out (upc_set n) x ns). cring_paths.
  Qed.

  Lemma upc_D_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
      (mY : IsAdapted F Y) (n : nat) : is_measurable (upc_D n).
  Proof.
    refine (filtration_sub (S n) _ (measurable_meet (H := F (S n)) _ _
              (filtration_succ n _ (upc_set_measurable mY n)) (measurable_compl (H := F (S n)) _
                 (@measurable_real_lt X (F (S n)) _ (Y (S n)) _ _ (mY (S n)) b)))).
  Qed.

  Global Instance integrable_upc_U `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (mY : IsAdapted F Y) (n : nat) : IsIntegrable mu (upc_U n).
  Proof.
    induction n as [| n IH]; [exact (integrable_zero mu) |].
    assert (e : upc_U (S n) = fun x => upc_U n x + rind (upc_D n) x)
      by exact (path_forall _ _ (upc_U_succ n)).
    rewrite e. pose proof (integrable_rind mu (upc_D n) (upc_D_measurable mY n) (hfin _)). exact _.
  Qed.

  (** * 2. The upcrossing inequality *)

  Theorem upcrossing_inequality `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{!IsSubMartingale mu F Y} (n : nat)
    : (b - a) * integral mu (upc_U n) ≤ integral mu (zpart n) - integral mu (zpart O).
  Proof.
    pose proof (issubmartingale_zpart mu hfin F a Y) as sZ.
    pose proof (upc_set_measurable (process_adapted mu F (Y := Y))) as hC.
    pose proof (fun k => measurable_compl (H := F k) _ (hC k)) as hC'.
    pose proof (isprocess_transform mu F zpart upc_set hC) as pT.
    pose proof (issubmartingale_transform mu F zpart (fun k => complement (upc_set k)) hC') as sT'.
    pose proof (integrable_upc_U (process_adapted mu F (Y := Y)) n) as iU.
    pose proof (submartingale_integral_le mu F (transform zpart (fun k => complement (upc_set k)))
                  O n (leq_zero_l n)) as l.
    change (integral mu (zpart O)
            ≤ integral mu (transform zpart (fun k => complement (upc_set k)) n)) in l.
    assert (q : integral mu (transform zpart upc_set n)
                + integral mu (transform zpart (fun k => complement (upc_set k)) n)
                = integral mu (zpart n) + integral mu (zpart O)).
    { rewrite <- (integral_plus mu (transform zpart upc_set n)
                    (transform zpart (fun k => complement (upc_set k)) n)),
        <- (integral_plus mu (zpart n) (zpart O)).
      apply ap, path_forall. intros x.
      refine (transform_compl zpart upc_set (fun k => complement (upc_set k)) _ n x). intros k z.
      destruct (LEM (upc_set k z) _) as [i | ni].
      - assert (nc : ~ complement (upc_set k) z) by (intros c; exact (c i)).
        rewrite (rind_in _ z i), (rind_out _ z nc). cring_paths.
      - rewrite (rind_out _ z ni), (rind_in (fun x => complement (upc_set k) x) z ni). cring_paths. }
    assert (m : (b - a) * integral mu (upc_U n)
                ≤ integral mu (transform zpart upc_set n) - integral mu (zpart O)).
    { rewrite <- (integral_scal mu (b - a) (upc_U n)),
        <- (integral_minus mu (transform zpart upc_set n) (zpart O)).
      apply integral_mono; [exact _ .. |]. intros x. rewrite transform_upc_gain.
      pose proof (upc_count_le a b (fun k => Y k x) n) as c. unfold upc_U. linarith. }
    revert q l m. generalize (integral mu (transform zpart upc_set n))
      (integral mu (transform zpart (fun k => complement (upc_set k)) n))
      (integral mu (zpart n)) (integral mu (zpart O)) ((b - a) * integral mu (upc_U n)).
    intros t t' zn z0 u q l m. assert (e : t = zn + z0 - t') by (rewrite <- q; cring_paths).
    rewrite e in m. linarith.
  Qed.

End UpcrossingInequality.
