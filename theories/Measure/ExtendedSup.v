(** Suprema of sequences in [[0, ∞]], and the Lebesgue outer measure
    as a [[0, ∞]]-valued function. A supremum of [u : nat -> ennreal]
    ([is_sup u s]) is a least upper bound; it is unique, and under
    [ExcludedMiddle] it exists ([sup_exists]): when the [u n] are
    finite and bounded by a real, it is the least upper bound of their
    values given by [Reals/Completeness]; otherwise it is [infty].
    [sup_seq u] is monotone in [u] and fixes constant sequences.

    Section 13's outer measure is a relation, [is_outer_measure A r],
    because a subset without an outer bound has no real outer measure.
    [lebesgue_outer A] is [fin r] for that [r] when [A] has an outer
    bound and [infty] otherwise, under [ExcludedMiddle]; it agrees with
    the relation ([lebesgue_outer_iff]), is [infty] exactly for the
    subsets without an outer bound, is monotone, and is [0] at a point.

    Original; the statements are the textbook ones (Folland, Real
    Analysis, chapter 0 and section 1.5), with Mathlib's [iSup] on
    [ENNReal] and [MeasureTheory.OuterMeasure] read for the shapes.

    Contents:
    1. Suprema of sequences
    2. Suprema exist, under excluded middle
    3. The Lebesgue outer measure as a function

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets.
From Quince.Reals Require Import Axioms Derived Order Inequalities Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import OuterMeasure ExtendedReal.

Local Open Scope hierarchy_scope.

(** * 1. Suprema of sequences *)

Definition is_sup (u : nat -> ennreal) (s : ennreal) : Type
  := prod (forall n, u n ≤ s) (forall t, (forall n, u n ≤ t) -> s ≤ t).

Example is_sup_at (u : nat -> ennreal) (s : ennreal)
  : is_sup u s = prod (forall n, u n ≤ s) (forall t, (forall n, u n ≤ t) -> s ≤ t)
  := idpath.

Lemma sup_unique `{ua : Univalence}
    (u : nat -> ennreal) (s s' : ennreal) (h : is_sup u s) (h' : is_sup u s')
  : s = s'.
Proof. exact (antisymmetry _ _ _ (snd h s' (fst h')) (snd h' s (fst h))). Qed.

Global Instance ishprop_sup `{ua : Univalence}
    `{Funext} (u : nat -> ennreal) : IsHProp {s : ennreal & is_sup u s}.
Proof.
  apply hprop_allpath. intros [s h] [s' h'].
  refine (path_sigma_hprop (s; h) (s'; h') (sup_unique u s s' h h')).
Qed.

(** A finite value below a real bound. *)
Definition below (a : ennreal) (b : R) : Type
  := match a with inl x => x.1 ≤ b | inr _ => Empty end.

Lemma below_le (a : ennreal) (y : R) (hy : 0 ≤ y) (p : a ≤ fin y hy) : below a y.
Proof. destruct a as [x | []]; [exact p | destruct p]. Qed.

(** The real value of a finite element. *)
Definition value_is (a : ennreal) (r : R) : Type
  := match a with inl x => x.1 = r | inr _ => Empty end.

Lemma le_fin_of_values (a : ennreal) (b : R) (hb : below a b) (m : R) (hm : 0 ≤ m)
  (h : forall r, value_is a r -> r ≤ m)
  : a ≤ fin m hm.
Proof. destruct a as [x | []]; [exact (h x.1 idpath) | destruct hb]. Qed.

Lemma value_le (a : ennreal) (y : R) (hy : 0 ≤ y) (p : a ≤ fin y hy) (r : R) (v : value_is a r)
  : r ≤ y.
Proof. destruct a as [x | []]; [exact (transport (fun t => t ≤ y) v p) | destruct v]. Qed.

Definition value_exists (a : ennreal) (b : R) (hb : below a b) : {r : R & value_is a r}
  := match a as a' return below a' b -> {r : R & value_is a' r} with
     | inl x => fun _ => (x.1; idpath)
     | inr _ => fun hb => Empty_rec hb
     end hb.

Lemma value_nonneg (a : ennreal) (r : R) (v : value_is a r) : 0 ≤ r.
Proof. destruct a as [x | []]; [exact (transport (fun t => 0 ≤ t) v x.2) | destruct v]. Qed.

(** * 2. Suprema exist, under excluded middle *)

Section Exists.

  Context `{Funext}.

  Theorem sup_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> ennreal) : {s : ennreal & is_sup u s}.
  Proof.
    destruct (LEM (merely {b : R & forall n, below (u n) b}) _) as [bd | nb].
    - strip_truncations. destruct bd as [b hb].
      pose (E := fun r : R => Build_HProp (merely {n : nat & value_is (u n) r})).
      pose (v0 := value_exists (u 0%nat) b (hb 0%nat)).
      assert (bE : is_upper_bound E b).
      { intros r hr. strip_truncations. destruct hr as [n v].
        pose proof (hb n) as hbn.
        destruct (u n) as [x | []]; [| destruct v]. exact (transport (fun t => t ≤ b) v hbn). }
      destruct (completeness E (tr (b; bE)) (tr (v0.1; tr (0%nat; v0.2)))) as [m [ub least]].
      pose (hm := Rle_trans _ _ _ (value_nonneg _ _ v0.2) (ub v0.1 (tr (0%nat; v0.2)))).
      refine (fin m hm; (fun n => _, fun t ht => _)).
      + exact (le_fin_of_values (u n) b (hb n) m hm (fun r v => ub r (tr (n; v)))).
      + destruct t as [[y hy] | []]; [| exact tt].
        refine (least y (fun r hr => _)). strip_truncations. destruct hr as [n v].
        exact (value_le (u n) y hy (ht n) r v).
    - refine (infty; (fun n => le_infty _, fun t ht => _)).
      destruct t as [[y hy] | []]; [| exact tt].
      elim (nb (tr (y; fun n => below_le (u n) y hy (ht n)))).
  Qed.

  Definition sup_seq `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> ennreal) : ennreal := (sup_exists u).1.

  Lemma le_sup_seq `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> ennreal) (n : nat) : u n ≤ sup_seq u.
  Proof. exact (fst (sup_exists u).2 n). Qed.

  Lemma sup_seq_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> ennreal) (t : ennreal) (h : forall n, u n ≤ t) : sup_seq u ≤ t.
  Proof. exact (snd (sup_exists u).2 t h). Qed.

  Lemma sup_seq_of_is_sup `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> ennreal) (s : ennreal) (h : is_sup u s) : sup_seq u = s.
  Proof. exact (sup_unique u _ s (sup_exists u).2 h). Qed.

  Example sup_seq_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : ennreal) : sup_seq (fun _ => a) = a.
  Proof. exact (sup_seq_of_is_sup _ a (fun _ => reflexivity a, fun t h => h 0%nat)). Qed.

  Lemma sup_seq_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : nat -> ennreal) (h : forall n, u n ≤ v n) : sup_seq u ≤ sup_seq v.
  Proof.
    apply sup_seq_le. intro n. exact (transitivity (h n) (le_sup_seq v n)).
  Qed.

  (** * 3. The Lebesgue outer measure as a function

      A subset with an outer bound has its outer measure, the real
      [r] with [is_outer_measure A r] that [outer_measure_exists]
      gives; one with none has outer measure [∞]. *)

  Definition lebesgue_outer `{lem : ExcludedMiddle} `{ua : Univalence} (A : R -> HProp) : ennreal
    := match LEM (merely {s : R & outer_bound A s}) _ with
       | inl b => fin (outer_measure_exists A b).1
                    (outer_measure_nonneg A _ (outer_measure_exists A b).2)
       | inr _ => infty
       end.

  Theorem lebesgue_outer_iff `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : R -> HProp) (r : R) (hr : 0 ≤ r)
    : is_outer_measure A r <-> lebesgue_outer A = fin r hr.
  Proof.
    unfold lebesgue_outer. destruct (LEM (merely {s : R & outer_bound A s}) _) as [b | nb].
    - split.
      + intro m. apply path_fin. exact (outer_measure_unique A _ r (outer_measure_exists A b).2 m).
      + intro e. exact (transport (is_outer_measure A) (fin_inj _ _ _ _ e)
                          (outer_measure_exists A b).2).
    - split.
      + intro m. elim (nb (tr (r + 1; snd m 1 Rlt_0_1))).
      + intro e. elim (inr_ne_inl _ _ e).
  Qed.

  Theorem lebesgue_outer_infty `{lem : ExcludedMiddle} `{ua : Univalence} (A : R -> HProp)
    : lebesgue_outer A = infty <-> ~ merely {s : R & outer_bound A s}.
  Proof.
    unfold lebesgue_outer. destruct (LEM (merely {s : R & outer_bound A s}) _) as [b | nb].
    - split; [intro e; elim (inl_ne_inr _ _ e) | intro n; elim (n b)].
    - split; [intros _; exact nb | intros _; reflexivity].
  Qed.

  Theorem lebesgue_outer_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      (A B : R -> HProp) (p : subset A B)
    : lebesgue_outer A ≤ lebesgue_outer B.
  Proof.
    unfold lebesgue_outer.
    destruct (LEM (merely {s : R & outer_bound B s}) _) as [b | nb]; [| apply le_infty].
    destruct (LEM (merely {s : R & outer_bound A s}) _) as [a | na].
    - exact (outer_measure_mono A B p _ _ (outer_measure_exists A a).2
               (outer_measure_exists B b).2).
    - elim (na (Trunc_functor (-1) (fun sb => (sb.1; outer_bound_subset A B p sb.1 sb.2)) b)).
  Qed.

  Example lebesgue_outer_point `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
    : lebesgue_outer (fun y => Build_HProp (y = x)) = 0.
  Proof. exact (fst (lebesgue_outer_iff _ 0 (Rle_refl 0)) (outer_measure_point x)). Qed.

End Exists.
