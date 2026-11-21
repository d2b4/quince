(** Simple functions, and the increasing simple approximation of a
    measurable function into [[0, ∞]]. A simple function is a
    non-negative measurable real function with finitely many values. For
    [r i = max 0 (grid_point i)], the step [step r a] is [r] when
    [r ≤ a] and [0] otherwise; the [n]-th approximant of [f] is the
    largest of the steps [step (r i) (f x)] for [i ≤ n]. The approximants
    are simple, increase with [n] and stay below [f]; SimpleApproximation
    shows that their supremum is [f].

    Original; Folland, *Real Analysis*, section 2.1 (Theorem 2.10, the
    simple approximation), for the statements. The approximants run over
    the grid points rather than the dyadic levels [k / 2^n] of the
    textbook proof.

    Contents:
    1. Steps
    2. The approximants
    3. Simple functions

    Layer: Measure.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders
 HPropLattice CompleteLattice Subsets.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra Borel MeasurableMap ExtendedReal
  ExtendedSeries RealDense MeasurableReal MeasurableExtended.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Steps *)

(** [r] when [r ≤ a], else [0]. *)
Definition step `{lem : ExcludedMiddle} `{ua : Univalence} (r : R) (a : ennreal) : R
  := match a with
     | inl y => match Rle_lt_dec r y.1 with inl _ => r | inr _ => 0 end
     | inr _ => r
     end.

Example step_infty `{lem : ExcludedMiddle} `{ua : Univalence} (r : R) : step r infty = r := idpath.

Definition grid_level `{lem : ExcludedMiddle} `{ua : Univalence}
  (i : nat) : R := Rmax 0 (grid_point i).

Example grid_level_at `{lem : ExcludedMiddle} `{ua : Univalence}
  (i : nat) : grid_level i = Rmax 0 (grid_point i) := idpath.

Lemma grid_level_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (i : nat) : 0 ≤ grid_level i.
Proof. exact (Rmax_l _ _). Qed.

(** * 2. The approximants *)

(** The largest of [step (grid_level i) a] for [i ≤ n]. *)
Fixpoint approx `{lem : ExcludedMiddle} `{ua : Univalence} (a : ennreal) (n : nat) : R
  := match n with
     | O => step (grid_level 0) a
     | S n => Rmax (approx a n) (step (grid_level (S n)) a)
     end.

Example approx_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : ennreal) : approx a 0 = step (grid_level 0) a := idpath.

Section Approximation.


  Lemma step_cases `{lem : ExcludedMiddle} `{ua : Univalence}
    (r : R) (a : ennreal) : ((step r a = r) + (step r a = 0))%type.
  Proof.
    destruct a as [y | []]; [| exact (inl idpath)]. cbn.
    destruct (Rle_lt_dec r y.1); [exact (inl idpath) | exact (inr idpath)].
  Qed.

  Lemma step_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    (r : R) (a : ennreal) (hr : 0 ≤ r) : 0 ≤ step r a.
  Proof. destruct (step_cases r a) as [e | e]; rewrite e; [exact hr | exact (Rle_refl 0)]. Qed.

  Lemma step_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (r : R) (a : ennreal) : of_real (step r a) ≤ a.
  Proof.
    destruct a as [y | []]; [| exact (le_infty _)]. cbn.
    destruct (Rle_lt_dec r y.1) as [l | l].
    - exact (snd (of_real_le_iff r y) l).
    - rewrite of_real_zero. exact (zero_le _).
  Qed.

  Lemma step_ge `{lem : ExcludedMiddle} `{ua : Univalence}
    (r : R) (a : ennreal) (p : of_real r ≤ a) : step r a = r.
  Proof.
    destruct a as [y | []]; [| reflexivity]. cbn.
    destruct (Rle_lt_dec r y.1) as [l | l]; [reflexivity |].
    exact (Empty_rec (Rlt_not_le _ _ l (fst (of_real_le_iff r y) p))).
  Qed.

  Lemma step_lt `{lem : ExcludedMiddle} `{ua : Univalence}
    (r : R) (a : ennreal) (p : ~ (of_real r ≤ a)) : step r a = 0.
  Proof.
    destruct a as [y | []]; [| exact (Empty_rec (p (le_infty _)))]. cbn.
    destruct (Rle_lt_dec r y.1) as [l | l]; [| reflexivity].
    exact (Empty_rec (p (snd (of_real_le_iff r y) l))).
  Qed.

  Lemma approx_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : ennreal) (n : nat) : 0 ≤ approx a n.
  Proof.
    induction n as [| n IH].
    - exact (step_nonneg _ _ (grid_level_nonneg 0)).
    - exact (Rle_trans _ _ _ IH (Rmax_l _ _)).
  Qed.

  Lemma approx_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : ennreal) (n : nat) : of_real (approx a n) ≤ a.
  Proof.
    induction n as [| n IH]; [exact (step_le _ _) |].
    exact (Rmax_case (fun z => of_real z ≤ a) _ _ IH (step_le _ _)).
  Qed.

  Lemma approx_succ `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : ennreal) (n : nat) : approx a n ≤ approx a (S n).
  Proof. exact (Rmax_l _ _). Qed.

  Lemma approx_succ_e `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : ennreal) (n : nat) : of_real (approx a n) ≤ of_real (approx a (S n)).
  Proof.
    rewrite (of_real_fin _ (approx_nonneg a n)), (of_real_fin _ (approx_nonneg a (S n))).
    exact (approx_succ a n).
  Qed.

  Lemma approx_add `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : ennreal) (k n : nat) : approx a n ≤ approx a (k + n)%nat.
  Proof.
    induction k as [| k IH]; [exact (Rle_refl _) |].
    exact (Rle_trans _ _ _ IH (approx_succ a _)).
  Qed.

  Lemma step_le_approx `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : ennreal) (n : nat) : step (grid_level n) a ≤ approx a n.
  Proof. destruct n as [| n]; [exact (Rle_refl _) | exact (Rmax_r _ _)]. Qed.

  (** The values of [approx a n]: [0] and the [grid_level i] for [i ≤ n]. *)
  Definition approx_value `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) : R
    := match k with O => 0 | S k => grid_level k end.

  Example approx_value_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    : approx_value 0 = 0 := idpath.

  Lemma approx_range `{lem : ExcludedMiddle} `{ua : Univalence} (a : ennreal) (n : nat)
    : {k : nat & (k < S (S n))%nat * (approx a n = approx_value k)}%type.
  Proof.
    induction n as [| n IH].
    - destruct (step_cases (grid_level 0) a) as [e | e].
      + exact (1%nat; (_, e)).
      + exact (0%nat; (_, e)).
    - cbn. refine (Rmax_case (fun z => {k : nat & (k < S (S (S n)))%nat * (z = approx_value k)})%type
                     _ _ _ _).
      + destruct IH as [k [lk e]]. exact (k; (leq_succ_r lk, e)).
      + destruct (step_cases (grid_level (S n)) a) as [e | e].
        * exact (S (S n); (_, e)).
        * exact (0%nat; (_, e)).
  Qed.

  Section Measurable.

    Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}.

    Lemma measurable_not_ge `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> ennreal) `{!IsMeasurableMap f} (r : R) (pr : 0 < r)
      : is_measurable (fun x => Build_HProp (~ (of_real r ≤ f x))).
    Proof.
      pose (w := fun n : nat => / INR (S n)).
      pose (t := fun n => (Rmax 0 (r - w n); Rmax_l 0 (r - w n)) : nonneg_real).
      refine (measurable_ext (sup (fun n => preimage f (ray_e (t n)))) _ _ _
                (measurable_sup _ (fun n => measurable_ennreal_le f (t n)))).
      - intros x s. strip_truncations. destruct s as [n le]. intros ge.
        change (f x ≤ inl (t n)) in le.
        destruct (f x) as [y | []]; [| exact le].
        pose proof (fst (of_real_le_iff r y) ge) as ry.
        pose proof (Rinv_pos _ (INR_S_pos n)).
        refine (Rlt_not_le _ _ _ ry). refine (Rle_lt_trans _ _ _ le _).
        apply Rmax_lub_lt; [exact pr |]. change (r - / INR (S n) < r). linarith.
      - intros x ng. change (~ (of_real r ≤ f x)) in ng.
        change (merely {n : nat & f x ≤ inl (t n)}).
        destruct (f x) as [y | []]; [| exact (Empty_rec (ng (le_infty _)))].
        destruct (Rle_lt_dec r y.1) as [l | l].
        { exact (Empty_rec (ng (snd (of_real_le_iff r y) l))). }
        assert (pt : 0 < r - y.1) by linarith.
        pose proof (archimedes_inv _ pt) as an. strip_truncations. destruct an as [n hn].
        refine (tr (n; _)).
        refine (Rle_trans _ (r - w n) _ _ (Rmax_r _ _)). unfold w. linarith.
    Qed.

    Global Instance measurable_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> ennreal) `{!IsMeasurableMap f} (r : R)
      (hr : 0 ≤ r) : IsMeasurableMap (fun x => step r (f x)).
    Proof.
      apply measurable_real_of_le. intros t.
      destruct (Rle_lt_dec r t) as [rt | tr].
      { refine (measurable_ext ⊤ _ (fun x _ => _) (fun _ _ => tt) measurable_top).
        change (step r (f x) ≤ t).
        destruct (step_cases r (f x)) as [e | e]; rewrite e; [exact rt | linarith]. }
      destruct (Rle_lt_dec 0 t) as [t0 | t0].
      - refine (measurable_ext _ _ _ _ (measurable_not_ge f r (Rle_lt_trans _ _ _ t0 tr))).
        + intros x ng. change (step r (f x) ≤ t). rewrite (step_lt r (f x) ng). exact t0.
        + intros x le ge. change (step r (f x) ≤ t) in le.
          rewrite (step_ge r (f x) ge) in le. exact (Rlt_not_le _ _ tr le).
      - refine (measurable_ext ⊥ _ (fun _ e => Empty_rec e) _ measurable_bot).
        intros x le. change (step r (f x) ≤ t) in le.
        exact (Rlt_not_le _ _ t0 (Rle_trans _ _ _ (step_nonneg r (f x) hr) le)).
    Qed.

    Global Instance measurable_approx `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> ennreal) `{!IsMeasurableMap f} (n : nat)
      : IsMeasurableMap (fun x => approx (f x) n).
    Proof.
      induction n as [| n IH].
      - exact (measurable_step f _ (grid_level_nonneg 0)).
      - pose proof (measurable_step f (grid_level (S n)) (grid_level_nonneg _)).
        exact (measurable_real_max (fun x => approx (f x) n)
                 (fun x => step (grid_level (S n)) (f x))).
    Qed.

    (** * 3. Simple functions *)

    Class IsSimple `{lem : ExcludedMiddle} `{ua : Univalence} (g : X -> R) := {
      simple_measurable :: IsMeasurableMap g ;
      simple_nonneg : forall x, 0 ≤ g x ;
      simple_finite : merely {n : nat & {c : nat -> R
                        & forall x, merely {k : nat & (k < n)%nat * (g x = c k)}}}%type }.

    Global Instance issimple_approx `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> ennreal) `{!IsMeasurableMap f} (n : nat)
      : IsSimple (fun x => approx (f x) n).
    Proof.
      refine {| simple_measurable := measurable_approx f n ;
                simple_nonneg := fun x => approx_nonneg (f x) n |}.
      exact (tr (S (S n); (approx_value; fun x => tr (approx_range (f x) n)))).
    Defined. (* data: an instance whose fields are computed with *)

    Example simple_nonneg_approx `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> ennreal) `{!IsMeasurableMap f} (n : nat) (x : X)
      : simple_nonneg (g := fun x => approx (f x) n) x = approx_nonneg (f x) n := idpath.

  End Measurable.

End Approximation.

Arguments Build_IsSimple {X H lem ua} g simple_measurable simple_nonneg simple_finite.
