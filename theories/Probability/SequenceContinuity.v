(** Continuity at the empty set of the mass of cylinders, so a
    pre-measure. For measures [μ k] of mass 1 on [A] and a tail [c], the
    mass [seq_cyl_mass μ c] of Probability/SequenceCylinder is countably
    additive on the cylinders of [nat -> A] ([ispremeasure_seq_cyl_mass]),
    under dependent choice.

    The step is one coordinate (Probability/SequenceStep's
    [seq_cyl_step]): decreasing cylinders of mass at least [2d] have a
    first coordinate leaving each section mass at least [d]. Dependent
    choice repeats the step with the shifted measures
    ([seq_shift]), halving the bound each time ([seq_stage]); the chosen
    coordinates form a sequence lying in every [D N]
    ([seq_cyl_inter]): the section of [D N] at the first [n] of them,
    for [n] coordinates [D N] reads, keeps positive mass, so it is
    everything. Countable additivity follows: if the partial unions of
    disjoint cylinders stopped short of their union by some [ε], the
    differences would be decreasing cylinders of mass at least [ε] with
    an empty intersection.

    Original. The argument is the classical one for the existence of
    infinite product measures without topology; Mathlib (at 56a00585,
    Probability/ProductMeasure.lean, [piContent_tendsto_zero]) proves
    the same continuity through the Ionescu-Tulcea theorem instead, and
    was read for the statement only.

    Contents:
    1. Coordinates chosen one at a time
    2. A pre-measure
    3. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum Subsets NatSeq DependentChoice.
From Quince.Reals Require Import Axioms Derived Ring Inequalities.
From Quince.Analysis Require Import HalfPow.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal ExtendedArith ExtendedSeries Measure
  FiniteMeasure IntegralScaling SetAlgebra MeasurableExtended.
From Quince.Probability Require Import SequenceProduct SequenceCylinder SequenceStep.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_seq_small.

(** * 1. Coordinates chosen one at a time *)

(** [ω 0, …, ω (k - 1)] put before [v]. *)
Fixpoint seq_splice {A : Type} (k : nat) (w v : nat -> A) : nat -> A
  := match k with
     | 0%nat => v
     | S k => seq_splice k w (seq_cons (w k) v)
     end.

Lemma seq_splice_after {A : Type} (k : nat) (w v : nat -> A) (i j : nat) (p : i = (j + k)%nat)
  : seq_splice k w v i = v j.
Proof.
  revert v i j p. induction k as [| k IH]; intros v i j p.
  - exact (ap v (p @ nat_add_zero_r j)).
  - exact (IH _ i (S j) (p @ nat_add_succ_r j k)).
Qed.

Lemma seq_splice_below {A : Type} (k : nat) (w v : nat -> A) (i : nat) (l : (i < k)%nat)
  : seq_splice k w v i = w i.
Proof.
  revert v. induction k as [| k IH]; intros v; [destruct (not_lt_zero_r _ l) |].
  destruct (dec_paths i k) as [p | n].
  - destruct p. exact (seq_splice_after i w _ i 0%nat idpath).
  - apply IH. destruct (fst neq_iff_lt_or_gt n) as [a | b]; [exact a |].
    destruct (lt_irrefl k (lt_lt_leq_trans b (leq_pred' l))).
Qed.

(** The measures from the [k]-th on. *)
Definition seq_shift {X : Type} (k : nat) (u : nat -> X) : nat -> X
  := nat_iter k seq_tail u.

Lemma seq_shift_at {X : Type} (k : nat) (u : nat -> X) (j : nat)
  : seq_shift k u j = u (k + j)%nat.
Proof.
  revert j. induction k as [| k IH]; intros j; [reflexivity |].
  exact (IH (S j) @ ap u (nat_add_succ_r k j)).
Qed.

Section Choice.
  Context `{Univalence} `{ExcludedMiddle} {A : Type} `{IsSigmaAlgebra A}
    (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (hmu : forall k, IsMassOne (mu k)).

  Lemma ismassone_seq_shift (k j : nat) : IsMassOne (seq_shift k mu j).
  Proof. rewrite seq_shift_at. exact (hmu _). Qed.

  (** The state after [k] coordinates: decreasing cylinders, each of
      mass at least [d / 2ᵏ] under the measures from the [k]-th on. *)
  Definition seq_stage (d : R) (k : nat) (E : nat -> (nat -> A) -> HProp) : HProp
    := Build_HProp (((forall N, is_seq_cylinder (E N)) * (forall N, subset (E (S N)) (E N)))
                    * (forall N, of_real (d * half_pow k) ≤ seq_cyl_mass (seq_shift k mu) c (E N)))%type.

  Lemma seq_stage_step (d : R) (pd : 0 < d) (k : nat) (E : nat -> (nat -> A) -> HProp)
    (q : seq_stage d k E)
    : merely {x : A & seq_stage d (S k) (fun N => seq_section (E N) x)}.
  Proof.
    destruct q as [[cE dE] hE].
    assert (pk : 0 < d * half_pow (S k)) by exact (Rmult_lt_0_compat _ _ pd (half_pow_pos _)).
    assert (hE' : forall N, of_real (d * half_pow (S k) + d * half_pow (S k))
                            ≤ seq_cyl_mass (seq_shift k mu) c (E N)).
    { intros N. refine (transport (fun t => of_real t ≤ _) _ (hE N)).
      rewrite <- (half_pow_halves k). ring_paths. }
    refine (Trunc_functor (-1) _ (seq_cyl_step (seq_shift k mu) c (ismassone_seq_shift k) E cE dE
                                    _ pk hE')).
    intros [x hx]. refine (x; ((_, _), hx)).
    - intros N. exact (seq_cylinder_section _ (cE N) x).
    - intros N w. exact (dE N (seq_cons x w)).
  Qed.
  Context `{HasDependentChoice (nat * (A * (nat -> (nat -> A) -> HProp)))}.

  (** Decreasing cylinders of mass at least [d > 0] meet: the [k]-th
      coordinate is chosen so that the sections at the first [k + 1]
      keep mass [d / 2ᵏ⁺¹], and a section reading no coordinate with
      positive mass is everything. *)
  Theorem seq_cyl_inter (D : nat -> (nat -> A) -> HProp) (cD : forall N, is_seq_cylinder (D N))
    (dec : forall N, subset (D (S N)) (D N)) (d : R) (pd : 0 < d)
    (h : forall N, of_real d ≤ seq_cyl_mass mu c (D N))
    : merely {w : nat -> A & forall N, D N w}.
  Proof.
    pose (Rel := fun k (p q : A * (nat -> (nat -> A) -> HProp)) =>
      Build_HProp ((forall N v, snd q N v <-> seq_section (snd p N) (fst q) v)
                   * (seq_stage d k (snd p) -> seq_stage d (S k) (snd q)))%type).
    assert (ent : forall k p, merely {q : _ & Rel k p q}).
    { intros k [x E]. destruct (LEM (seq_stage d k E) _) as [s | s].
      - refine (Trunc_functor (-1) _ (seq_stage_step d pd k E s)). intros [y hy].
        exact ((y, fun N => seq_section (E N) y); (fun N v => (idmap, idmap), fun _ => hy)).
      - exact (tr ((x, fun N => seq_section (E N) x);
                   (fun N v => (idmap, idmap), fun s' => Empty_rec (s s')))). }
    refine (Trunc_functor (-1) _ (dependent_choice_staged Rel ent (c 0%nat, D))).
    intros [u [u0 hu]].
    pose (w := fun i => fst (u (S i))).
    assert (eu : forall k N v, snd (u k) N v <-> D N (seq_splice k w v)).
    { intros k. induction k as [| k IH]; intros N v.
      - rewrite u0. exact (idmap, idmap).
      - refine (iff_compose (fst (hu k) N v) _). exact (IH N _). }
    assert (qu : forall k, seq_stage d k (snd (u k))).
    { intros k. induction k as [| k IH].
      - rewrite u0. refine ((cD, dec), _). intros N. simpl.
        rewrite Rmult_1_r. exact (h N).
      - exact (snd (hu k) IH). }
    refine (w; fun N => _).
    pose proof (cD N) as [_ r]. strip_truncations. destruct r as [n hn].
    pose proof (snd (qu n) N) as hq.
    destruct (LEM (D N (seq_splice n w c)) _) as [y | y].
    - exact (hn _ w (fun i l => seq_splice_below n w c i l) y).
    - assert (e : snd (u n) N = ⊥).
      { apply path_subset; [| intros v b; destruct b].
        intros v z. apply y.
        exact (hn _ _ (fun i l => seq_splice_below n w v i l @ (seq_splice_below n w c i l)^)
                 (fst (eu n N v) z)). }
      rewrite e in hq.
      pose proof (seq_cyl_mass_eq (seq_shift n mu) c (ismassone_seq_shift n) 0%nat ⊥
                    (fun _ _ _ b => b)) as E0.
      rewrite E0 in hq.
      pose proof (ismeasure_seq_prod 0%nat (seq_shift n mu) c (ismassone_seq_shift n)).
      rewrite emeasure_bot, <- of_real_zero in hq.
      pose proof (Rmult_lt_0_compat _ _ pd (half_pow_pos n)) as pn.
      destruct (Rlt_not_le _ _ pn (of_real_le_reflect _ _ (Rlt_le_incl _ _ pn) (Rle_refl 0) hq)).
  Qed.
End Choice.

(** * 2. A pre-measure *)

(** [E 0 ⊔ … ⊔ E (n - 1)]. *)
Fixpoint union_below {X : Type} (E : nat -> X -> HProp) (n : nat) : X -> HProp
  := match n with
     | 0%nat => ⊥
     | S n => union_below E n ⊔ E n
     end.

Lemma union_below_in `{Funext} {X : Type} (E : nat -> X -> HProp) (n : nat) (x : X)
  (h : union_below E n x)
  : merely {k : nat & ((k < n)%nat * E k x)%type}.
Proof.
  induction n as [| n IH]; [destruct h |].
  strip_truncations. destruct h as [h | e].
  - refine (Trunc_functor (-1) _ (IH h)). intros [k [l ek]]. exact (k; (leq_succ_r l, ek)).
  - exact (tr (n; (leq_refl _, e))).
Qed.

Lemma union_below_of `{Funext} {X : Type} (E : nat -> X -> HProp) (n k : nat) (l : (k < n)%nat)
  (x : X) (e : E k x)
  : union_below E n x.
Proof.
  induction n as [| n IH]; [destruct (not_lt_zero_r _ l) |].
  destruct (dec_paths k n) as [p | q].
  - destruct p. exact (tr (inr e)).
  - apply tr, inl, IH. destruct (fst neq_iff_lt_or_gt q) as [a | b]; [exact a |].
    destruct (lt_irrefl n (lt_lt_leq_trans b (leq_pred' l))).
Qed.

Lemma ennreal_finite_of_le_one (a : ennreal) (h : a ≤ 1) : a <> infty.
Proof.
  intros e. rewrite e in h. exact (inl_ne_inr _ _ (infty_le _ h)).
Qed.

Section PreMeasure.
  Context `{Univalence} `{ExcludedMiddle} {A : Type} `{IsSigmaAlgebra A}
    (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (hmu : forall k, IsMassOne (mu k)).

  Lemma seq_cyl_mass_bot : seq_cyl_mass mu c ⊥ = 0.
  Proof.
    pose proof (seq_cyl_mass_eq mu c hmu 0%nat ⊥ (fun _ _ _ b => b)) as E0.
    pose proof (ismeasure_seq_prod 0%nat mu c hmu).
    exact (E0 @ emeasure_bot).
  Qed.

  Lemma seq_cylinder_union_below (E : nat -> (nat -> A) -> HProp)
    (cE : forall n, is_seq_cylinder (E n)) (n : nat)
    : is_seq_cylinder (union_below E n).
  Proof.
    induction n as [| n IH]; [exact setalg_bot | exact (setalg_join _ _ IH (cE n))].
  Qed.

  Lemma seq_cyl_mass_union_below (E : nat -> (nat -> A) -> HProp)
    (cE : forall n, is_seq_cylinder (E n)) (dE : Disjoint E) (n : nat)
    : seq_cyl_mass mu c (union_below E n) = sum_range (fun k => seq_cyl_mass mu c (E k)) n.
  Proof.
    induction n as [| n IH]; [exact seq_cyl_mass_bot |].
    refine (seq_cyl_mass_join mu c hmu _ _ (seq_cylinder_union_below E cE n) (cE n) _ @ _).
    - intros w u e. pose proof (union_below_in E n w u) as k. strip_truncations.
      destruct k as [k [l ek]]. destruct (dE k n w ek e). exact (lt_irrefl _ l).
    - rewrite IH. reflexivity.
  Qed.

  Context `{HasDependentChoice (nat * (A * (nat -> (nat -> A) -> HProp)))}.

  Global Instance ispremeasure_seq_cyl_mass
    : IsPreMeasure (@is_seq_cylinder _ _ A _) (seq_cyl_mass mu c).
  Proof.
    snapply Build_IsPreMeasure; [exact seq_cyl_mass_bot |].
    intros E cE dE cU.
    pose (M := seq_cyl_mass mu c).
    pose (P := union_below E).
    pose proof (seq_cylinder_union_below E cE) as cP.
    assert (sP : forall n, subset (P n) (sup E)).
    { intros n w u. pose proof (union_below_in E n w u) as k. strip_truncations.
      exact (tr (k.1; snd k.2)). }
    split.
    - intros n. rewrite <- (seq_cyl_mass_union_below E cE dE n).
      exact (seq_cyl_mass_mono mu c hmu _ _ (cP n) cU (sP n)).
    - intros t ht. destruct (LEM (M (sup E) ≤ t) _) as [l | nl]; [exact l |].
      apply Empty_rec.
      destruct t as [t' | []]; [| exact (nl (le_infty _))].
      pose proof (fun U cU' => ennreal_finite_of_le_one _ (seq_cyl_mass_le_one mu c hmu U cU'))
        as fin1.
      pose (a := to_real (M (sup E))).
      assert (ea : M (sup E) = of_real a) by exact (of_real_to_real _ (fin1 _ cU))^.
      assert (lt : t'.1 < a).
      { destruct (Rle_lt_dec a t'.1) as [l | l]; [| exact l].
        apply Empty_rec, nl. rewrite ea. exact (snd (of_real_le_iff a t') l). }
      pose (D := fun n => sup E ⊓ complement (P n)).
      assert (cD : forall n, is_seq_cylinder (D n)) by (intros n; exact (setalg_diff _ _ _ cU (cP n))).
      assert (dD : forall n, subset (D (S n)) (D n)).
      { intros n w [u v]. exact (u, fun p => v (tr (inl p))). }
      assert (split : forall n, M (sup E) = M (P n) + M (D n)).
      { intros n. refine (_ @ seq_cyl_mass_join mu c hmu _ _ (cP n) (cD n) (fun w p q => snd q p)).
        apply ap. apply path_subset.
        - intros w u. destruct (LEM (P n w) _) as [p | p]; [exact (tr (inl p)) | exact (tr (inr (u, p)))].
        - intros w u. strip_truncations. destruct u as [p | q]; [exact (sP n w p) | exact (fst q)]. }
      assert (hD : forall n, of_real (a - t'.1) ≤ M (D n)).
      { intros n. pose proof (ap to_real (split n)) as s.
        rewrite (to_real_plus _ _ (fin1 _ (cP n)) (fin1 _ (cD n))) in s.
        pose proof (ht n) as hn. rewrite <- (seq_cyl_mass_union_below E cE dE n) in hn.
        rewrite <- (of_real_to_real _ (fin1 _ (cP n))) in hn.
        pose proof (fst (of_real_le_iff _ t') hn) as pn.
        pose proof (to_real_nonneg (M (D n))) as q0.
        rewrite <- (of_real_to_real (M (D n)) (fin1 _ (cD n))), (of_real_fin _ q0).
        apply (snd (of_real_le_iff _ _)). change (a - t'.1 ≤ to_real (M (D n))).
        change (to_real (M (sup E)) = to_real (M (P n)) + to_real (M (D n))) in s.
        change (to_real (M (P n)) ≤ t'.1) in pn.
        unfold a. linarith. }
      assert (pd : 0 < a - t'.1) by linarith.
      pose proof (seq_cyl_inter mu c hmu D cD dD _ pd hD) as w. strip_truncations.
      destruct w as [w hw]. pose proof (fst (hw 0%nat)) as u. strip_truncations.
      destruct u as [k ek]. exact (snd (hw (S k)) (union_below_of E (S k) k (leq_refl _) w ek)).
  Qed.
End PreMeasure.

(** * 3. Examples *)

Example seq_splice_two {A : Type} (w v : nat -> A)
  : seq_splice 2 w v 1%nat = w 1%nat := idpath.

Example seq_splice_zero {A : Type} (w v : nat -> A) : seq_splice 0 w v = v := idpath.

Example seq_shift_one {X : Type} (u : nat -> X) : seq_shift 1 u = seq_tail u := idpath.

Example union_below_two {X : Type} (E : nat -> X -> HProp)
  : union_below E 2 = (⊥ ⊔ E 0%nat) ⊔ E 1%nat := idpath.

Example seq_stage_zero `{Univalence} `{ExcludedMiddle} {A : Type} `{IsSigmaAlgebra A}
  (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (d : R) (E : nat -> (nat -> A) -> HProp)
  : seq_stage mu c d 0 E
    = Build_HProp (((forall N, is_seq_cylinder (E N)) * (forall N, subset (E (S N)) (E N)))
                   * (forall N, of_real (d * 1) ≤ seq_cyl_mass mu c (E N)))%type
  := idpath.
