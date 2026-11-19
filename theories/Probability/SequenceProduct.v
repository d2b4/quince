(** Finite products of measures along a sequence. For measures [μ k] of
    mass 1 on a measurable space [A] and a tail point [c : nat -> A],
    [seq_prod n μ c] is the measure [μ 0 ⊗ … ⊗ μ (n - 1) ⊗ δ] on the
    sequences [nat -> A] with the σ-algebra of [Measure/SequenceSigma],
    resized to the lowest universe ([measurable_seq_small]) as
    Measure/VecSigma resizes the one on vectors, so that the induction
    on [n] can read it at two universe instances:
    the coordinates below [n] are drawn from the [μ i] and the rest are
    the shifted tail of [c]. It is defined by iterated integrals,
    [seq_prod (n + 1) μ c E = ∫ seq_prod n (μ (· + 1)) c (E (x :: ·)) dμ 0(x)],
    the point mass [δ_c] at [n = 0]; each step is the product measure of
    [Measure/ProductMeasure] carried along [(x, w) ↦ x :: w], so each
    [seq_prod n μ c] is a measure of mass 1 ([ismeasure_seq_prod],
    [seq_prod_top]). The set [{ω : ω i ∈ B i, i < n}] has mass
    [Π_{i<n} μ i (B i)] ([seq_prod_rect]), and on a set that reads only
    the coordinates below [n] every [seq_prod m μ c] with [m ≥ n] takes
    the value of [seq_prod n μ c] ([seq_prod_reads_below]), the
    consistency an infinite product extends.

    Original. The rectangle mass is the statement of Mathlib's
    [infinitePi_pi] (Mathlib at 56a00585, Probability/ProductMeasure.lean)
    restricted to the first [n] coordinates.

    Contents:
    1. Sequences with a head
    2. The finite products
    3. Rectangles
    4. Sets that read finitely many coordinates
    5. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations HPropLattice Subsets NatSeq.
From Quince.Topology Require Import DistSet.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap SigmaGenerated ExtendedReal
  ExtendedArith Measure SimpleIntegral Integral ProductSigma ProductMeasure SequenceSigma
  ChangeOfVariables.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

(** * 1. Sequences with a head *)

(** [seq_cons] and [seq_tail] are Hierarchy/NatSeq's. *)

(** The sequences that [E] holds of once headed by [x]. *)
Definition seq_section {A : Type} (E : (nat -> A) -> HProp) (x : A) : (nat -> A) -> HProp
  := fun w => E (seq_cons x w).

(** The σ-algebra the cylinders generate, resized ([resize_hprop]) to the
    lowest universe, as Measure/VecSigma does for vectors. Generated as it
    is, the σ-algebra on [nat -> A] read through [(x, w) ↦ x :: w] lies a
    universe above the product σ-algebra on [A * (nat -> A)], which lies
    above the one on [nat -> A], so no statement proved by induction on
    the number of factors could use both. *)
Definition measurable_seq_small `{lem : ExcludedMiddle} `{Funext} {A : Type} `{Measurable A}
  : Measurable (nat -> A)
  := fun E => resize_hprop
                (@Build_HProp (measurable_generated is_cylinder E)
                   (@measurable_hprop _ _ (issigmaalgebra_generated is_cylinder) E)).

#[local] Existing Instance measurable_seq_small.

Section Small.
  Context {A : Type} `{IsSigmaAlgebra A}.

  Lemma measurable_seq_small_iff `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : (nat -> A) -> HProp)
    : measurable_seq_small E <-> measurable_generated is_cylinder E.
  Proof. exact (resize_hprop_iff _). Qed.

  Global Instance issigmaalgebra_seq_small `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsSigmaAlgebra (nat -> A).
  Proof.
    pose (G := issigmaalgebra_generated (@is_cylinder A _)).
    snapply Build_IsSigmaAlgebra.
    - intros U. exact (trunctype_istrunc (resize_hprop _)).
    - exact (snd (measurable_seq_small_iff _) (@measurable_bot _ _ G)).
    - intros U V mU h. apply (snd (measurable_seq_small_iff _)).
      exact (@measurable_complement_of _ _ G U V (fst (measurable_seq_small_iff _) mU) h).
    - intros U mU. apply (snd (measurable_seq_small_iff _)).
      exact (@measurable_sup _ _ G U (fun k => fst (measurable_seq_small_iff _) (mU k))).
  Qed.

  Lemma measurable_seq_small_coord `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) : IsMeasurableMap (fun w : nat -> A => w k).
  Proof.
    intros U mU. apply (snd (measurable_seq_small_iff _)).
    exact (generated_base is_cylinder _ (k; (U; (mU; idpath)))).
  Qed.

  (** A map into sequences is measurable when each coordinate is. *)
  Lemma measurable_into_seq_small `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{IsSigmaAlgebra X} (f : X -> nat -> A)
    (hf : forall k, IsMeasurableMap (fun x => f x k))
    : IsMeasurableMap f.
  Proof.
    assert (g : @IsMeasurableMap X _ _ (@measurable_seq A _) f).
    { refine (measurable_into_generated _ _ _). intros E [k [U [mU p]]]. destruct p.
      exact (hf k U mU). }
    intros E mE. exact (g E (fst (measurable_seq_small_iff E) mE)).
  Qed.
End Small.

(** Measurability of a set of sequences, and the measure property, read
    at another universe instance of the resized σ-algebra. Outside a
    section: a section variable would fix the universes of both sides,
    and the change of instance is their point. *)
Lemma measurable_seq_small_change `{lem : ExcludedMiddle} `{ua : Univalence}
    {A : Type} `{IsSigmaAlgebra A}
  (E : (nat -> A) -> HProp) (h : measurable_seq_small E)
  : measurable_seq_small E.
Proof.
  pose proof (fst (measurable_seq_small_iff E) h) as g.
  refine (generated_least _ _ E g). intros V [k [U [mU p]]]. destruct p.
  exact (measurable_seq_small_coord k U mU).
Qed.

Lemma ismeasure_seq_change `{lem : ExcludedMiddle} `{ua : Univalence} {A : Type} `{IsSigmaAlgebra A}
  (mu : ((nat -> A) -> HProp) -> ennreal) (h : IsMeasure (H := measurable_seq_small) mu)
  : IsMeasure (H := measurable_seq_small) mu.
Proof.
  snapply Build_IsMeasure.
  - exact emeasure_bot.
  - intros U mU dU.
    exact (emeasure_sigma_additive U (fun n => measurable_seq_small_change _ (mU n)) dU).
Qed.

Section Cons.
  Context {A : Type} `{IsSigmaAlgebra A}.

  Global Instance measurable_seq_cons `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsMeasurableMap (fun p : A * (nat -> A) => seq_cons (fst p) (snd p)).
  Proof.
    apply measurable_into_seq_small. intros [| j].
    - exact measurable_fst.
    - intros V mV. exact (measurable_snd _ (measurable_seq_small_coord j V mV)).
  Qed.
End Cons.

(** * 2. The finite products *)

Fixpoint seq_prod `{lem : ExcludedMiddle} `{ua : Univalence} {A : Type} `{Measurable A} (n : nat)
  (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (E : (nat -> A) -> HProp) : ennreal
  := match n with
     | 0%nat => pmeasure (dirac c) E
     | S n => lintegral (mu 0%nat) (fun x => seq_prod n (seq_tail mu) c (seq_section E x))
     end.

Example seq_prod_succ `{lem : ExcludedMiddle} `{ua : Univalence}
    {A : Type} `{Measurable A} (n : nat)
  (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (E : (nat -> A) -> HProp)
  : seq_prod (S n) mu c E
    = lintegral (mu 0%nat) (fun x => seq_prod n (seq_tail mu) c (seq_section E x))
  := idpath.

(** A probability measure: a measure of mass 1. *)
Definition IsMassOne `{ua : Univalence}
    {X : Type} `{Measurable X} (mu : (X -> HProp) -> ennreal) : Type
  := IsMeasure mu * (mu ⊤ = 1).

Section Products.
  Context {A : Type} `{IsSigmaAlgebra A}.

  Lemma mass_one_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{IsSigmaAlgebra X} (nu : (X -> HProp) -> ennreal)
    (hnu : IsMassOne nu) (V : X -> HProp) (mV : is_measurable V)
    : nu V <> infty.
  Proof.
    intros e. destruct hnu as [mnu tnu].
    pose proof (emeasure_mono nu V ⊤ mV measurable_top (fun _ _ => tt)) as h.
    rewrite e, tnu in h.
    exact (inl_ne_inr _ _ (infty_le _ h)).
  Qed.

  (** Against a measure of mass 1 the constant [1] integrates to [1]. *)
  Lemma lintegral_one_mass_one `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{IsSigmaAlgebra X} (nu : (X -> HProp) -> ennreal)
    (hnu : IsMassOne nu)
    : lintegral nu (fun _ => 1) = 1.
  Proof.
    destruct hnu as [mnu tnu].
    assert (k : {c1 : nonneg_real & (1 : ennreal) = inl c1}) by (eexists; reflexivity).
    destruct k as [c1 e1]. rewrite e1.
    refine (_ @ lintegral_indicator nu c1 ⊤ measurable_top @ _).
    { apply ap. apply path_forall. intros x.
      change (inl c1 = inl c1 * indicator ⊤ x + 0).
      rewrite ennreal_plus_zero_r, (indicator_in ⊤ x tt), ennreal_mult_one_r. reflexivity. }
    rewrite tnu, <- e1. exact ennreal_mult_one_r_one.
  Qed.

  (** Each step is the product measure carried along [(x, w) ↦ x :: w]. *)
  Lemma seq_prod_succ_pushforward `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (mu : nat -> (A -> HProp) -> ennreal)
    (c : nat -> A)
    : seq_prod (S n) mu c
      = epushforward (fun p : A * (nat -> A) => seq_cons (fst p) (snd p))
          (prod_measure (mu 0%nat) (seq_prod n (seq_tail mu) c)).
  Proof.
    reflexivity.
  Qed.

  Theorem ismassone_seq_prod `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A)
    (hmu : forall k, IsMassOne (mu k))
    : IsMassOne (seq_prod n mu c).
  Proof.
    revert mu hmu. induction n as [| n IH]; intros mu hmu.
    - split.
      + exact (ismeasure_pmeasure (dirac c)).
      + simpl. rewrite pmeasure_at, (dirac_in c ⊤ tt). exact of_real_one.
    - pose proof (IH (seq_tail mu) (fun k => hmu (S k))) as [mnu tnu].
      pose proof (fst (hmu 0%nat)).
      split.
      + apply ismeasure_seq_change.
        rewrite seq_prod_succ_pushforward.
        refine (ismeasure_epushforward _ _); [exact measurable_seq_cons |].
        pose proof (ismeasure_seq_change _ mnu) as mnu'.
        refine (ismeasure_prod_measure _ _ _).
        intros E mE.
        exact (measurable_section_measure _ (mass_one_finite _ (mnu', tnu)) E mE).
      + simpl.
        transitivity (lintegral (mu 0%nat) (fun _ => (1 : ennreal))).
        { apply ap. apply path_forall. intros x. exact tnu. }
        exact (lintegral_one_mass_one _ (hmu 0%nat)).
  Qed.

  Lemma ismeasure_seq_prod `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (mu : nat -> (A -> HProp) -> ennreal)
    (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
    : IsMeasure (seq_prod n mu c).
  Proof.
    exact (fst (ismassone_seq_prod n mu c hmu)).
  Qed.

  Theorem seq_prod_top `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A)
    (hmu : forall k, IsMassOne (mu k))
    : seq_prod n mu c ⊤ = 1.
  Proof.
    exact (snd (ismassone_seq_prod n mu c hmu)).
  Qed.
End Products.

(** * 3. Rectangles *)

(** [{ω : ω i ∈ B i, i < n}], by recursion on [n]. *)
Fixpoint seq_rect {A : Type} (B : nat -> A -> HProp) (n : nat) : (nat -> A) -> HProp
  := match n with
     | 0%nat => ⊤
     | S n => fun w => B 0%nat (w 0%nat) ⊓ seq_rect (seq_tail B) n (seq_tail w)
     end.

(** [Π_{i<n} f i]. *)
Fixpoint eprod_upto `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : nat -> ennreal) (n : nat) : ennreal
  := match n with
     | 0%nat => 1
     | S n => f 0%nat * eprod_upto (seq_tail f) n
     end.

Lemma seq_rect_iff {A : Type} (B : nat -> A -> HProp) (n : nat) (w : nat -> A)
  : seq_rect B n w <-> (forall i, (i < n)%nat -> B i (w i)).
Proof.
  revert B w. induction n as [| n IH]; intros B w; split.
  - intros _ i l. destruct (not_lt_zero_r _ l).
  - intros _. exact tt.
  - intros [b r] [| i] l; [exact b |].
    exact (fst (IH (seq_tail B) (seq_tail w)) r i (leq_pred' l)).
  - intros h. split; [exact (h 0%nat _) |].
    apply (snd (IH (seq_tail B) (seq_tail w))). intros i l. exact (h (S i) (leq_succ l)).
Qed.

Section Rectangles.
  Context {A : Type} `{IsSigmaAlgebra A}.

  Lemma measurable_seq_tail `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap (@seq_tail A).
  Proof.
    apply measurable_into_seq_small. intros k. exact (measurable_seq_small_coord (S k)).
  Qed.

  Lemma measurable_seq_rect `{lem : ExcludedMiddle} `{ua : Univalence}
      (B : nat -> A -> HProp) (mB : forall i, is_measurable (B i))
    (n : nat)
    : is_measurable (seq_rect B n).
  Proof.
    revert B mB. induction n as [| n IH]; intros B mB.
    - exact measurable_top.
    - exact (measurable_meet _ _ (measurable_seq_small_coord 0%nat _ (mB 0%nat))
               (measurable_seq_tail _ (IH (seq_tail B) (fun i => mB (S i))))).
  Qed.

  Theorem seq_prod_rect `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A)
    (hmu : forall k, IsMassOne (mu k)) (B : nat -> A -> HProp)
    (mB : forall i, is_measurable (B i))
    : seq_prod n mu c (seq_rect B n) = eprod_upto (fun i => mu i (B i)) n.
  Proof.
    revert mu hmu B mB. induction n as [| n IH]; intros mu hmu B mB.
    - exact (seq_prod_top 0%nat mu c hmu).
    - pose proof (fst (hmu 0%nat)).
      pose proof (ismassone_seq_prod n (seq_tail mu) c (fun k => hmu (S k))) as [mnu tnu].
      pose proof (ismeasure_seq_change _ mnu) as mnu'.
      pose proof (measurable_seq_rect (seq_tail B) (fun i => mB (S i)) n) as mR.
      change (prod_measure (mu 0%nat) (seq_prod n (seq_tail mu) c)
                (rect (B 0%nat) (seq_rect (seq_tail B) n))
              = mu 0%nat (B 0%nat) * eprod_upto (seq_tail (fun i => mu i (B i))) n).
      rewrite (prod_measure_rect (mu 0%nat) _ (B 0%nat) _ (mB 0%nat)
                 (mass_one_finite _ (mnu', tnu) _ mR)).
      apply ap. exact (IH (seq_tail mu) (fun k => hmu (S k)) (seq_tail B) (fun i => mB (S i))).
  Qed.
End Rectangles.

(** * 4. Sets that read finitely many coordinates *)

(** [E] reads only the coordinates below [n]. *)
Definition reads_below {A : Type} (n : nat) (E : (nat -> A) -> HProp) : Type
  := forall w w', (forall i, (i < n)%nat -> w i = w' i) -> E w -> E w'.

Lemma reads_below_section {A : Type} (n : nat) (E : (nat -> A) -> HProp)
  (hE : reads_below (S n) E) (x : A)
  : reads_below n (seq_section E x).
Proof.
  intros w w' h. apply hE. intros [| i] l; [reflexivity |]. exact (h i (leq_pred' l)).
Qed.

Section Consistency.
  Context {A : Type} `{IsSigmaAlgebra A}.

  (** On a set that reads only the coordinates below [n], every finite
      product with [m ≥ n] factors takes the value of the one with [n]. *)
  Theorem seq_prod_reads_below `{lem : ExcludedMiddle} `{ua : Univalence}
      (n m : nat) (l : (n <= m)%nat)
    (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
    (E : (nat -> A) -> HProp) (hE : reads_below n E)
    : seq_prod m mu c E = seq_prod n mu c E.
  Proof.
    revert m l mu hmu E hE. induction n as [| n IH]; intros m l mu hmu E hE.
    - destruct (LEM (E c) _) as [e | ne].
      + assert (p : E = ⊤).
        { apply path_subset; [intros w _; exact tt |].
          intros w _. exact (hE c w (fun i l' => Empty_rec (not_lt_zero_r _ l')) e). }
        rewrite p. exact (seq_prod_top m mu c hmu @ (seq_prod_top 0%nat mu c hmu)^).
      + assert (p : E = ⊥).
        { apply path_subset; [| intros w b; destruct b].
          intros w e'. exact (ne (hE w c (fun i l' => Empty_rec (not_lt_zero_r _ l')) e')). }
        rewrite p.
        pose proof (ismassone_seq_prod m mu c hmu) as [mm _].
        pose proof (ismassone_seq_prod 0%nat mu c hmu) as [m0 _].
        exact (emeasure_bot @ emeasure_bot^).
    - destruct m as [| m]; [destruct (not_lt_zero_r _ l) |].
      change (lintegral (mu 0%nat) (fun x => seq_prod m (seq_tail mu) c (seq_section E x))
              = lintegral (mu 0%nat) (fun x => seq_prod n (seq_tail mu) c (seq_section E x))).
      apply ap. apply path_forall. intros x.
      exact (IH m (leq_pred' l) (seq_tail mu) (fun k => hmu (S k)) _
               (reads_below_section n E hE x)).
  Qed.
End Consistency.

(** * 5. Examples *)

Example seq_section_at {A : Type} (E : (nat -> A) -> HProp) (x : A) (w : nat -> A)
  : seq_section E x w = E (seq_cons x w) := idpath.

Example seq_prod_zero `{lem : ExcludedMiddle} `{ua : Univalence} {A : Type} `{Measurable A}
  (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (E : (nat -> A) -> HProp)
  : seq_prod 0%nat mu c E = pmeasure (dirac c) E := idpath.

Example measurable_seq_small_cylinder `{lem : ExcludedMiddle} `{ua : Univalence} {A : Type}
  `{IsSigmaAlgebra A} (k : nat) (U : A -> HProp) (mU : is_measurable U)
  : measurable_seq_small (fun w : nat -> A => U (w k))
  := measurable_seq_small_coord k U mU.

Example ismassone_point_mass `{lem : ExcludedMiddle} `{ua : Univalence}
    {A : Type} `{IsSigmaAlgebra A}
  (mu : nat -> (A -> HProp) -> ennreal) (hmu : forall k, IsMassOne (mu k)) (c : nat -> A)
  : IsMassOne (pmeasure (dirac c))
  := ismassone_seq_prod 0%nat mu c hmu.

Example seq_rect_one {A : Type} (B : nat -> A -> HProp) (w : nat -> A)
  : seq_rect B 1 w = B 0%nat (w 0%nat) ⊓ ⊤ := idpath.

Example eprod_upto_two `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : nat -> ennreal) : eprod_upto f 2 = f 0%nat * (f 1%nat * 1)
  := idpath.

Example reads_below_coord {A : Type} (U : A -> HProp) (k : nat)
  : reads_below (S k) (fun w : nat -> A => U (w k)).
Proof. intros w w' h u. exact (transport U (h k (leq_refl _)) u). Qed.

Example seq_prod_rect_one `{lem : ExcludedMiddle} `{ua : Univalence} {A : Type} `{IsSigmaAlgebra A}
  (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
  (B : nat -> A -> HProp) (mB : forall i, is_measurable (B i))
  : seq_prod 1 mu c (seq_rect B 1) = mu 0%nat (B 0%nat) * 1
  := seq_prod_rect 1 mu c hmu B mB.
