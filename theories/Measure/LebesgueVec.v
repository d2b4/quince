(** Lebesgue measure on [R]ⁿ. [lebesgue_vec n] is defined by recursion
    on [n]: on [Fin 0 -> R], which has one point, it is the unit mass
    [vec_point_mass]; on [Fin n.+1 -> R] it is the image under
    [vec_snoc] of the product of [lebesgue_vec n] and Lebesgue measure on
    [R]. Each is a measure on VecSigma's σ-algebra, by
    ProductSigmaFinite's product with a σ-finite factor, [R] being
    exhausted by the intervals [[-(k+1), k+1]]. The preimage of a box
    under [vec_snoc] is a rectangle, so a box gets the product of its
    side lengths ([lebesgue_vec_box]), and the cubes [[-(k+1), k+1]]ⁿ
    exhaust [lebesgue_vec n]. The unit mass is the image of Lebesgue
    measure on [[0, 1]] under the constant map, which makes it a
    measure without a separate proof.

    Original; Tao, *An Introduction to Measure Theory* (2011),
    Exercise 1.2.22 (ii), p. 41, and Example 1.7.13, p. 199, of the
    preliminary version, for the construction: there Lebesgue measure
    on [R^(d+d')] agrees with the product of those on [R^d] and [R^d']
    on products of Lebesgue sets; here that product, at [d' = 1] on
    Borel sets, defines [lebesgue_vec (S n)], and what is proved is
    that it is a measure and gives a box the product of its sides.

    Contents:
    1. The unit mass on [Fin 0 -> R]
    2. Lebesgue measure on [R]ⁿ
    3. Boxes
    4. Exhaustions
    5. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin Operations Notations Orders HPropLattice Subsets
  OrderedSquares Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Topology Require Import CompactInterval CompactBox.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ProductSigma ExtendedReal ExtendedSeries ExtendedToReal Measure SigmaFinite
  ProductMeasure ProductSigmaFinite ChangeOfVariables LebesgueBorel VecSigma.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

(** * 1. The unit mass on [Fin 0 -> R] *)

Definition vec_zero : Fin 0 -> R := fun i => Empty_rec i.

Definition vec_point_mass `{lem : ExcludedMiddle} `{ua : Univalence}
    (E : (Fin 0 -> R) -> HProp) : ennreal
  := match LEM (E vec_zero) _ with inl _ => 1 | inr _ => 0 end.

Section LebesgueVec.

  Context `{HasTrChoice 0 nat}.

  Lemma vec_point_mass_in `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : (Fin 0 -> R) -> HProp) (e : E vec_zero) : vec_point_mass E = 1.
  Proof.
    unfold vec_point_mass. destruct (LEM (E vec_zero) _) as [_ | ne]; [reflexivity | destruct (ne e)].
  Qed.

  Lemma vec_point_mass_out `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : (Fin 0 -> R) -> HProp) (ne : ~ E vec_zero)
    : vec_point_mass E = 0.
  Proof.
    unfold vec_point_mass. destruct (LEM (E vec_zero) _) as [e | _]; [destruct (ne e) | reflexivity].
  Qed.

  Lemma measurable_const_vec_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasurableMap (fun _ : R => vec_zero).
  Proof.
    intros V mV. destruct (LEM (V vec_zero) _) as [v | v].
    - exact (measurable_ext ⊤ _ (fun _ _ => v) (fun _ _ => tt) measurable_top).
    - refine (measurable_ext ⊥ _ (fun _ e => Empty_rec e) _ measurable_bot).
      intros x w. exact (v w).
  Qed.

  (** The unit mass is Lebesgue measure on [[0, 1]] pushed to the point. *)
  Lemma vec_point_mass_pushforward `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : (Fin 0 -> R) -> HProp)
    : vec_point_mass E
      = epushforward (fun _ : R => vec_zero) (restrict lebesgue (closed_interval 0 1)) E.
  Proof.
    rewrite epushforward_at, restrict_at.
    destruct (LEM (E vec_zero) _) as [e | ne].
    - rewrite (vec_point_mass_in E e).
      refine (_ @ ap lebesgue (path_subset _ _ (fun t h => (e, h)) (fun t h => snd h))).
      rewrite (lebesgue_closed_interval 0 1 (Rlt_le_incl _ _ Rlt_0_1)).
      rewrite (of_real_fin _ (sub_nonneg_of_le _ _ (Rlt_le_incl _ _ Rlt_0_1))).
      apply path_fin. cring_paths.
    - rewrite (vec_point_mass_out E ne).
      refine ((emeasure_bot (mu := lebesgue))^ @ ap lebesgue _).
      apply path_subset; [intros t [] | intros t h; exact (ne (fst h))].
  Qed.

  Global Instance ismeasure_vec_point_mass `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasure vec_point_mass.
  Proof.
    refine (transport IsMeasure (path_forall _ _ vec_point_mass_pushforward)^ _).
    pose proof measurable_const_vec_zero.
    pose proof (ismeasure_restrict lebesgue (closed_interval 0 1) (borel_closed_interval 0 1)).
    exact (ismeasure_epushforward (fun _ : R => vec_zero) _).
  Qed.

  (** * 2. Lebesgue measure on [R]ⁿ *)

  Fixpoint lebesgue_vec `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : ((Fin n -> R) -> HProp) -> ennreal
    := match n with
       | O => vec_point_mass
       | S n => epushforward vec_snoc (prod_measure (lebesgue_vec n) lebesgue)
       end.

  (** Lebesgue measure on [R] is exhausted by the intervals [[-(k+1), k+1]]. *)
  Lemma real_nat_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : merely {N : nat & ((- INR N ≤ t) * (t ≤ INR N))%type}.
  Proof.
    pose proof (archimedes t) as h1. pose proof (archimedes (- t)) as h2.
    strip_truncations. destruct h1 as [N1 h1], h2 as [N2 h2].
    refine (tr ((N1 + N2)%nat; _)). rewrite INR_add.
    pose proof (INR_nonneg N1). pose proof (INR_nonneg N2).
    split; linarith.
  Qed.

  Lemma nat_bound_weaken `{lem : ExcludedMiddle} `{ua : Univalence}
      (N M : nat) (p : (N <= M)%nat) (t : R)
    (h : ((- INR N ≤ t) * (t ≤ INR N))%type)
    : ((- INR M ≤ t) * (t ≤ INR M))%type.
  Proof. pose proof (INR_le N M p). destruct h. split; linarith. Qed.

  Definition exhaustion_lebesgue `{lem : ExcludedMiddle} `{ua : Univalence} : Exhaustion lebesgue.
  Proof.
    snapply Build_Exhaustion.
    - exact (fun k => closed_interval (- INR (S k)) (INR (S k))).
    - intros k. exact (borel_closed_interval _ _).
    - intros k t h. exact (nat_bound_weaken (S k) (S (S k)) (leq_succ_r (leq_refl _)) t h).
    - intros t. pose proof (real_nat_bound t) as h. strip_truncations. destruct h as [N h].
      exact (tr (N; nat_bound_weaken N (S N) (leq_succ_r (leq_refl _)) t h)).
    - intros k. rewrite lebesgue_closed_interval; [exact (of_real_ne_infty _) |].
      pose proof (INR_nonneg (S k)). linarith.
  Defined. (* data: its sets are computed with *)

  Global Instance ismeasure_lebesgue_vec `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : IsMeasure (lebesgue_vec n).
  Proof.
    induction n as [| n IH].
    - exact ismeasure_vec_point_mass.
    - pose proof (ismeasure_prod_measure_sf (lebesgue_vec n) lebesgue exhaustion_lebesgue).
      exact (ismeasure_epushforward (H := measurable_prod) vec_snoc
               (IsMeasurableMap0 := measurable_vec_snoc n) _ (IsMeasure0 := X)).
  Qed.

  (** * 3. Boxes *)

  Lemma prod_fin_nonneg `{ua : Univalence}
      (n : nat) (f : Fin n -> R) (h : forall i, 0 ≤ f i) : 0 ≤ prod_fin n f.
  Proof.
    induction n as [| n IH].
    - exact (Rlt_le_incl _ _ Rlt_0_1).
    - exact (Rmult_le_pos _ _ (IH _ (fun i => h (inl i))) (h (inr tt))).
  Qed.

  (** A box has the product of its side lengths. *)
  Theorem lebesgue_vec_box `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (a b : Fin n -> R) (hab : forall i, a i ≤ b i)
    : lebesgue_vec n (vec_box a b) = of_real (prod_fin n (fun i => b i - a i)).
  Proof.
    induction n as [| n IH].
    - change (vec_point_mass (vec_box a b) = of_real 1).
      rewrite (vec_point_mass_in _ (fun i => Empty_rec i)).
      rewrite (of_real_fin _ (Rlt_le_incl _ _ Rlt_0_1)). apply path_fin. reflexivity.
    - change (prod_measure (lebesgue_vec n) lebesgue (preimage vec_snoc (vec_box a b))
              = of_real (prod_fin n (fun i => b (inl i) - a (inl i)) * (b (inr tt) - a (inr tt)))).
      rewrite vec_box_snoc.
      rewrite (prod_measure_rect_sf (lebesgue_vec n) lebesgue exhaustion_lebesgue _ _
                 (measurable_vec_box n _ _) (borel_closed_interval _ _)).
      rewrite (IH _ _ (fun i => hab (inl i))), (lebesgue_closed_interval _ _ (hab (inr tt))).
      apply of_real_mult_nonneg.
      apply prod_fin_nonneg. intros i. exact (sub_nonneg_of_le _ _ (hab (inl i))).
  Qed.

  (** * 4. Exhaustions *)

  Definition vec_cube `{ua : Univalence} (n k : nat) : (Fin n -> R) -> HProp
    := vec_box (fun _ => - INR (S k)) (fun _ => INR (S k)).

  Lemma vec_nat_bound `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (x : Fin n -> R)
    : merely {N : nat & forall i, ((- INR N ≤ x i) * (x i ≤ INR N))%type}.
  Proof.
    induction n as [| n IH].
    - exact (tr (0%nat; fun i => Empty_rec i)).
    - pose proof (IH (fun i => x (inl i))) as h1. pose proof (real_nat_bound (x (inr tt))) as h2.
      strip_truncations. destruct h1 as [N1 h1], h2 as [N2 h2].
      refine (tr ((N1 + N2)%nat; _)). intros [i | []].
      + exact (nat_bound_weaken N1 _ (leq_add_r N1 N2) _ (h1 i)).
      + exact (nat_bound_weaken N2 _ (leq_add_l N2 N1) _ h2).
  Qed.

  (** The cubes [[-(k+1), k+1]]ⁿ exhaust [lebesgue_vec n]. *)
  Definition exhaustion_lebesgue_vec `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : Exhaustion (lebesgue_vec n).
  Proof.
    snapply Build_Exhaustion.
    - exact (vec_cube n).
    - intros k. exact (measurable_vec_box n _ _).
    - intros k x h i. exact (nat_bound_weaken (S k) (S (S k)) (leq_succ_r (leq_refl _)) _ (h i)).
    - intros x. pose proof (vec_nat_bound n x) as h. strip_truncations. destruct h as [N h].
      exact (tr (N; fun i => nat_bound_weaken N (S N) (leq_succ_r (leq_refl _)) _ (h i))).
    - intros k. unfold vec_cube. rewrite lebesgue_vec_box; [exact (of_real_ne_infty _) |].
      intros i. pose proof (INR_nonneg (S k)). linarith.
  Defined. (* data: its sets are computed with *)

End LebesgueVec.

(** * 5. Examples *)

Example vec_point_mass_top `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
  : vec_point_mass ⊤ = 1 := vec_point_mass_in ⊤ tt.

Example lebesgue_vec_succ `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  (E : (Fin n.+1 -> R) -> HProp)
  : lebesgue_vec n.+1 E
    = prod_measure (lebesgue_vec n) lebesgue (fun p => E (vec_snoc p)) := idpath.

Example vec_cube_origin `{lem : ExcludedMiddle} `{ua : Univalence}
    (n k : nat) : vec_cube n k (fun _ => 0).
Proof. intros i. pose proof (INR_nonneg (S k)). split; linarith. Qed.
