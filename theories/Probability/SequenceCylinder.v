(** The algebra of cylinders of sequences and its finitely additive mass.
    A cylinder is a measurable set of sequences [nat -> A] that reads only
    the coordinates below some [n] ([is_seq_cylinder]); the cylinders form
    an algebra of sets ([issetalgebra_seq_cylinder]). For measures [μ k]
    of mass 1 and a tail [c], [seq_cyl_mass μ c E] is the value every
    [seq_prod m μ c E] with [m] at least such an [n] takes
    (Probability/SequenceProduct's [seq_prod_reads_below]): it equals
    [seq_prod n μ c E] for any [n] [E] reads below ([seq_cyl_mass_eq]),
    so it is finitely additive and monotone on cylinders, of mass 1, and
    gives the rectangle [{ω : ω i ∈ B i, i < n}] the mass
    [Π_{i<n} μ i (B i)]. On a cylinder it is the integral of its mass
    along the sections at the first coordinate ([seq_cyl_mass_section]),
    the step the continuity at [∅] of Probability/SequenceContinuity
    takes.

    Original.

    Contents:
    1. Cylinders
    2. The algebra of cylinders
    3. The mass of a cylinder
    4. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Orders Subsets NatSeq.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal ExtendedSupSet Measure Integral
  SetAlgebra ProductSigma.
From Quince.Probability Require Import SequenceProduct.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_seq_small.

(** * 1. Cylinders *)

Lemma reads_below_mono {A : Type} (n m : nat) (l : (n <= m)%nat) (E : (nat -> A) -> HProp)
  (hE : reads_below n E)
  : reads_below m E.
Proof.
  intros w w' h. apply hE. intros i li. exact (h i (lt_lt_leq_trans li l)).
Qed.

Lemma reads_below_sym {A : Type} (n : nat) (E : (nat -> A) -> HProp) (hE : reads_below n E)
  (w w' : nat -> A) (h : forall i, (i < n)%nat -> w i = w' i)
  : E w' -> E w.
Proof.
  apply hE. intros i l. exact (h i l)^.
Qed.

(** A measurable set of sequences reading only finitely many coordinates. *)
Definition is_seq_cylinder `{lem : ExcludedMiddle} `{Funext} {A : Type} `{Measurable A}
  (E : (nat -> A) -> HProp) : Type
  := measurable_seq_small E * merely {n : nat & reads_below n E}.

(** * 2. The algebra of cylinders *)

Section Algebra.
  Context {A : Type} `{IsSigmaAlgebra A}.

  Global Instance issetalgebra_seq_cylinder `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsSetAlgebra (is_seq_cylinder (A := A)).
  Proof.
    snapply Build_IsSetAlgebra.
    - intros U. pose proof (@measurable_hprop _ _ issigmaalgebra_seq_small U). exact _.
    - refine (@measurable_bot _ _ issigmaalgebra_seq_small, tr (0%nat; _)).
      intros w w' _ b. destruct b.
    - intros U V [mU rU] c.
      refine (@measurable_complement_of _ _ issigmaalgebra_seq_small U V mU c, _).
      refine (Trunc_functor (-1) _ rU). intros [n hU]. refine (n; _).
      intros w w' h v. apply (snd (c w')). intros u.
      exact (fst (c w) v (reads_below_sym n U hU w w' h u)).
    - intros U V [mU rU] [mV rV].
      refine (@measurable_join _ _ issigmaalgebra_seq_small _ U V mU mV, _).
      strip_truncations. destruct rU as [n hU], rV as [m hV]. refine (tr ((n + m)%nat; _)).
      intros w w' h u. strip_truncations. apply tr. destruct u as [u | v].
      + exact (inl (reads_below_mono n (n + m) (leq_add_r _ _) U hU w w' h u)).
      + exact (inr (reads_below_mono m (n + m) (leq_add_l _ _) V hV w w' h v)).
  Qed.

  Lemma seq_cylinder_rect `{lem : ExcludedMiddle} `{ua : Univalence}
      (B : nat -> A -> HProp) (mB : forall i, is_measurable (B i)) (n : nat)
    : is_seq_cylinder (seq_rect B n).
  Proof.
    refine (measurable_seq_rect B mB n, tr (n; _)). intros w w' h r.
    apply (snd (seq_rect_iff B n w')). intros i l.
    exact (transport (B i) (h i l) (fst (seq_rect_iff B n w) r i l)).
  Qed.

  (** The section of a cylinder at the first coordinate is one. *)
  Lemma seq_cylinder_section `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : (nat -> A) -> HProp) (cE : is_seq_cylinder E) (x : A)
    : is_seq_cylinder (seq_section E x).
  Proof.
    destruct cE as [mE rE]. refine (_, _).
    - exact (measurable_section_l (fun p : A * (nat -> A) => E (seq_cons (fst p) (snd p)))
               (measurable_seq_cons E mE) x).
    - refine (Trunc_functor (-1) _ rE). intros [n hE]. refine (n; _).
      exact (reads_below_section n E (reads_below_mono n (S n) (leq_succ_r (leq_refl n)) E hE) x).
  Qed.
End Algebra.

(** * 3. The mass of a cylinder *)

(** The value of the finite products with enough factors. *)
Definition seq_cyl_mass `{lem : ExcludedMiddle} `{ua : Univalence} {A : Type} `{Measurable A}
  (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (E : (nat -> A) -> HProp) : ennreal
  := sup_set (fun a => merely {n : nat & (reads_below n E * (a = seq_prod n mu c E))%type}).

Section Mass.

  Theorem seq_cyl_mass_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} {H : Measurable A} `{H0 : !IsSigmaAlgebra A} (mu : nat -> (A -> HProp) -> ennreal)
      (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
      (n : nat) (E : (nat -> A) -> HProp) (hE : reads_below n E)
    : seq_cyl_mass mu c E = seq_prod n mu c E.
  Proof.
    apply (antisymmetry (≤)).
    - apply sup_set_le. intros a r. strip_truncations. destruct r as [m [hm p]]. rewrite p.
      refine (transport (fun t => t ≤ _) (seq_prod_reads_below m (m + n) (leq_add_r _ _)
                mu c hmu E hm) _).
      rewrite (seq_prod_reads_below n (m + n) (leq_add_l _ _) mu c hmu E hE).
      exact (reflexivity _).
    - exact (le_sup_set _ _ (tr (n; (hE, idpath)))).
  Qed.

  Lemma seq_cyl_mass_top `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} {H : Measurable A} `{H0 : !IsSigmaAlgebra A} (mu : nat -> (A -> HProp) -> ennreal)
      (c : nat -> A) (hmu : forall k, IsMassOne (mu k)) : seq_cyl_mass mu c ⊤ = 1.
  Proof.
    refine (seq_cyl_mass_eq mu c hmu 0%nat ⊤ (fun _ _ _ t => t) @ _).
    exact (seq_prod_top 0%nat mu c hmu).
  Qed.

  Theorem seq_cyl_mass_join `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} {H : Measurable A} `{H0 : !IsSigmaAlgebra A} (mu : nat -> (A -> HProp) -> ennreal)
      (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
      (U V : (nat -> A) -> HProp) (cU : is_seq_cylinder U)
    (cV : is_seq_cylinder V) (d : forall w, U w -> V w -> Empty)
    : seq_cyl_mass mu c (U ⊔ V) = seq_cyl_mass mu c U + seq_cyl_mass mu c V.
  Proof.
    destruct cU as [mU rU], cV as [mV rV]. strip_truncations.
    destruct rU as [n hU], rV as [m hV].
    pose proof (ismeasure_seq_prod (n + m) mu c hmu).
    pose proof (reads_below_mono n (n + m) (leq_add_r _ _) U hU) as hU'.
    pose proof (reads_below_mono m (n + m) (leq_add_l _ _) V hV) as hV'.
    assert (hJ : reads_below (n + m) (U ⊔ V)).
    { intros w w' h u. strip_truncations. apply tr. destruct u as [u | v];
        [exact (inl (hU' w w' h u)) | exact (inr (hV' w w' h v))]. }
    rewrite (seq_cyl_mass_eq mu c hmu _ _ hJ), (seq_cyl_mass_eq mu c hmu _ _ hU'), (seq_cyl_mass_eq mu c hmu _ _ hV').
    exact (emeasure_join _ U V mU mV d).
  Qed.

  Theorem seq_cyl_mass_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} {H : Measurable A} `{H0 : !IsSigmaAlgebra A} (mu : nat -> (A -> HProp) -> ennreal)
      (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
      (U V : (nat -> A) -> HProp) (cU : is_seq_cylinder U)
    (cV : is_seq_cylinder V) (p : subset U V)
    : seq_cyl_mass mu c U ≤ seq_cyl_mass mu c V.
  Proof.
    destruct cU as [mU rU], cV as [mV rV]. strip_truncations.
    destruct rU as [n hU], rV as [m hV].
    pose proof (ismeasure_seq_prod (n + m) mu c hmu).
    rewrite (seq_cyl_mass_eq mu c hmu _ _ (reads_below_mono n (n + m) (leq_add_r _ _) U hU)),
      (seq_cyl_mass_eq mu c hmu _ _ (reads_below_mono m (n + m) (leq_add_l _ _) V hV)).
    exact (emeasure_mono _ U V mU mV p).
  Qed.

  Theorem seq_cyl_mass_rect `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} {H : Measurable A} `{H0 : !IsSigmaAlgebra A} (mu : nat -> (A -> HProp) -> ennreal)
      (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
      (B : nat -> A -> HProp) (mB : forall i, is_measurable (B i))
    (n : nat)
    : seq_cyl_mass mu c (seq_rect B n) = eprod_upto (fun i => mu i (B i)) n.
  Proof.
    pose proof (seq_cylinder_rect B mB n) as [_ r].
    refine (seq_cyl_mass_eq mu c hmu n _ _ @ seq_prod_rect n mu c hmu B mB).
    intros w w' h q. apply (snd (seq_rect_iff B n w')). intros i l.
    exact (transport (B i) (h i l) (fst (seq_rect_iff B n w) q i l)).
  Qed.
End Mass.

(** The mass of a cylinder is the integral of the masses of its sections
    at the first coordinate, under the shifted measures. *)
Theorem seq_cyl_mass_section `{lem : ExcludedMiddle} `{ua : Univalence}
    {A : Type} `{IsSigmaAlgebra A}
  (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
  (n : nat) (E : (nat -> A) -> HProp) (hE : reads_below n E)
  : seq_cyl_mass mu c E
    = lintegral (mu 0%nat) (fun x => seq_cyl_mass (seq_tail mu) c (seq_section E x)).
Proof.
  pose proof (reads_below_mono n (S n) (leq_succ_r (leq_refl n)) E hE) as hE'.
  refine (seq_cyl_mass_eq mu c hmu (S n) E hE' @ _). simpl. apply ap. apply path_forall.
  intros x. symmetry.
  exact (seq_cyl_mass_eq (seq_tail mu) c (fun k => hmu (S k)) n _ (reads_below_section n E hE' x)).
Qed.

(** * 4. Examples *)

Example is_seq_cylinder_at `{lem : ExcludedMiddle} `{Funext} {A : Type} `{Measurable A}
  (E : (nat -> A) -> HProp)
  : is_seq_cylinder E = (measurable_seq_small E * merely {n : nat & reads_below n E})%type
  := idpath.

Example seq_cyl_mass_coord `{lem : ExcludedMiddle} `{ua : Univalence} {A : Type} `{IsSigmaAlgebra A}
  (mu : nat -> (A -> HProp) -> ennreal) (c : nat -> A) (hmu : forall k, IsMassOne (mu k))
  (B : nat -> A -> HProp) (mB : forall i, is_measurable (B i))
  : seq_cyl_mass mu c (seq_rect B 1) = mu 0%nat (B 0%nat) * 1
  := seq_cyl_mass_rect mu c hmu B mB 1.
