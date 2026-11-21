(** Durrett's form of the Carathéodory extension theorem. Let [C] be a
    semialgebra holding [⊥] and [μ] a set function on it with
    [μ ⊥ = 0], (i) additive over a member's finite disjoint splits into
    members ([FinitelyAdditive]), and (ii) at most the sum over a
    member's countable disjoint splits into members
    ([DisjointSubadditive]). Then [μ] is a pre-measure on [C]
    ([ispremeasure_semialgebra]): the sum over the first [n] pieces of
    a split is at most [μ] of the member, since with the finite
    disjoint union of what is left they make a finite split
    ([semialgebra_sum_le]). Measure/SemiringSubadditive then gives the
    extension [hk_outer C μ], a measure on the σ-algebra [C] generates.
    On the algebra of finite disjoint unions of Measure/SemialgebraAlgebra
    it is a pre-measure, and the only one agreeing with [μ] on [C]
    ([semialgebra_extension_algebra]); when it is σ-finite there, it is
    the only measure on the generated σ-algebra agreeing with [μ] on [C]
    ([semialgebra_extension]), by Measure/SigmaFiniteCover.

    Original, following Durrett, *Probability: Theory and Examples*
    (5th edition, version of 11 January 2019), section 1.1,
    Theorem 1.1.9, p. 5: if [S] is a semialgebra and [μ] on [S] has
    [μ(∅) = 0], (i) and (ii), then [μ] has a unique extension [μ̄]
    that is a measure on the algebra [S̄] [S] generates; if [μ̄] is
    σ-finite there is a unique extension [ν] that is a measure on
    [σ(S)]. Durrett defines [μ̄] by sums over the pieces and proves
    its countable additivity in appendix A.1; here [μ̄] is the outer
    measure of Measure/HahnKolmogorov, already a measure on [σ(S)], and
    the theorem's two uniqueness claims are proved for it. Durrett's
    semialgebra need not hold [∅], which here is a hypothesis, and the
    existence on [σ(S)] does not use σ-finiteness. Lemma 1.1.10 is not
    stated; [semialgebra_sum_le] is the monotonicity [μ̄(A) ≤ μ̄(B)] its
    proof begins with, for [A] a finite disjoint union of members inside
    a member [B].

    Contents:
    1. Conditions (i) and (ii)
    2. A pre-measure on the semialgebra
    3. The extension to the algebra
    4. The extension to the σ-algebra

    Layer: Measure.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets RangeSum
  Projective SeqApp.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated FiniteMeasure ExtendedReal
  ExtendedSup ExtendedSeries Measure SetAlgebra HahnKolmogorov SetSemiring SemiringSubadditive
  SigmaFiniteCover SetSemialgebra SemialgebraAlgebra.

Local Open Scope hierarchy_scope.

(** * 1. Conditions (i) and (ii) *)

(** Durrett's (i): [μ S = Σᵢ μ(Sᵢ)] when [S] is a finite disjoint union of members [Sᵢ]. *)
Definition FinitelyAdditive `{ua : Univalence} {X : Type} (C : (X -> HProp) -> Type)
  (mu : (X -> HProp) -> ennreal) : Type
  := forall (S : X -> HProp) (N : nat) (D : nat -> X -> HProp),
     C S -> IsFiniteUnion C S N D -> mu S = sum_range (fun n => mu (D n)) N.

(** Durrett's (ii): [μ S ≤ Σᵢ μ(Sᵢ)] when [S] is a countable disjoint union of members [Sᵢ]. *)
Definition DisjointSubadditive `{lem : ExcludedMiddle} `{ua : Univalence}
  {X : Type} (C : (X -> HProp) -> Type)
  (mu : (X -> HProp) -> ennreal) : Type
  := forall (S : X -> HProp) (D : nat -> X -> HProp),
     C S -> (forall n, C (D n)) -> Disjoint D -> (forall x, sup D x <-> S x)
     -> mu S ≤ esum (fun n => mu (D n)).

(** The zero set function on all subsets has both. *)
Example finitely_additive_zero `{ua : Univalence} {X : Type}
  : FinitelyAdditive (fun _ : X -> HProp => Unit) (fun _ => 0).
Proof.
  intros S N D _ _. induction N as [| N IH]; [reflexivity |].
  exact ((ennreal_plus_zero_l 0)^ @ ap (fun w => w + 0) IH).
Qed.

Example disjoint_subadditive_zero `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type}
  : DisjointSubadditive (fun _ : X -> HProp => Unit) (fun _ => 0).
Proof. intros S D _ _ _ _. exact (zero_le _). Qed.

Section Extension.

  Context {X : Type} (C : (X -> HProp) -> Type)
    `{!IsSetSemialgebra C} (b : C ⊥) (mu : (X -> HProp) -> ennreal) (mu_bot : mu ⊥ = 0).

  #[local] Instance issetalgebra_fdu `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsSetAlgebra (finite_disjoint_unions C)
    := issetalgebra_finite_disjoint_unions C b.

  (** * 2. A pre-measure on the semialgebra *)

  (** The first [n] terms of a disjoint sequence of members, then [⊥]. *)
  Lemma isfiniteunion_prefix (D : nat -> X -> HProp) (sD : forall k, C (D k)) (dD : Disjoint D)
    (n : nat)
    : IsFiniteUnion C (sup (seq_app n D (fun _ => ⊥))) n (seq_app n D (fun _ => ⊥)).
  Proof.
    refine (_, _, _, fun x => (idmap, idmap)).
    - intro k. destruct (seq_app_cases n D (fun _ => ⊥) k) as [[_ p] | [j [_ p]]]; rewrite p;
        [exact (sD k) | exact b].
    - intros k l x u v.
      destruct (seq_app_cases n D (fun _ => ⊥) k) as [[_ p] | [j [_ p]]]; rewrite p in u; [| destruct u].
      destruct (seq_app_cases n D (fun _ => ⊥) l) as [[_ p'] | [j [_ p']]]; rewrite p' in v; [| destruct v].
      exact (dD k l x u v).
    - intros k l. destruct (seq_app_cases n D (fun _ => ⊥) k) as [[l' _] | [j [_ p]]]; [| exact p].
      destruct (lt_irrefl _ (leq_trans l' l)).
  Qed.

  (** Disjoint members inside a member: the first [n] of them and the
      finite disjoint union of what is left split the member. *)
  Theorem semialgebra_sum_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (add : FinitelyAdditive C mu) (S : X -> HProp) (sS : C S) (D : nat -> X -> HProp)
    (sD : forall k, C (D k)) (dD : Disjoint D) (c : subset (sup D) S) (n : nat)
    : sum_range (fun k => mu (D k)) n ≤ mu S.
  Proof.
    set (D' := seq_app n D (fun _ => ⊥)).
    pose proof (isfiniteunion_prefix D sD dD n) as fD'.
    assert (fT : finite_disjoint_unions C (S ⊓ complement (sup D'))).
    { exact (setalg_diff _ _ _ (finite_disjoint_unions_member C b S sS)
               (tr (n; (D'; fD')))). }
    refine (Trunc_rec _ fT). intros [M [E fE]].
    pose proof (isfiniteunion_app C _ _ n M D' E fD' fE (fun x u w => snd w u)) as fG.
    assert (eS : forall x, (sup D' ⊔ (S ⊓ complement (sup D'))) x <-> S x).
    { intro x. split.
      - intro w. strip_truncations. destruct w as [w | w]; [| exact (fst w)].
        strip_truncations. destruct w as [k w].
        destruct (seq_app_cases n D (fun _ => ⊥) k) as [[_ p] | [j [_ p]]];
          unfold D' in w; rewrite p in w; [exact (c x (tr (k; w))) | destruct w].
      - intro s. destruct (LEM (sup D' x) _) as [w | nw]; [exact (tr (inl w)) | exact (tr (inr (s, nw)))]. }
    destruct fG as [[[sG dG] zG] eG].
    refine (transport (fun t => _ ≤ t) (add S _ _ sS (sG, dG, zG, fun x => iff_compose (eG x) (eS x)))^ _).
    refine (transport (fun t => _ ≤ sum_range _ t) (nat_add_comm M n) _).
    refine (transport (fun t => t ≤ _) _ (increasing_add _ (sum_range_increasing _) M n)).
    apply sum_range_ext. intros k l.
    exact (ap mu (seq_app_left n D' E k l @ seq_app_left n D _ k l)).
  Qed.

  (** (i) and (ii) make [μ] countably additive on [C]. *)
  Theorem ispremeasure_semialgebra `{lem : ExcludedMiddle} `{ua : Univalence}
    (add : FinitelyAdditive C mu) (sub : DisjointSubadditive C mu) : IsPreMeasure C mu.
  Proof.
    snapply Build_IsPreMeasure; [exact mu_bot |].
    intros E sE dE sS. refine (fun n => semialgebra_sum_le add _ sS E sE dE (fun _ w => w) n, _).
    intros t h. refine (transitivity (sub _ E sS sE dE (fun x => (idmap, idmap))) _).
    exact (esum_le _ t h).
  Qed.

  #[local] Instance issetsemiring_C `{ua : Univalence}
    : IsSetSemiring C := issetsemiring_semialgebra C b.

  (** * 3. The extension to the algebra *)

  Lemma fdu_generated `{ua : Univalence} (U : X -> HProp) (fU : finite_disjoint_unions C U)
    : measurable_generated C U.
  Proof.
    pose proof (issigmaalgebra_generated C).
    strip_truncations. destruct fU as [N [D [[[sD _] _] eD]]].
    refine (transport (measurable_generated C) (path_subset _ _ (fun x => fst (eD x)) (fun x => snd (eD x))) _).
    exact (measurable_sup _ (fun n => generated_base C _ (sD n))).
  Qed.

  Lemma ispremeasure_fdu `{ua : Univalence}
    (nu : (X -> HProp) -> ennreal) (m : IsMeasure (X := X) (H := (measurable_generated C)) nu)
    : IsPreMeasure (finite_disjoint_unions C) nu.
  Proof.
    pose proof (issigmaalgebra_generated C).
    snapply Build_IsPreMeasure; [exact (emeasure_bot (H := measurable_generated C) (mu := nu) (IsMeasure := m)) |].
    intros E fE dE _.
    exact (emeasure_sigma_additive (H := measurable_generated C) (mu := nu) (IsMeasure := m) E (fun n => fdu_generated _ (fE n)) dE).
  Qed.

  (** Two pre-measures on the algebra agreeing with [μ] on [C] agree. *)
  Lemma premeasure_fdu_unique `{lem : ExcludedMiddle} `{ua : Univalence}
    (nu1 nu2 : (X -> HProp) -> ennreal)
    `{!IsPreMeasure (finite_disjoint_unions C) nu1} `{!IsPreMeasure (finite_disjoint_unions C) nu2}
    (a1 : forall S, C S -> nu1 S = mu S) (a2 : forall S, C S -> nu2 S = mu S)
    (U : X -> HProp) (fU : finite_disjoint_unions C U)
    : nu1 U = nu2 U.
  Proof.
    strip_truncations. destruct fU as [N [D [[[sD dD] zD] eD]]].
    destruct (path_subset _ _ (fun x => fst (eD x)) (fun x => snd (eD x))).
    pose (fD := fun n => finite_disjoint_unions_member C b (D n) (sD n)).
    pose (fS := tr (N; (D; (sD, dD, zD, fun x => (idmap, idmap)))) : finite_disjoint_unions C (sup D)).
    refine ((sup_seq_of_is_sup _ _ (premeasure_sigma_additive (mu0 := nu1) D fD dD fS))^ @ _
            @ sup_seq_of_is_sup _ _ (premeasure_sigma_additive (mu0 := nu2) D fD dD fS)).
    apply ap, ap, path_forall. intro n. exact (a1 _ (sD n) @ (a2 _ (sD n))^).
  Qed.

  Context `{HasTrChoice 0 nat}.

  (** Durrett's Theorem 1.1.9, first part: [μ̄] a pre-measure on the
      algebra of finite disjoint unions, extending [μ], and the only one. *)
  Theorem semialgebra_extension_algebra `{lem : ExcludedMiddle} `{ua : Univalence}
    (add : FinitelyAdditive C mu) (sub : DisjointSubadditive C mu)
    : (IsPreMeasure (finite_disjoint_unions C) (hk_outer C mu)
       * (forall S, C S -> hk_outer C mu S = mu S)
       * (forall nu, IsPreMeasure (finite_disjoint_unions C) nu -> (forall S, C S -> nu S = mu S)
          -> forall U, finite_disjoint_unions C U -> nu U = hk_outer C mu U))%type.
  Proof.
    pose proof (ispremeasure_semialgebra add sub).
    destruct (ismeasure_semiring_generated C mu) as [m a].
    refine (ispremeasure_fdu _ m, a, _).
    intros nu p an U fU. exact (@premeasure_fdu_unique _ _ nu _ p (ispremeasure_fdu _ m) an a U fU).
  Qed.

  (** * 4. The extension to the σ-algebra *)

  (** Durrett's Theorem 1.1.9, second part: when [μ̄] is σ-finite, the
      only measure on [σ(C)] agreeing with [μ] on [C]. *)
  Theorem semialgebra_extension `{lem : ExcludedMiddle} `{ua : Univalence}
    (add : FinitelyAdditive C mu) (sub : DisjointSubadditive C mu) (F : nat -> X -> HProp)
    (fF : forall n, finite_disjoint_unions C (F n)) (iF : forall n, hk_outer C mu (F n) <> infty)
    (cF : forall x, merely {n : nat & F n x})
    : (IsMeasure (X := X) (H := (measurable_generated C)) (hk_outer C mu)
       * (forall S, C S -> hk_outer C mu S = mu S)
       * (forall nu, IsMeasure (X := X) (H := (measurable_generated C)) nu -> (forall S, C S -> nu S = mu S)
          -> forall E, measurable_generated C E -> nu E = hk_outer C mu E))%type.
  Proof.
    pose proof (ispremeasure_semialgebra add sub).
    destruct (ismeasure_semiring_generated C mu) as [m a].
    destruct (semialgebra_extension_algebra add sub) as [[p _] u].
    pose proof (issigmaalgebra_generated C).
    assert (h : forall nu, IsMeasure (X := X) (H := (measurable_generated C)) nu -> (forall S, C S -> nu S = mu S)
               -> forall E, measurable_generated C E
               -> nu E = hk_outer (finite_disjoint_unions C) (hk_outer C mu) E).
    { intros nu mn an E g.
      exact (@hk_unique_cover _ _ X (finite_disjoint_unions C) _ (hk_outer C mu) p
               (measurable_generated C) _ nu mn fdu_generated (u nu (ispremeasure_fdu nu mn) an) _
               F fF iF cF E (generated_mono C _ (finite_disjoint_unions_member C b) E g)). }
    refine (m, a, fun nu mn an E g => h nu mn an E g @ (h _ m a E g)^).
  Qed.

End Extension.

