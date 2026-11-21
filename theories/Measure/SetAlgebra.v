(** Algebras of sets and pre-measures. A family [A] of subsets of [X],
    a predicate [(X -> HProp) -> Type] as the measurable subsets are, is
    a (Boolean) algebra of sets when its membership is a proposition, it
    holds the empty subset, the complements of its members and the
    union of two members. A σ-algebra is one ([issetalgebra_sigma]);
    under [ExcludedMiddle] an algebra holds meets, differences and
    finite unions.

    A pre-measure on [A] is [μ₀ : (X -> HProp) -> [0, ∞]], zero on [⊥],
    whose value on a member that is the union of a disjoint sequence of
    members is the sum of their values. It is finitely additive,
    monotone on [A], and countably subadditive inside [A]: a member
    covered by a sequence of members has at most the sum of their
    values, through the disjoint pieces [E ⊓ (F₀ ⊔ ... ⊔ Fₙ) \ (F₀ ⊔ ...
    ⊔ Fₙ₋₁)]. A measure is a pre-measure on its σ-algebra
    ([ispremeasure_measure]).

    Original, following Tao, *An Introduction to Measure Theory* (AMS
    Graduate Studies in Mathematics 126, 2011; the author's preliminary
    version), Definition 1.7.7 and Exercise 1.7.4(i), p. 185, read on
    the rendered page; [IsPreMeasure] takes [μ₀ ⊥ = 0] in place of
    finite additivity, as Exercise 1.7.4(i) allows.

    Contents:
    1. Algebras of sets
    2. Meets, differences and finite unions
    3. Pre-measures
    4. Finite additivity and monotonicity
    5. Countable subadditivity

    Layer: Measure.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum HPropLattice
  CompleteLattice Subsets.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure ExtendedReal ExtendedSup
  ExtendedSeries Measure DisjointDifferences MeasureLimits.

Local Open Scope hierarchy_scope.

(** * 1. Algebras of sets *)

Class IsSetAlgebra {X : Type} (A : (X -> HProp) -> Type) := {
  setalg_hprop :: forall U : X -> HProp, IsHProp (A U) ;
  setalg_bot : A ⊥ ;
  setalg_complement_of : forall U V : X -> HProp, A U -> (forall x, V x <-> ~ U x) -> A V ;
  setalg_join : forall U V : X -> HProp, A U -> A V -> A (U ⊔ V) }.

(** All subsets, the discrete σ-algebra's family. *)
Global Instance issetalgebra_all {X : Type} : IsSetAlgebra (fun _ : X -> HProp => Unit)
  := Build_IsSetAlgebra X _ (fun _ => _) tt (fun _ _ _ _ => tt) (fun _ _ _ _ => tt).

Example setalg_join_all {X : Type} (U V : X -> HProp)
  : setalg_join (A := fun _ : X -> HProp => Unit) U V tt tt = tt := idpath.

Global Instance issetalgebra_sigma `{ua : Univalence} {X : Type} `{IsSigmaAlgebra X}
  : IsSetAlgebra (@is_measurable X _).
Proof.
  snapply Build_IsSetAlgebra.
  - exact _.
  - exact measurable_bot.
  - exact measurable_complement_of.
  - exact measurable_join.
Qed.

(** * 2. Meets, differences and finite unions *)

Section Laws.

  Context {X : Type} (A : (X -> HProp) -> Type) `{!IsSetAlgebra A}.

  Lemma setalg_top : A ⊤.
  Proof. apply (setalg_complement_of ⊥ ⊤ setalg_bot). intro x. exact (fun _ e => e, fun _ => tt). Qed.

  Lemma setalg_compl `{Funext} (U : X -> HProp) (aU : A U) : A (complement U).
  Proof. exact (setalg_complement_of U _ aU (fun x => (idmap, idmap))). Qed.

  Lemma setalg_seq_two (U V : X -> HProp) (aU : A U) (aV : A V) (n : nat) : A (seq_two U V n).
  Proof. destruct n as [|[|n]]; [exact aU | exact aV | exact setalg_bot]. Qed.


  Lemma setalg_ext `{ua : Univalence}
    (U V : X -> HProp) (p : subset U V) (q : subset V U) (aU : A U) : A V.
  Proof. exact (transport A (path_subset U V p q) aU). Qed.

  Lemma setalg_union_upto (F : nat -> X -> HProp) (aF : forall n, A (F n)) (n : nat)
    : A (union_upto F n).
  Proof. induction n as [| n IH]; [exact (aF 0%nat) | exact (setalg_join _ _ IH (aF _))]. Qed.


  Lemma setalg_meet `{lem : ExcludedMiddle} `{ua : Univalence}
    (U V : X -> HProp) (aU : A U) (aV : A V) : A (U ⊓ V).
  Proof.
    refine (setalg_complement_of (complement U ⊔ complement V) _
              (setalg_join _ _ (setalg_compl _ aU) (setalg_compl _ aV)) _).
    intro x. split.
    - intros [u v] w. strip_truncations. destruct w as [nu|nv]; auto.
    - intro nw. split.
      + destruct (LEM (U x) _) as [u|nu]; [exact u | destruct (nw (tr (inl nu)))].
      + destruct (LEM (V x) _) as [v|nv]; [exact v | destruct (nw (tr (inr nv)))].
  Qed.

  Lemma setalg_diff `{lem : ExcludedMiddle} `{ua : Univalence}
    (U V : X -> HProp) (aU : A U) (aV : A V) : A (U ⊓ complement V).
  Proof. exact (setalg_meet U _ aU (setalg_compl V aV)). Qed.

  Lemma setalg_seq_diff `{lem : ExcludedMiddle} `{ua : Univalence}
    (F : nat -> X -> HProp) (aF : forall n, A (F n)) (n : nat)
    : A (seq_diff F n).
  Proof. destruct n as [| k]; [exact (aF 0%nat) | exact (setalg_diff _ _ (aF _) (aF _))]. Qed.

End Laws.

(** * 3. Pre-measures *)

Class IsPreMeasure `{ua : Univalence}
  {X : Type} (A : (X -> HProp) -> Type) (mu0 : (X -> HProp) -> ennreal) := {
  premeasure_bot : mu0 ⊥ = 0 ;
  premeasure_sigma_additive : forall E : nat -> X -> HProp,
    (forall n, A (E n)) -> Disjoint E -> A (sup E) ->
    is_sup (sum_range (fun n => mu0 (E n))) (mu0 (sup E)) }.

Arguments Build_IsPreMeasure {ua} X A mu0 premeasure_bot premeasure_sigma_additive.

Global Instance ispremeasure_measure `{ua : Univalence} {X : Type} `{IsSigmaAlgebra X}
  (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
  : IsPreMeasure (@is_measurable X _) mu
  := Build_IsPreMeasure X _ mu emeasure_bot (fun E mE d _ => emeasure_sigma_additive E mE d).

Global Instance ispremeasure_zero `{ua : Univalence} {X : Type} (A : (X -> HProp) -> Type)
  : IsPreMeasure A (fun _ => 0).
Proof.
  snapply Build_IsPreMeasure.
  - reflexivity.
  - intros E _ _ _. refine (fun n => _, fun t _ => zero_le t).
    induction n as [| n IH]; [exact (reflexivity _) |].
    exact (transport (fun w => w ≤ 0) ((ennreal_plus_zero_l _)^ @ ennreal_plus_comm _ _) IH).
Qed.

Example premeasure_zero_at {X : Type} (U : X -> HProp)
  : (fun _ : X -> HProp => 0 : ennreal) U = 0 := idpath.

Section PreMeasure.

  Context {X : Type} (A : (X -> HProp) -> Type) `{!IsSetAlgebra A}
    (mu0 : (X -> HProp) -> ennreal).

  (** * 4. Finite additivity and monotonicity *)

  Theorem premeasure_join `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsPreMeasure0 : !IsPreMeasure A mu0} (U V : X -> HProp) (aU : A U) (aV : A V)
    (d : forall x, U x -> V x -> Empty)
    : mu0 (U ⊔ V) = mu0 U + mu0 V.
  Proof.
    pose proof (premeasure_sigma_additive (seq_two U V) (setalg_seq_two A U V aU aV)
                  (disjoint_seq_two U V d)
                  (transport A (path_sup_seq_two U V)^ (setalg_join U V aU aV))) as c.
    rewrite path_sup_seq_two in c.
    refine (sup_unique _ _ _ c (is_sup_eventually_zero _ 2 _) @ _).
    - intros [| [| n]] p; [exact (Empty_rec (not_lt_zero_r _ p))
                           | exact (Empty_rec (not_lt_zero_r _ (leq_pred' p)))
                           | exact premeasure_bot].
    - exact (ap (fun w => w + mu0 V) (ennreal_plus_zero_l _)).
  Qed.


  Lemma premeasure_split `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsPreMeasure0 : !IsPreMeasure A mu0} (T B : X -> HProp) (aT : A T) (aB : A B)
    : mu0 T = mu0 (T ⊓ B) + mu0 (T ⊓ complement B).
  Proof.
    refine (_ @ premeasure_join (T ⊓ B) _ (setalg_meet A _ _ aT aB)
                  (setalg_diff A _ _ aT aB) (fun x u v => snd v (snd u))).
    refine (ap mu0 (path_subset _ _ _ _)).
    - intros x t. destruct (LEM (B x) _) as [b | nb]; [exact (tr (inl (t, b))) | exact (tr (inr (t, nb)))].
    - intros x w. strip_truncations. destruct w as [w | w]; exact (fst w).
  Qed.

  Theorem premeasure_mono `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsPreMeasure0 : !IsPreMeasure A mu0} (U V : X -> HProp) (aU : A U) (aV : A V) (p : subset U V)
    : mu0 U ≤ mu0 V.
  Proof.
    rewrite (premeasure_split V U aV aU).
    assert (e : mu0 U = mu0 (V ⊓ U)).
    { apply ap, path_subset; [intros x u; exact (p x u, u) | intros x w; exact (snd w)]. }
    rewrite e. exact (ennreal_le_plus_r _ _).
  Qed.

  (** * 5. Countable subadditivity *)

  Lemma subset_seq_diff_union_upto `{ua : Univalence} (F : nat -> X -> HProp) (n : nat)
    : subset (seq_diff (union_upto F) n) (F n).
  Proof.
    destruct n as [| k]; [exact (subset_refl _) |].
    intros x [w nk]. strip_truncations. destruct w as [u | f]; [destruct (nk u) | exact f].
  Qed.

  Theorem premeasure_countable_subadditive `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsPreMeasure0 : !IsPreMeasure A mu0} (E : X -> HProp) (aE : A E)
    (F : nat -> X -> HProp) (aF : forall n, A (F n)) (c : subset E (sup F))
    : mu0 E ≤ esum (fun n => mu0 (F n)).
  Proof.
    pose (G := fun n => E ⊓ seq_diff (union_upto F) n).
    assert (inc : forall n, subset (union_upto F n) (union_upto F (S n)))
      by exact (fun n x w => tr (inl w)).
    assert (aG : forall n, A (G n))
      by exact (fun n => setalg_meet A _ _ aE (setalg_seq_diff A _ (setalg_union_upto A F aF) n)).
    assert (dG : Disjoint G) by exact (fun m n x u v => disjoint_seq_diff _ inc m n x (snd u) (snd v)).
    assert (e : sup G = E).
    { apply path_subset; [intros x w; strip_truncations; exact (fst w.2) |].
      intros x u. pose proof (c x u) as w. strip_truncations. destruct w as [n f].
      pose proof (seq_diff_cover _ n x (subset_union_upto_in F n x f)) as s. strip_truncations.
      exact (tr (s.1; (u, s.2))). }
    pose proof (premeasure_sigma_additive G aG dG (transport A e^ aE)) as s. rewrite e in s.
    refine (snd s _ (fun n => transitivity (sum_range_mono _ _ (fun k => _) n) (le_esum _ n))).
    exact (premeasure_mono _ _ (aG k) (aF k)
             (fun x g => subset_seq_diff_union_upto F k x (snd g))).
  Qed.

End PreMeasure.
