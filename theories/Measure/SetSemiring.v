(** Semirings of sets and pre-measures on them. A family [C] of subsets
    of [X] is a semiring of sets when its membership is a proposition,
    it holds [⊥] and the meet of two members, and the difference
    [U \ V] of two members is the union of a disjoint sequence of
    members. The usual definition asks for a
    finite disjoint family; padding it with [⊥] gives a sequence, so
    every semiring in that sense is one here. An algebra of sets is a
    semiring ([issetsemiring_algebra]), its difference the sequence
    [U \ V, ⊥, ⊥, ...].

    A pre-measure on [C] ([IsPreMeasure] of [SetAlgebra], which asks
    nothing of the family) splits a member [U] along a member [E]: [U]
    is the disjoint union of [U ⊓ E] and the pieces of [U \ E], so
    [μ₀ U = μ₀ (U ⊓ E) + Σₙ μ₀ (Dₙ)] ([premeasure_split_seq]). Hence
    [μ₀] is monotone on [C]. [SigmaSubadditive C μ₀] says that a member
    that is the union of a sequence of members has at most the sum of
    their values; with monotonicity it bounds a member covered by
    members ([semiring_cover_le]).

    Original, following Durrett, *Probability: Theory and Examples*
    (5th edition, version of 11 January 2019), section 1.1, p. 3, whose
    semialgebra asks that complements, not differences, be finite
    disjoint unions of members (that a semialgebra holding [⊥] is a
    semiring is Measure/SetSemialgebra's), and Theorem 1.1.9, p. 5, for the
    setting, read on the rendered page,
    and Mathlib's [MeasureTheory.IsSetSemiring] and
    [AddContent.IsSigmaSubadditive] (Apache-2.0, commit [56a00585]) for
    the statements; the proofs are written here.

    Contents:
    1. Semirings of sets
    2. Splitting a member along a member
    3. Countable subadditivity

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders NatSeq HPropLattice
  CompleteLattice Subsets.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure ExtendedReal ExtendedSup
  ExtendedSeries SetAlgebra.

Local Open Scope hierarchy_scope.

(** * 1. Semirings of sets *)

(** [D] splits [U \ V] into disjoint members of [C]. *)
Definition IsSemiringSplit {X : Type} (C : (X -> HProp) -> Type) (U V : X -> HProp)
  (D : nat -> X -> HProp) : Type
  := ((forall n, C (D n)) * Disjoint D * (forall x, sup D x <-> (U x * ~ V x)))%type.

Class IsSetSemiring {X : Type} (C : (X -> HProp) -> Type) := {
  setsemi_hprop :: forall U : X -> HProp, IsHProp (C U) ;
  setsemi_bot : C ⊥ ;
  setsemi_meet : forall U V : X -> HProp, C U -> C V -> C (U ⊓ V) ;
  setsemi_diff : forall U V : X -> HProp, C U -> C V
                 -> merely {D : nat -> X -> HProp & IsSemiringSplit C U V D} }.

Global Instance issetsemiring_algebra `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type}
  (A : (X -> HProp) -> Type) `{!IsSetAlgebra A}
  : IsSetSemiring A.
Proof.
  snapply Build_IsSetSemiring.
  - exact _.
  - exact setalg_bot.
  - exact (setalg_meet A).
  - intros U V aU aV. refine (tr (seq_two (U ⊓ complement V) ⊥; (_, _, _))).
    + exact (setalg_seq_two A _ _ (setalg_diff A U V aU aV) setalg_bot).
    + exact (disjoint_seq_two _ _ (fun x _ b => b)).
    + intro x. split.
      * intro w. strip_truncations. destruct w as [[| [| n]] w]; [exact w | destruct w | destruct w].
      * intro w. exact (tr (0%nat; w)).
Qed.

(** All subsets: the difference of [U] and [V] is [U \ V, ⊥, ⊥, ...]. *)
Example setsemi_diff_all `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} (U V : X -> HProp)
  : merely {D : nat -> X -> HProp & IsSemiringSplit (fun _ => Unit) U V D}
  := setsemi_diff (C := fun _ : X -> HProp => Unit) U V tt tt.

(** * 2. Splitting a member along a member *)

Section Split.

  (** [U] is the disjoint union of [U ⊓ E] and the pieces of [U \ E]. *)
  Theorem premeasure_split_seq `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (C : (X -> HProp) -> Type) `{IsSetSemiring0 : !IsSetSemiring C}
      (mu0 : (X -> HProp) -> ennreal) `{IsPreMeasure0 : !IsPreMeasure C mu0}
      (U E : X -> HProp) (sU : C U) (sE : C E)
    (D : nat -> X -> HProp) (d : IsSemiringSplit C U E D)
    : mu0 U = mu0 (U ⊓ E) + esum (fun n => mu0 (D n)).
  Proof.
    destruct d as [[sD dD] eD].
    pose (G := seq_cons (U ⊓ E) D).
    assert (sG : forall n, C (G n)) by (intros [| n]; [exact (setsemi_meet U E sU sE) | exact (sD n)]).
    assert (out : forall n x, D n x -> E x -> Empty)
      by exact (fun n x u e => snd (fst (eD x) (tr (n; u))) e).
    assert (dG : Disjoint G).
    { intros [| m] [| n] x u v.
      - reflexivity.
      - destruct (out n x v (snd u)).
      - destruct (out m x u (snd v)).
      - exact (ap S (dD m n x u v)). }
    assert (e : sup G = U).
    { apply path_subset.
      - intros x w. strip_truncations. destruct w as [[| n] w]; [exact (fst w) |].
        exact (fst (fst (eD x) (tr (n; w)))).
      - intros x u. destruct (LEM (E x) _) as [ex | nx]; [exact (tr (0%nat; (u, ex))) |].
        pose proof (snd (eD x) (u, nx)) as w. strip_truncations. exact (tr (S w.1; w.2)). }
    pose proof (premeasure_sigma_additive G sG dG (transport C e^ sU)) as c. rewrite e in c.
    exact ((sup_seq_of_is_sup _ _ c)^ @ esum_shift _).
  Qed.

  Theorem semiring_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (C : (X -> HProp) -> Type) `{IsSetSemiring0 : !IsSetSemiring C}
      (mu0 : (X -> HProp) -> ennreal) `{IsPreMeasure0 : !IsPreMeasure C mu0}
      (U V : X -> HProp) (sU : C U) (sV : C V) (p : subset U V)
    : mu0 U ≤ mu0 V.
  Proof.
    refine (Trunc_rec (fun D => _) (setsemi_diff V U sV sU)).
    rewrite (premeasure_split_seq C mu0 V U sV sU D.1 D.2).
    assert (e : mu0 U = mu0 (V ⊓ U)).
    { apply ap, path_subset; [intros x u; exact (p x u, u) | intros x w; exact (snd w)]. }
    rewrite e. exact (ennreal_le_plus_r _ _).
  Qed.

End Split.

(** * 3. Countable subadditivity *)

(** A member that is the union of a sequence of members has at most
    the sum of their values. *)
Definition SigmaSubadditive `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (C : (X -> HProp) -> Type)
  (mu0 : (X -> HProp) -> ennreal) `{Funext} : Type
  := forall F : nat -> X -> HProp, (forall n, C (F n)) -> C (sup F)
     -> mu0 (sup F) ≤ esum (fun n => mu0 (F n)).

(** The zero function is countably subadditive on any family. *)
Example sigma_subadditive_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} {X : Type}
  (C : (X -> HProp) -> Type)
  : SigmaSubadditive C (fun _ => 0)
  := fun _ _ _ => zero_le _.

Section Subadditive.

  (** A member covered by members: [E] is the union of the [E ⊓ Fₙ]. *)
  Theorem semiring_cover_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (C : (X -> HProp) -> Type) `{IsSetSemiring0 : !IsSetSemiring C}
      (mu0 : (X -> HProp) -> ennreal) `{IsPreMeasure0 : !IsPreMeasure C mu0}
      (sub : SigmaSubadditive C mu0) (E : X -> HProp) (sE : C E) (F : nat -> X -> HProp)
    (sF : forall n, C (F n)) (c : subset E (sup F))
    : mu0 E ≤ esum (fun n => mu0 (F n)).
  Proof.
    assert (e : sup (fun n => E ⊓ F n) = E).
    { apply path_subset; [intros x w; strip_truncations; exact (fst w.2) |].
      intros x u. pose proof (c x u) as w. strip_truncations. exact (tr (w.1; (u, w.2))). }
    pose proof (sub (fun n => E ⊓ F n) (fun n => setsemi_meet E (F n) sE (sF n))
                  (transport C e^ sE)) as s.
    rewrite e in s. refine (transitivity s (esum_mono _ _ (fun n => _))).
    exact (semiring_mono C mu0 _ _ (setsemi_meet E (F n) sE (sF n)) (sF n) (fun x w => snd w)).
  Qed.

End Subadditive.
