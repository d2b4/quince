(** Sierpiński's theorem: the generalised continuum hypothesis implies
    the axiom of choice. Let [HN] send each set [X] to a set that does
    not inject into [X] but injects into the [k]-fold power set of
    [X], as the Hartogs number does with [k = 3]. Under GCH, [X]
    injects into [HN X] when [X] is infinite and [P(X) + P(X) = P(X)]
    at every level of iterated powers, by induction on the level that
    [HN X] injects into: at level [n + 1], [P^n X + HN X] lies between
    [P^n X] and its power set, and GCH places it at one end; at the
    lower end [HN X] injects into [P^n X], at the upper end the power
    set of [P^n X] injects into [HN X] by [cantor_injects_injects].
    The power set of an infinite set has both properties, so every set
    [X] injects into [HN (P(nat + X))]. Taking [HN] to be the Hartogs
    number, every set injects into an ordinal, and well-ordering
    implies choice.

    Re-proved from Coq-HoTT Sets.GCHtoAC ([powfix], [InjectsInto_sum],
    [Sierpinski_step], [GCH_injects'], [GCH_injects], [GCH_AC]);
    Dominik Kirst. [InjectsInto_sum] is [injectsinto_sum],
    [Sierpinski_step] [sierpinski_step], [GCH_injects'] and
    [GCH_injects] [gch_injects_infinite] and [gch_injects], [GCH_AC]
    [gch_choice]. The section's [Variable]s and [Hypothesis]es are
    [Context] binders. As upstream notes, excluded middle is not
    needed in the end, since GCH implies it ([GCH_LEM]); it stays a
    hypothesis here, as upstream.

    Contents:
    1. Injections into sums
    2. Sierpiński's theorem for a Hartogs-like function
    3. GCH implies the axiom of choice

    Layer: OrderTheory.
    Dependencies: PowerSets, GCH, Choice, Hartogs,
    CardinalEquivalences, CantorVariants, Ordinal; HoTT Basics, Types,
    Universes.TruncType, Truncations.Core, ExcludedMiddle,
    Spaces.Nat.Core, Spaces.Card.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.TruncType Truncations.Core
  ExcludedMiddle Spaces.Nat.Core Spaces.Card.
From Quince.OrderTheory Require Import Ordinal PowerSets GCH Choice Hartogs
  CardinalEquivalences CantorVariants.

(** * 1. Injections into sums *)

Lemma injectsinto_sum (X Y X' Y' : Type)
  : InjectsInto X X' -> InjectsInto Y Y' -> InjectsInto (X + Y) (X' + Y').
Proof.
  intros h1 h2.
  refine (Trunc_rec _ h1). intros [f hf].
  refine (Trunc_rec _ h2). intros [g hg].
  apply tr. exists (functor_sum f g).
  intros [x|y] [x'|y'] e.
  - apply ap. apply hf. exact (path_sum_inl _ e).
  - destruct (inl_ne_inr _ _ e).
  - destruct (inr_ne_inl _ _ e).
  - apply ap. apply hg. exact (path_sum_inr _ e).
Qed.

(** * 2. Sierpiński's theorem for a Hartogs-like function *)

(** Two copies of each iterated power of [X] are one. *)
Definition powfix (X : Type) : Type
  := forall n, (power_iterated X n + power_iterated X n) = power_iterated X n.

Example powfix_zero (X : Type) (h : powfix X) : (X + X) = X := h 0%nat.

Section Sierpinski.
  Context `{Univalence} `{ExcludedMiddle} `{PropResizing}
    (HN : HSet -> HSet) (HN_ninject : forall X, ~ InjectsInto (HN X) X)
    (HN_bound : nat)
    (HN_inject : forall X, InjectsInto (HN X) (power_iterated X HN_bound)).

  Lemma sierpinski_step (X : HSet) (n : nat)
    : GCH -> infinite X -> powfix X -> InjectsInto (HN X) (power_iterated X n)
      -> InjectsInto X (HN X).
  Proof.
    intros gch h1 h2 hi. induction n as [|n IHn].
    - destruct (HN_ninject X hi).
    - destruct (gch (Build_HSet (power_iterated X n))
                  (Build_HSet (power_iterated X n + HN X))) as [h|h].
      + exact (infinite_power_iterated X n h1).
      + exact (tr (inl; fun x x' => path_sum_inl _)).
      + refine (InjectsInto_trans _ _ _ (injectsinto_sum _ _ _ _
                  (tr (injection_power _)) hi) _).
        exact (transport (fun T => InjectsInto T (power_iterated X (S n)))
                 (h2 (S n))^ (tr (Injection_refl _))).
      + apply IHn. exact (InjectsInto_trans _ _ _ (tr (inr; fun y y' => path_sum_inr _)) h).
      + refine (InjectsInto_trans _ (power_iterated X (S n)) _
                  (tr (injection_power_iterated X (S n))) _).
        refine (@cantor_injects_injects _ _ (Build_HSet (power_iterated X n)) (HN X) h _).
        exact (transport (fun T => InjectsInto T (power_iterated X n))
                 (h2 n)^ (tr (Injection_refl _))).
  Qed.

  Theorem gch_injects_infinite (X : HSet)
    : GCH -> infinite X -> InjectsInto X (HN (Build_HSet (power_type X))).
  Proof.
    intros gch hX.
    refine (InjectsInto_trans _ _ _ (tr (injection_power X)) _).
    apply (sierpinski_step (Build_HSet (power_type X)) HN_bound gch).
    - exact (infinite_inject _ _ hX (injection_power X)).
    - intros n. cbn. rewrite !power_iterated_shift.
      exact (path_infinite_power (Build_HSet (power_iterated X n))
               (infinite_power_iterated X n hX)).
    - apply HN_inject.
  Qed.

  Theorem gch_injects (X : HSet)
    : GCH -> InjectsInto X (HN (Build_HSet (power_type (Build_HSet (nat + X))))).
  Proof.
    intros gch.
    refine (InjectsInto_trans _ (nat + X) _ (tr (inr; fun x y => path_sum_inr _)) _).
    apply gch_injects_infinite; [exact gch|].
    exact (inl; fun x y => path_sum_inl _).
  Qed.
End Sierpinski.

(** * 3. GCH implies the axiom of choice *)

Theorem gch_choice `{Univalence} `{PropResizing} `{ExcludedMiddle}
  : GCH -> AxiomOfChoice.
Proof.
  intros gch. apply wellordering_choice. intros X. apply tr.
  exists (hartogs_number (Build_HSet (power_type (Build_HSet (nat + X))))).
  exact (gch_injects (fun Y => Build_HSet (hartogs_number Y))
           (fun Y h => Trunc_rec (hartogs_number_no_injection Y) h)
           3 (fun Y => tr (hartogs_number_injection Y)) X gch).
Qed.
