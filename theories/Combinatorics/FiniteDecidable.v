(** Decidability and choice for finite types. A finite type has
    decidable paths; a finite proposition, so the truncation of a
    finite type, is decidable, and a finite type is merely decidable.
    A property of finite types that is a proposition holds of every
    finite type when it holds of [Empty] and passes from [X] to
    [X + Unit] (with univalence). Choice holds over a finite type, so
    each [Fin n] is projective.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Finite.Finite, lines 148–232; the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); the proofs are upstream's, over the
    kernel's Basics, Types, Truncations and Modalities and Quince's
    Hierarchy/Fin, Hierarchy/Projective and Combinatorics/FiniteType.
    [HasChoice] and [IsProjective] are Hierarchy/Projective's.

    Contents:
    1. Decidability
    2. Induction over finite types
    3. Finite choice and projectivity
    4. Examples

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Spaces.Finite.Finite (lines 148–232:
    decidablepaths_finite to isprojective_fin_n); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 74 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core
  Modalities.ReflectiveSubuniverse.
From Quince.Hierarchy Require Import Fin Projective.
From Quince.Combinatorics Require Import FiniteType.

Local Open Scope path_scope.
Local Open Scope nat_scope.

(** * 1. Decidability *)

Instance decidablepaths_finite `{Funext} X `{Finite X}
  : DecidablePaths X.
Proof.
  assert (e := merely_equiv_fin X).
  strip_truncations.
  exact (decidablepaths_equiv _ e^-1 _).
Defined. (* data: the decision, which Examples run *)

(** A finite type need not be decidable: that would select an element
    of every inhabited finite type uniformly, against univalence. A
    finite proposition is decidable. Casing on the cardinality before
    stripping the truncation avoids funext. *)
Instance decidable_finite_hprop X `{IsHProp X} {fX : Finite X}
  : Decidable X.
Proof.
  destruct fX as [[|n] e].
  - right; intros x.
    strip_truncations; exact (e x).
  - left.
    strip_truncations; exact (e^-1 (inr tt)).
Defined. (* data: the decision, which Examples run *)

Definition decidable_merely_finite X {fX : Finite X}
  : Decidable (merely X)
  := _.

Definition merely_decidable_finite X `{Finite X}
  : merely (Decidable X).
Proof.
  apply O_decidable; exact _.
Qed.

(** * 2. Induction over finite types *)

(** The general statement needs univalence, though most applications
    do not. *)
Definition finite_ind_hprop `{Univalence}
  (P : forall X, Finite X -> Type)
  `{forall X (fX:Finite X), IsHProp (P X _)}
  (f0 : P Empty _)
  (fs : forall X (fX:Finite X), P X _ -> P (X + Unit)%type _)
  (X : Type) `{Finite X}
  : P X _.
Proof.
  assert (e := merely_equiv_fin X).
  strip_truncations.
  assert (p := transportD Finite P (path_universe e^-1) _).
  refine (transport (P X) (path_ishprop _ _) (p _)).
  generalize (fcard X); intros n.
  induction n as [|n IH].
  - exact f0.
  - exact (transport (P (Fin n.+1)) (path_ishprop _ _) (fs _ _ IH)).
Qed.

(** * 3. Finite choice and projectivity *)

Definition finite_choice {X} `{Finite X} : HasChoice X.
Proof.
  intros P oP f; clear oP.
  assert (e := merely_equiv_fin X).
  strip_truncations.
  set (P' := P o e^-1).
  assert (f' := (fun x => f (e^-1 x)) : forall x, merely (P' x)).
  refine (Trunc_functor (X := forall x:Fin (fcard X), P' x) (-1) _ _).
  - intros g x; exact (eissect e x # g (e x)).
  - clearbody P'; clear f P e.
    generalize dependent (fcard X); intros n P f.
    induction n as [|n IH].
    + exact (tr (Empty_ind P)).
    + specialize (IH (P o inl) (f o inl)).
      assert (e := f (inr tt)).
      strip_truncations.
      exact (tr (sum_ind P IH (Unit_ind e))).
Qed.

Corollary isprojective_fin_n (n : nat) : IsProjective (Fin n).
Proof.
  apply (iff_isoprojective_hasochoice _ (Fin n)).
  exact finite_choice.
Qed.

(** * 4. Examples *)

Example decidable_merely_fin_example
  : match decidable_merely_finite (Fin 2) with
    | inl _ => true | inr _ => false end = true.
Proof. reflexivity. Qed.

Example decidable_merely_empty_example
  : match decidable_merely_finite Empty with
    | inl _ => true | inr _ => false end = false.
Proof. reflexivity. Qed.
