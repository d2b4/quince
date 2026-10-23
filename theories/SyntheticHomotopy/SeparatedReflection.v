(** The unit of a reflection into [Sep O], the [O]-separated types
    (SeparatedTypes), is surjective; the identity types of the universe
    of [O]-modal types are [O]-modal; a family of [O]-modal types over
    an [O]-separated type has an [O]-separated total space; and
    families of [O]-modal types extend along the unit.

    Re-proved from Coq-HoTT Modalities.Separated, with upstream's
    definitions and proofs.  The numbers are those of Christensen, Opie,
    Rijke and Scoccola, "Localization in Homotopy Type Theory",
    arXiv:1807.04155v4, Section 2.2, read in that version.  Upstream's
    join construction, six admitted declarations, and its
    [SepO_lex_leq] (Lemma 2.19), which rests on them, are not ported.

    Contents:
    1. Surjectivity of the unit (Lemma 2.17)
    2. The universe of modal types (Proposition 2.18)
    3. Extension along the unit (Lemma 2.21, Proposition 2.22)

    Layer: SyntheticHomotopy.
    Dependencies: SeparatedTypes; HoTT Basics, Types, HFiber,
    Extensions, Factorization, Modalities (Modality, Descent),
    Truncations.Core.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import HFiber Extensions Factorization.
From HoTT Require Import Modalities.Modality Modalities.Descent.
From HoTT Require Import Truncations.Core.
From Quince.SyntheticHomotopy Require Import SeparatedTypes.

Local Open Scope path_scope.
Local Open Scope subuniverse_scope.


(** * 1. Surjectivity of the unit (Lemma 2.17) *)

(** Lemma 2.17: the unit is surjective. *)
#[export] Instance issurjective_to_SepO (O : ReflectiveSubuniverse) (X : Type)
           `{Reflects (Sep O) X}
  : IsSurjection (to (Sep O) X).
Proof.
  pose (im := himage (to (Sep O) X)).
  pose proof (in_SepO_embedding O (factor2 im)).
  pose (s := O_rec (factor1 im)).
  assert (h : factor2 im o s == idmap).
  - apply O_indpaths; intros x; subst s.
    rewrite O_rec_beta.
    apply fact_factors.
  - apply BuildIsSurjection.
    intros z.
    specialize (h z); cbn in h.
    set (w := s z) in *.
    destruct w as [w1 w2].
    destruct h.
    exact w2.
Qed.

(** * 2. The universe of modal types (Proposition 2.18) *)

(** Proposition 2.18: the identity types of the universe of [O]-modal
    types are [O]-modal, up to an equivalence with a type of the
    smaller universe. *)
Definition almost_inSepO_typeO@{i j} `{Univalence}
           (O : ReflectiveSubuniverse) (A B : Type_@{i j} O)
  : { Z : Type@{i} & In O Z * (Z <~> (A = B)) }.
Proof.
  exists (A <~> B); split.
  - exact _.
  - refine (equiv_path_TypeO O A B oE _).
    apply equiv_path_universe.
Defined. (* data: the type and its equivalence *)

Example almost_inSepO_typeO_type `{Univalence}
  (O : ReflectiveSubuniverse) (A B : Type_ O)
  : (almost_inSepO_typeO O A B).1 = (A <~> B)
  := idpath.

(** * 3. Extension along the unit (Lemma 2.21, Proposition 2.22) *)

(** Lemma 2.21: a family of [O]-modal types over an [O]-separated type
    has an [O]-separated total space. *)
#[export] Instance inSepO_sigma (O : ReflectiveSubuniverse)
       {X : Type} {P : X -> Type} `{In (Sep O) X} `{forall x, In O (P x)}
  : In (Sep O) (sig P).
Proof.
  intros u v.
  exact (inO_equiv_inO' _ (equiv_path_sigma P _ _)).
Qed.

(** Proposition 2.22, without funext: families of [O]-modal types
    extend along the unit of a [Sep O]-reflection. *)
#[export] Instance reflectsD_SepO (O : ReflectiveSubuniverse)
       {X : Type} `{Reflects (Sep O) X}
  : ReflectsD (Sep O) O X.
Proof.
  srapply reflectsD_from_inO_sigma.
Defined. (* data: the extensions *)

(** Proposition 2.22 with funext: precomposition with the unit is an
    equivalence on sections of such a family. *)
Definition isequiv_toSepO_inO `{Funext} (O : ReflectiveSubuniverse)
           {X : Type} `{Reflects (Sep O) X}
           (P : O_reflector (Sep O) X -> Type) `{forall x, In O (P x)}
  : IsEquiv (fun g : (forall y, P y) => g o to (Sep O) X)
  := isequiv_ooextendable _ _ (extendable_to_OO P).

Definition equiv_toSepO_inO `{Funext} (O : ReflectiveSubuniverse)
           {X : Type} `{Reflects (Sep O) X}
           (P : O_reflector (Sep O) X -> Type) `{forall x, In O (P x)}
  : (forall y, P y) <~> (forall x, P (to (Sep O) X x))
  := Build_Equiv _ _ _ (isequiv_toSepO_inO O P).

Example equiv_toSepO_inO_apply `{Funext} (O : ReflectiveSubuniverse)
  {X : Type} `{Reflects (Sep O) X}
  (P : O_reflector (Sep O) X -> Type) `{forall x, In O (P x)}
  (g : forall y, P y) (x : X)
  : equiv_toSepO_inO O P g x = g (to (Sep O) X x)
  := idpath.
