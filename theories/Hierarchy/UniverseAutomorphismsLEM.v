(** Excluded middle from automorphisms of the universe. An automorphism
    of the universe taking [Unit], or any inhabited type, to [Empty]
    gives excluded middle, through [P <-> (P * A = A)] for a
    proposition [P] and an inhabited [A]; one moving [Empty], or moving
    the type of excluded middle itself, gives its double negation.
    A. B. Booij, M. H. Escardó, P. L. Lumsdaine and M. Shulman,
    "Parametricity, automorphisms of the universe, and excluded
    middle", arXiv:1701.05617v2, Section 3.2:
    [lem_from_aut_type_unit_empty] is Corollary 17 (p. 12) under
    [Univalence], with excluded middle for its conclusion: the paper
    assumes propositional extensionality alone and concludes double
    negation elimination, which gives excluded middle with function
    extensionality (its Lemma 14);
    [equiv_hprop_idprod] Lemma 18 and
    [lem_from_aut_type_inhabited_empty] Theorem 20 (p. 13), [zero_beers]
    Corollary 21 (p. 13) and [lem_beers] the case [X = LEM] of
    Corollary 22 (p. 14), in one universe. The swaps are
    Hierarchy/UniverseAutomorphisms.

    Re-proved from Coq-HoTT (commit fd312335), module
    Universes.Automorphisms, lines 132–end; the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md).

    Contents:
    1. Excluded middle from automorphisms of the universe
    2. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Universes.Automorphisms (lines 132–end);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 79 upstream lines;
    mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.

Local Open Scope trunc_scope.
Local Open Scope path_scope.

(** * 1. Excluded middle from automorphisms of the universe *)

(** From some nontrivial automorphisms of the universe we can deduce nonconstructive consequences. *)

Definition lem_from_aut_type_unit_empty `{Univalence}
           (f : Type <~> Type) (eu : f Unit = Empty)
  : ExcludedMiddle_type.
Proof.
  apply DNE_to_LEM, DNE_from_allneg; intros P ?.
  exists (f P); split.
  - intros p.
    assert (Contr P) by (apply contr_inhabited_hprop; assumption).
    assert (q : Unit = P)
      by (apply path_universe_uncurried, equiv_contr_contr).
    destruct q.
    rewrite eu.
    auto.
  - intros nfp.
    assert (q : f P = Empty)
      by (apply path_universe_uncurried, equiv_to_empty, nfp).
    rewrite <- eu in q.
    apply ((ap f)^-1) in q.
    rewrite q; exact tt.
Defined. (* data: a decision for each proposition *)

Lemma equiv_hprop_idprod `{Univalence}
      (A : Type) (P : Type) (a : merely A) `{IsHProp P}
  : P <-> (P * A = A).
Proof.
  split.
  - intros p; apply path_universe with snd.
    apply isequiv_adjointify with (fun a => (p,a)).
    + intros x; reflexivity.
    + intros [p' x].
      apply path_prod; [ apply path_ishprop | reflexivity ].
  - intros q.
    strip_truncations.
    apply equiv_path in q.
    exact (fst (q^-1 a)).
Defined. (* data: the two maps *)

Definition lem_from_aut_type_inhabited_empty `{Univalence}
           (f : Type <~> Type)
           (A : Type) (a : merely A) (eu : f A = Empty)
  : ExcludedMiddle_type.
Proof.
  apply DNE_to_LEM, DNE_from_allneg; intros P ?.
  exists (f (P * A)); split.
  - intros p.
    assert (q := fst (equiv_hprop_idprod A P a) p).
    apply (ap f) in q.
    rewrite eu in q.
    rewrite q; auto.
  - intros q.
    apply equiv_to_empty in q.
    apply path_universe_uncurried in q.
    rewrite <- eu in q.
    apply ((ap f)^-1) in q.
    exact (snd (equiv_hprop_idprod A P a) q).
Defined. (* data: a decision for each proposition *)

(** If you can derive a constructive taboo from an automorphism of the universe such that [g X <> X], then you get [X]-many beers; see <https://groups.google.com/d/msg/homotopytypetheory/8CV0S2DuOI8/blCo7x-B7aoJ>. *)

Definition zero_beers `{Univalence}
           (g : Type <~> Type) (ge : g Empty <> Empty)
  : ~~ExcludedMiddle_type.
Proof.
  pose (f := equiv_inverse g).
  intros nlem.
  apply ge.
  apply path_universe_uncurried, equiv_to_empty; intros gz.
  apply nlem.
  apply (lem_from_aut_type_inhabited_empty f (g Empty) (tr gz)).
  unfold f; apply eissect.
Qed.

Definition lem_beers `{Univalence}
           (g : Type <~> Type) (ge : g ExcludedMiddle_type <> ExcludedMiddle_type)
  : ~~ExcludedMiddle_type.
Proof.
  intros nlem.
  pose (nlem' := equiv_to_empty nlem).
  apply path_universe_uncurried in nlem'.
  rewrite nlem' in ge.
  apply (zero_beers g) in ge.
  exact (ge nlem).
Qed.

(** * 2. Examples *)

(** A true proposition times an inhabited type is that type. *)
Example unit_idprod_bool `{Univalence} : Unit * Bool = Bool
  := fst (equiv_hprop_idprod Bool Unit (tr true)) tt.
