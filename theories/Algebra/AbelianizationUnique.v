(** Abelianisations. A homomorphism [η] from a group [A] to an
    abelian group [B] is an abelianisation when every homomorphism from
    [A] to an abelian group factors through [η] by a homomorphism,
    uniquely up to homotopy. The derived quotient of
    Algebra/Abelianization is one; any two abelianisations of [A] are
    isomorphic by a homomorphism commuting with the maps from [A]; the
    map of an abelianisation is surjective; and an abelian group is
    its own abelianisation.

    Re-proved from Coq-HoTT Algebra.AbGroups.Abelianization
    ([IsAbelianization], [isabelianization_abel],
    [groupiso_isabelianization], [homotopic_isabelianization],
    [issurj_isabelianization], [isabelianization_identity]) and
    Algebra.Groups.Commutator ([isabelianization_derived_quotient])
    onto the Quince tower. Differences: [IsAbelianization] states
    existence and uniqueness of the factorisation, upstream's
    equivalence of precomposition unfolded, over the abelian groups of
    the universe of [A]; the isomorphism is the comparison map
    [abelianization_compare], an equivalence by adjointification;
    surjectivity goes through the comparison with the derived
    quotient, whose projection is surjective.

    Contents:
    1. Abelianisations, unique up to isomorphism
    2. Surjectivity, and abelian groups

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbGroups.Abelianization
    (`IsAbelianization`, uniqueness, surjectivity,
    `isabelianization_identity`), Algebra.Groups.Commutator
    (`isabelianization_derived_quotient`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 923 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom QuotientGroup Abelianization.

(** * 1. Abelianisations, unique up to isomorphism *)

Class IsAbelianization {A B : Type} (op : A -> A -> A) (opB : B -> B -> B)
  (eta : A -> B) := {
  abelianization_ext : forall (C : Type) (opC : C -> C -> C) (eC : C) (invC : C -> C)
    `{!IsAbGroup opC eC invC} (f : A -> C) `{!IsGroupHom op opC f},
    { g : B -> C & IsGroupHom opB opC g * (forall x, g (eta x) = f x) } ;
  abelianization_unique : forall (C : Type) (opC : C -> C -> C) (eC : C) (invC : C -> C)
    `{!IsAbGroup opC eC invC} (g g' : B -> C) `{!IsGroupHom opB opC g}
    `{!IsGroupHom opB opC g'},
    (forall x, g (eta x) = g' (eta x)) -> forall y, g y = g' y }.

Section Unique.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Global Instance isabelianization_abel
    : IsAbelianization op (abel_op (op := op) (e := e) (inv := inv)) abel_class.
  Proof.
    constructor.
    - intros C opC eC invC ? f ?.
      exact (abel_rec f; (_, fun x => idpath)).
    - intros C opC eC invC ? g g' ? ? h.
      srapply Quotient_ind_hprop. exact h.
  Qed.

  Context {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsAbGroup opB eB invB}
    (eta : A -> B) `{!IsGroupHom op opB eta} `{!IsAbelianization op opB eta}
    {B' : Type} {opB' : B' -> B' -> B'} {eB' : B'} {invB' : B' -> B'}
    `{!IsAbGroup opB' eB' invB'}
    (eta' : A -> B') `{!IsGroupHom op opB' eta'} `{!IsAbelianization op opB' eta'}.

  (** The comparison map, the factorisation of [eta'] through [eta]. *)
  Definition abelianization_compare : B -> B'
    := (abelianization_ext (eta := eta) B' opB' eB' invB' eta').1.

  Global Instance isgrouphom_abelianization_compare
    : IsGroupHom opB opB' abelianization_compare
    := fst (abelianization_ext (eta := eta) B' opB' eB' invB' eta').2.

  Lemma abelianization_compare_beta (x : A) : abelianization_compare (eta x) = eta' x.
  Proof. exact (snd (abelianization_ext (eta := eta) B' opB' eB' invB' eta').2 x). Qed.

End Unique.

Section Iso.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsAbGroup opB eB invB}
    (eta : A -> B) `{!IsGroupHom op opB eta} `{!IsAbelianization op opB eta}
    {B' : Type} {opB' : B' -> B' -> B'} {eB' : B'} {invB' : B' -> B'}
    `{!IsAbGroup opB' eB' invB'}
    (eta' : A -> B') `{!IsGroupHom op opB' eta'} `{!IsAbelianization op opB' eta'}.

  Local Notation phi := (abelianization_compare (eB' := eB') (invB' := invB') eta eta').
  Local Notation psi := (abelianization_compare (eB' := eB) (invB' := invB) eta' eta).

  (** Any two abelianisations of [A] are isomorphic, compatibly with
      the maps from [A]. *)
  Theorem isequiv_abelianization_compare : IsEquiv phi.
  Proof.
    srapply (isequiv_adjointify phi psi).
    - intro y. refine (abelianization_unique (eta := eta') B' opB' eB' invB' (phi o psi) idmap _ y).
      intro x. cbn. rewrite abelianization_compare_beta. exact (abelianization_compare_beta _ _ x).
    - intro y. refine (abelianization_unique (eta := eta) B opB eB invB (psi o phi) idmap _ y).
      intro x. cbn. rewrite abelianization_compare_beta. exact (abelianization_compare_beta _ _ x).
  Qed.

  (** Homomorphisms out of an abelianisation are determined by their
      composites with its map. *)
  Lemma abelianization_homotopic {C : Type} {opC : C -> C -> C} {eC : C} {invC : C -> C}
    `{!IsAbGroup opC eC invC} (g g' : B -> C) `{!IsGroupHom opB opC g}
    `{!IsGroupHom opB opC g'} (h : forall x, g (eta x) = g' (eta x))
    : forall y, g y = g' y.
  Proof. exact (abelianization_unique C opC eC invC g g' h). Qed.

End Iso.

(** * 2. Surjectivity, and abelian groups *)

Section Surjective.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsAbGroup opB eB invB}
    (eta : A -> B) `{!IsGroupHom op opB eta} `{!IsAbelianization op opB eta}.

  (** The map of an abelianisation is surjective: it is the quotient
      map followed by an isomorphism. *)
  Global Instance issurj_abelianization : IsSurjection eta.
  Proof.
    apply BuildIsSurjection. intro b.
    pose (phi := abelianization_compare (eB' := eB) (invB' := invB)
                   (abel_class (op := op) (e := e) (inv := inv)) eta).
    pose (psi := abelianization_compare (eB' := abel_unit) (invB' := abel_inv)
                   eta (abel_class (op := op) (e := e) (inv := inv))).
    assert (r : forall y, phi (psi y) = y).
    { intro y. refine (abelianization_unique (eta := eta) B opB eB invB (phi o psi) idmap _ y).
      intro x. cbn. unfold phi, psi. rewrite abelianization_compare_beta.
      exact (abelianization_compare_beta _ _ x). }
    pose proof (@center _ (issurj_abel_class (op := op) (e := e) (inv := inv) (psi b))) as m.
    strip_truncations.
    destruct m as [x p]. refine (tr (x; _)).
    refine ((abelianization_compare_beta (eB' := eB) (invB' := invB)
               (abel_class (op := op) (e := e) (inv := inv)) eta x)^ @ _ @ r b).
    exact (ap phi p).
  Qed.

End Surjective.

(** An abelian group is its own abelianisation. *)
Global Instance isabelianization_id {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsAbGroup op e inv} : IsAbelianization op op idmap.
Proof.
  constructor.
  - intros C opC eC invC ? f ?. exact (f; (_, fun x => idpath)).
  - intros C opC eC invC ? g g' ? ? h. exact h.
Qed.
