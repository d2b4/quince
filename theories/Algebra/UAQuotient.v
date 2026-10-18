(** Quotient algebras. The quotient of an algebra by a congruence has
    the set quotients of the carriers as carriers; an operation on
    families of classes is defined from the operation on
    representatives, which respects the congruence, by finite choice
    for families of classes ([FinQuotient]), and it sends classes of
    representatives to the class of the value. So the map taking an
    element to its class is a surjective homomorphism. A homomorphism
    out of the algebra that identifies related elements descends to the
    quotient, uniquely: homomorphisms out of the quotient are
    equivalent to homomorphisms out of the algebra compatible with the
    congruence. When related elements are equal, the map to classes is
    an isomorphism.

    Re-proved from Coq-HoTT Classes.theory.ua_quotient_algebra
    ([carriers_quotient_algebra], [ops_quotient_algebra],
    [QuotientAlgebra], [compute_op_quotient], [hom_quotient],
    [surjection_quotient], [is_isomorphism_quotient],
    [hom_quotient_algebra_mapout], [compute_quotient_algebra_mapout],
    [ump_quotient_algebra]; the module names no author), for the
    uncurried finite arities of [UAlgebra]: operations are defined by
    [fin_quotient_rec] rather than by recursion on a list of sorts.
    The isomorphism when related elements are equal is proved with an
    explicit inverse, without Univalence; the uniqueness of the
    descended homomorphism as a lemma is added.

    Contents:
    1. The quotient algebra
    2. The quotient homomorphism
    3. The universal property

    Layer: Algebra.
    Dependencies: FinQuotient, UAlgebra, UAHom, UACongruence; Hierarchy
    Orders; HoTT Basics, Types, Truncations, Spaces.Finite.Fin,
    Colimits.Quotient.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness
  Spaces.Finite.Fin Colimits.Quotient.
From Quince.Hierarchy Require Import Orders.
From Quince.Algebra Require Import FinQuotient UAlgebra UAHom UACongruence.

Section QuotientAlgebra.

  Context `{Funext} {σ : Signature} (A : UAlgebra σ) (Φ : forall s, Relation (A s))
    `{!IsCongruence A Φ}.

  (** * 1. The quotient algebra *)

  Definition qa_carriers : Carriers σ := fun s => Quotient (Φ s).

  Definition qa_op (u : ua_symbol σ) : Operation qa_carriers u
    := fin_quotient_rec (fun i => Φ (ua_dom u i)) (fun a => class_of (Φ (ua_cod u)) (ops A u a))
         (fun a b r => qglue (ops_compatible u a b r)).

  Definition quotient_algebra : UAlgebra σ := Build_UAlgebra qa_carriers qa_op.

  Lemma qa_op_beta (u : ua_symbol σ) (a : DomOperation A u)
    : ops quotient_algebra u (fin_class (fun i => Φ (ua_dom u i)) a)
      = class_of (Φ (ua_cod u)) (ops A u a).
  Proof. exact (fin_quotient_rec_beta _ _ _ a). Defined.

  (** * 2. The quotient homomorphism *)

  Definition qa_class (s : ua_sort σ) : A s -> quotient_algebra s := class_of (Φ s).

  Global Instance isuahom_qa_class : IsUAHom qa_class.
  Proof. intros u a. exact (qa_op_beta u a)^. Defined.

  Definition qa_hom : UAHom A quotient_algebra := Build_UAHom qa_class.

  Global Instance issurj_qa_class (s : ua_sort σ) : IsSurjection (qa_class s).
  Proof.
    apply BuildIsSurjection. refine (Quotient_ind_hprop (Φ s) _ _). intro x. exact (tr (x; idpath)).
  Defined.

  Lemma isequiv_qa_class (h : forall s x y, Φ s x y -> x = y) (s : ua_sort σ)
    : IsEquiv (qa_class s).
  Proof.
    srapply isequiv_adjointify.
    - exact (Quotient_rec (Φ s) (A s) idmap (h s)).
    - refine (Quotient_ind_hprop (Φ s) _ _). intro x. reflexivity.
    - intro x. reflexivity.
  Defined.

  (** * 3. The universal property *)

  Section QuotientRec.

    Context {B : UAlgebra σ} (f : UAHom A B) (R : HomCompatible Φ f).

    Definition qa_rec_map (s : ua_sort σ) : quotient_algebra s -> B s
      := Quotient_rec (Φ s) (B s) (f s) (R s).

    Global Instance isuahom_qa_rec_map : IsUAHom qa_rec_map.
    Proof.
      intro u. refine (fin_quotient_ind_hprop _ (fun i => Φ (ua_dom u i)) _ _). intro a.
      exact (ap (qa_rec_map (ua_cod u)) (qa_op_beta u a) @ oppreserving_hom f u a).
    Defined.

    Definition qa_rec : UAHom quotient_algebra B := Build_UAHom qa_rec_map.

    Definition qa_rec_beta (s : ua_sort σ) (x : A s) : qa_rec s (qa_class s x) = f s x
      := idpath.

    Lemma qa_rec_unique (g : UAHom quotient_algebra B) (e : forall s x, g s (qa_class s x) = f s x)
      : g = qa_rec.
    Proof.
      apply path_uahom. funext s. funext q. revert q.
      refine (Quotient_ind_hprop (Φ s) _ _). exact (e s).
    Defined.

  End QuotientRec.

  Theorem quotient_algebra_ump (B : UAlgebra σ)
    : {f : UAHom A B & HomCompatible Φ f} <~> UAHom quotient_algebra B.
  Proof.
    srapply equiv_adjointify.
    - intros [f R]. exact (qa_rec f R).
    - intro g. exists (uahom_compose g qa_hom). intros s x y r. exact (ap (g s) (qglue r)).
    - intro g. symmetry. apply qa_rec_unique. intros s x. reflexivity.
    - intros [f R]. apply path_sigma_hprop. by apply path_uahom.
  Defined.

End QuotientAlgebra.

Arguments qa_class {_ σ A} Φ {_} s x.
Arguments quotient_algebra {_ σ} A Φ {_}.

Example qa_class_paths `{Funext} {σ : Signature} (A : UAlgebra σ) (s : ua_sort σ)
  : IsEquiv (qa_class (A := A) (fun s => paths) s)
  := isequiv_qa_class A _ (fun _ _ _ p => p) s.
