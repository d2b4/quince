(** Congruences of an algebra. A family of relations, one on each
    carrier, is compatible with an operation when arguments related
    position by position have related values, and a congruence is a
    family of equivalence relations compatible with every operation:
    the common generalisation of normal subgroups, ideals and
    submodules, which are the classes of zero of congruences. Being a
    congruence is a proposition. Equality is a congruence, the kernel
    of a homomorphism into an algebra, relating elements with equal
    images, is one, and the extension of a family of equivalence
    relations on variables to terms is a congruence of the term
    algebra.

    Re-proved from Coq-HoTT Algebra.Universal.Congruence
    ([OpCompatible], [OpsCompatible], [IsCongruence],
    [hprop_is_congruence], [HomCompatible]; the module names no author),
    Classes.theory.ua_first_isomorphism ([cong_ker], [is_congruence_ker])
    and Algebra.Universal.TermAlgebra
    ([is_congruence_extend_rel_term_algebra]), for the finite arities
    of [UAlgebra] and Hierarchy's [IsEquivRel]; compatibility of the
    kernel uses function extensionality on the uncurried arguments
    rather than induction on curried ones.

    Contents:
    1. Compatible relations and congruences
    2. Equality and kernels
    3. Congruences of the term algebra

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Universal.Congruence,
    Classes.theory.ua_first_isomorphism, Algebra.Universal.TermAlgebra; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 748 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Orders.
From Quince.Algebra Require Import UAlgebra UAHom UATerm UATermSet.

(** * 1. Compatible relations and congruences *)

Section Congruence.

  Context {σ : Signature} (A : UAlgebra σ) (Φ : forall s, Relation (A s)).

  Definition OpCompatible {u : ua_symbol σ} (f : Operation A u) : Type
    := forall a b : DomOperation A u,
       (forall i, Φ (ua_dom u i) (a i) (b i)) -> Φ (ua_cod u) (f a) (f b).

  Class OpsCompatible : Type := ops_compatible : forall u, OpCompatible (ops A u).

  Global Instance istrunc_opscompatible `{Funext} {n : trunc_index}
    `{!forall s x y, IsTrunc n (Φ s x y)}
    : IsTrunc n OpsCompatible
    := istrunc_forall.

  Class IsCongruence : Type := {
    congruence_equivrel :: forall s, IsEquivRel (Φ s) ;
    congruence_compatible :: OpsCompatible }.

  Global Instance ishprop_iscongruence `{Funext} : IsHProp IsCongruence.
  Proof.
    apply hprop_allpath. intros [a b] [c d].
    destruct (path_ishprop a c). apply ap. apply path_ishprop.
  Qed.

End Congruence.

Arguments ops_compatible {σ A Φ _} u a b r.
Arguments congruence_equivrel {σ A Φ _} s.

Definition HomCompatible {σ : Signature} {A B : UAlgebra σ} (Φ : forall s, Relation (A s))
  (f : forall s, A s -> B s)
  : Type
  := forall s (x y : A s), Φ s x y -> f s x = f s y.

(** * 2. Equality and kernels *)

Global Instance iscongruence_paths `{Funext} {σ : Signature} (A : UAlgebra σ)
  : IsCongruence A (fun s => paths).
Proof.
  constructor; [exact _ |]. intros u a b r. apply ap. funext i. exact (r i).
Qed.

Example homcompatible_paths {σ : Signature} {A B : UAlgebra σ} (f : forall s, A s -> B s)
  : HomCompatible (fun s => paths) f
  := fun s x y p => ap (f s) p.

Section Kernel.

  Context `{Funext} {σ : Signature} {A B : UAlgebra σ} (f : forall s, A s -> B s)
    `{!IsUAHom f}.

  Definition cong_ker (s : ua_sort σ) : Relation (A s) := fun x y => f s x = f s y.

  Global Instance isequivrel_cong_ker (s : ua_sort σ) : IsEquivRel (cong_ker s).
  Proof.
    constructor.
    - exact _.
    - intro x. reflexivity.
    - intros x y. exact inverse.
    - intros x y z. exact concat.
  Qed.

  Global Instance opscompatible_cong_ker : OpsCompatible A cong_ker.
  Proof.
    intros u a b r. unfold cong_ker.
    refine (oppreserving_hom f u a @ _ @ (oppreserving_hom f u b)^).
    apply ap. funext i. exact (r i).
  Defined. (* data: an instance whose fields are computed with *)

  Global Instance iscongruence_cong_ker : IsCongruence A cong_ker := {}.

  Example homcompatible_cong_ker : HomCompatible cong_ker f := fun s x y r => r.

End Kernel.

(** * 3. Congruences of the term algebra *)

Global Instance iscongruence_extend_rel `{Funext} {σ : Signature} (C : Carriers σ)
  `{!forall s, IsHSet (C s)} (R : forall s, Relation (C s)) `{!forall s, IsEquivRel (R s)}
  : IsCongruence (term_algebra C) (fun s => @extend_rel σ C R s).
Proof.
  constructor; [exact _ |]. intros u a b c. exists idpath. intro i. apply c.
Qed.
