(** Homomorphisms of algebras for a signature. A family of maps, one
    for each sort, is a homomorphism when it commutes with every
    operation: applying an operation and then the map at its value sort
    is applying the map at each argument and then the operation. Being
    a homomorphism is a proposition, so homomorphisms form a set and two
    are equal when their families of maps are. The identity and
    composites are homomorphisms, composition is associative and
    unital, and the inverse of a homomorphism whose maps are
    equivalences is a homomorphism.

    Re-proved from Coq-HoTT Algebra.Universal.Homomorphism
    ([OpPreserving], [IsHomomorphism], [Homomorphism],
    [hset_homomorphism], [path_homomorphism], [homomorphism_id],
    [homomorphism_compose], [assoc_homomorphism_compose],
    [left_id_homomorphism_compose], [right_id_homomorphism_compose];
    the module names no author), for the finite arities of [UAlgebra].
    The wild-category instances are left out; the inverse of an
    isomorphism follows Coq-HoTT's Classes.theory.ua_homomorphism
    ([is_homomorphism_inv]), here under Funext, which upstream's
    induction on curried operations does not need.

    Contents:
    1. Homomorphisms
    2. Paths of homomorphisms
    3. Identities, composites and inverses

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Universal.Homomorphism,
    Classes.theory.ua_homomorphism; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 560 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.Algebra Require Import UAlgebra.

(** * 1. Homomorphisms *)

Section IsUAHom.

  Context {σ : Signature} {A B : UAlgebra σ} (f : forall s, A s -> B s).

  Definition OpPreserving {u : ua_symbol σ} (α : Operation A u) (β : Operation B u) : Type
    := forall a : DomOperation A u, f (ua_cod u) (α a) = β (fun i => f (ua_dom u i) (a i)).

  Global Instance ishprop_oppreserving `{Funext} {u : ua_symbol σ} (α : Operation A u)
    (β : Operation B u) : IsHProp (OpPreserving α β)
    := istrunc_forall.

  Class IsUAHom : Type := oppreserving_hom : forall u : ua_symbol σ, OpPreserving (ops A u) (ops B u).

  Global Instance ishprop_isuahom `{Funext} : IsHProp IsUAHom := istrunc_forall.

End IsUAHom.

Arguments oppreserving_hom {σ A B} f {_} u a.

Record UAHom {σ : Signature} (A B : UAlgebra σ) : Type := Build_UAHom {
  uahom_map : forall s, A s -> B s ;
  isuahom_uahom :: IsUAHom uahom_map }.

Arguments Build_UAHom {σ A B} uahom_map {isuahom_uahom}.
Arguments uahom_map {σ A B} _ s _.
Coercion uahom_map : UAHom >-> Funclass.

(** The constant map at zero is an endomorphism of the natural
    numbers under addition and zero. *)
Example uahom_zero_nat : UAHom nat_pointed_magma nat_pointed_magma.
Proof.
  refine (@Build_UAHom _ nat_pointed_magma nat_pointed_magma (fun _ _ => O) _). intros [|] a; reflexivity. Qed.

(** * 2. Paths of homomorphisms *)

Lemma apD10_uahom {σ : Signature} {A B : UAlgebra σ} {f g : UAHom A B}
  : f = g -> forall s, f s == g s.
Proof. intro p. by destruct p. Qed.

Definition SigUAHom {σ : Signature} (A B : UAlgebra σ) : Type
  := {h : forall s, A s -> B s & IsUAHom h}.

Lemma issig_uahom {σ : Signature} (A B : UAlgebra σ) : SigUAHom A B <~> UAHom A B.
Proof. issig. Defined. (* data: an equivalence, which the paths of homomorphisms unfold *)

Global Instance ishset_uahom `{Funext} {σ : Signature} (A B : UAlgebra σ) : IsHSet (UAHom A B).
Proof. exact (istrunc_equiv_istrunc _ (issig_uahom A B)). Qed.

Lemma path_uahom `{Funext} {σ : Signature} {A B : UAlgebra σ} (f g : UAHom A B)
  (p : uahom_map f = uahom_map g)
  : f = g.
Proof.
  apply (ap (issig_uahom A B)^-1)^-1.
  unfold issig_uahom; cbn.
  apply path_sigma_hprop.
  exact p.
Qed.

(** * 3. Identities, composites and inverses *)

Section UAHomCompose.

  Context {σ : Signature}.

  Global Instance isuahom_id (A : UAlgebra σ) : IsUAHom (fun s (x : A s) => x).
  Proof. intros u a. reflexivity. Defined. (* data: an instance whose fields are computed with *)

  Definition uahom_id (A : UAlgebra σ) : UAHom A A := Build_UAHom (fun s (x : A s) => x).

  Global Instance isuahom_compose {A B C : UAlgebra σ} (g : forall s, B s -> C s) `{!IsUAHom g}
    (f : forall s, A s -> B s) `{!IsUAHom f}
    : IsUAHom (fun s => g s o f s).
  Proof.
    intros u a. by rewrite <- (oppreserving_hom g), (oppreserving_hom f).
  Qed.

  Definition uahom_compose {A B C : UAlgebra σ} (g : UAHom B C) (f : UAHom A B) : UAHom A C
    := Build_UAHom (fun s => g s o f s).

  Lemma uahom_compose_assoc `{Funext} {A B C D : UAlgebra σ} (h : UAHom C D) (g : UAHom B C)
    (f : UAHom A B)
    : uahom_compose (uahom_compose h g) f = uahom_compose h (uahom_compose g f).
  Proof. by apply path_uahom. Qed.

  Lemma uahom_compose_id_l `{Funext} {A B : UAlgebra σ} (f : UAHom A B)
    : uahom_compose (uahom_id B) f = f.
  Proof. by apply path_uahom. Qed.

  Lemma uahom_compose_id_r `{Funext} {A B : UAlgebra σ} (f : UAHom A B)
    : uahom_compose f (uahom_id A) = f.
  Proof. by apply path_uahom. Qed.

  Global Instance isuahom_inverse `{Funext} {A B : UAlgebra σ} (f : forall s, A s -> B s) `{!IsUAHom f}
    `{!forall s, IsEquiv (f s)}
    : IsUAHom (fun s => (f s)^-1).
  Proof.
    intros u b. apply (equiv_inj (f (ua_cod u))).
    refine (eisretr _ _ @ _ @ (oppreserving_hom f u _)^).
    apply ap. funext i. exact (eisretr _ _)^.
  Qed.

End UAHomCompose.
