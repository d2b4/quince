(** Subalgebras and isomorphisms. A family of predicates on the carriers
    of an algebra is closed under an operation when arguments
    satisfying it have a value satisfying it; a family of propositions
    closed under every operation picks out a subalgebra, whose carriers
    are the elements satisfying the predicate, with the operations
    restricted. The inclusion is a homomorphism, and an isomorphism
    when every element satisfies the predicate. The image of a
    homomorphism, the elements merely in the image, is closed under the
    operations by finite choice, so it is a subalgebra. An isomorphism
    is a homomorphism whose maps are equivalences; its inverse and the
    composite of two are isomorphisms.

    Re-proved from Coq-HoTT Classes.theory.ua_subalgebra
    ([ClosedUnderOp], [IsClosedUnderOps], [IsSubalgebraPredicate],
    [hprop_is_subalgebra_predicate], [carriers_subalgebra],
    [ops_subalgebra], [Subalgebra], [hom_inc_subalgebra],
    [is_isomorphism_inc_improper_subalgebra]),
    Classes.theory.ua_first_isomorphism ([in_image_hom],
    [is_subalgebra_predicate_in_image_hom]) and
    Classes.theory.ua_homomorphism ([IsIsomorphism],
    [is_isomorphism_inv], [is_isomorphism_compose]); the modules name no
    author. Restated for the uncurried finite arities of [UAlgebra]:
    closure of the image uses [fin_merely_choice] rather than
    recursion on a list of sorts, and the inverse of an isomorphism
    assumes Funext, which upstream's [is_isomorphism_inv] does not.

    Contents:
    1. Predicates closed under the operations
    2. Subalgebras and the inclusion
    3. The image of a homomorphism
    4. Isomorphisms

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Classes.theory.ua_subalgebra,
    ua_first_isomorphism, ua_homomorphism; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 834 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets FinQuotient.
From Quince.Algebra Require Import UAlgebra UAHom.

(** * 1. Predicates closed under the operations *)

Section Closed.

  Context {σ : Signature} (A : UAlgebra σ) (P : forall s, A s -> Type).

  Definition ClosedUnderOp {u : ua_symbol σ} (f : Operation A u) : Type
    := forall a : DomOperation A u, (forall i, P (ua_dom u i) (a i)) -> P (ua_cod u) (f a).

  Definition IsClosedUnderOps : Type := forall u, ClosedUnderOp (ops A u).

  Class IsSubalgebraPredicate : Type := {
    subalgebra_hprop :: forall s x, IsHProp (P s x) ;
    subalgebra_closed : IsClosedUnderOps }.

  Global Instance ishprop_issubalgebrapredicate `{Funext} : IsHProp IsSubalgebraPredicate.
  Proof.
    apply hprop_allpath. intros [a b] [c d].
    destruct (path_ishprop a c). apply ap. apply path_ishprop.
  Qed.

End Closed.

Arguments subalgebra_closed {σ A P _} u a p.

Example issubalgebrapredicate_unit {σ : Signature} (A : UAlgebra σ)
  : IsSubalgebraPredicate A (fun _ _ => Unit)
  := {| subalgebra_closed := fun _ _ _ => tt |}.

(** * 2. Subalgebras and the inclusion *)

Section Subalgebra.

  Context {σ : Signature} (A : UAlgebra σ) (P : forall s, A s -> Type)
    `{!IsSubalgebraPredicate A P}.

  Definition sub_carriers : Carriers σ := fun s => {x : A s & P s x}.

  Definition sub_op (u : ua_symbol σ) : Operation sub_carriers u
    := fun a => (ops A u (fun i => (a i).1); subalgebra_closed u _ (fun i => (a i).2)).

  Definition subalgebra : UAlgebra σ := Build_UAlgebra sub_carriers sub_op.

  Definition sub_inc (s : ua_sort σ) : subalgebra s -> A s := pr1.

  Global Instance isuahom_sub_inc : IsUAHom sub_inc.
  Proof. intros u a. reflexivity. Qed.

  Definition sub_inc_hom : UAHom subalgebra A := Build_UAHom sub_inc.

  Lemma isequiv_sub_inc (h : forall s x, P s x) (s : ua_sort σ) : IsEquiv (sub_inc s).
  Proof.
    srapply isequiv_adjointify.
    - exact (fun x => (x; h s x)).
    - intro x. reflexivity.
    - intro x. by apply path_sigma_hprop.
  Qed.

End Subalgebra.

Arguments subalgebra {σ} A P {_}.
Arguments sub_inc {σ A} P {_} s x.

(** * 3. The image of a homomorphism *)

Section Image.

  Context `{Funext} {σ : Signature} {A B : UAlgebra σ} (f : forall s, A s -> B s)
    `{!IsUAHom f}.

  Definition in_image (s : ua_sort σ) (y : B s) : Type := merely (hfiber (f s) y).

  Lemma closed_in_image : IsClosedUnderOps B in_image.
  Proof.
    intros u b p. refine (Trunc_rec _ (fin_merely_choice _ _ p)). intro a.
    refine (tr (ops A u (fun i => (a i).1); oppreserving_hom f u _ @ _)).
    apply ap. funext i. exact (a i).2.
  Qed.

  Global Instance issubalgebrapredicate_in_image : IsSubalgebraPredicate B in_image
    := {| subalgebra_closed := closed_in_image |}.

  Example in_image_value (s : ua_sort σ) (x : A s) : in_image s (f s x) := tr (x; idpath).

End Image.

(** * 4. Isomorphisms *)

Class IsUAIso {σ : Signature} {A B : UAlgebra σ} (f : forall s, A s -> B s) : Type := {
  uaiso_hom :: IsUAHom f ;
  uaiso_isequiv :: forall s, IsEquiv (f s) }.

Global Instance isuaiso_id {σ : Signature} (A : UAlgebra σ) : IsUAIso (fun s (x : A s) => x)
  := {| uaiso_isequiv := fun s => isequiv_idmap (A s) |}.

Global Instance isuaiso_inverse `{Funext} {σ : Signature} {A B : UAlgebra σ}
  (f : forall s, A s -> B s) `{!IsUAIso f}
  : IsUAIso (fun s => (f s)^-1)
  := {| uaiso_hom := isuahom_inverse f |}.

Global Instance isuaiso_compose {σ : Signature} {A B C : UAlgebra σ} (g : forall s, B s -> C s)
  `{!IsUAIso g} (f : forall s, A s -> B s) `{!IsUAIso f}
  : IsUAIso (fun s => g s o f s)
  := {| uaiso_hom := isuahom_compose g f |}.

Definition isuaiso_sub_inc {σ : Signature} (A : UAlgebra σ) (P : forall s, A s -> Type)
  `{!IsSubalgebraPredicate A P} (h : forall s x, P s x)
  : IsUAIso (sub_inc P)
  := {| uaiso_isequiv := isequiv_sub_inc A P h |}.
