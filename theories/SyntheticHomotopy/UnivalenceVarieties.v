(** Varieties of univalence. Univalence follows from weak univalence,
    a map from equivalences to paths that [equiv_path] undoes, with no
    uniqueness rule; given funext, from its form for incoherent
    equivalences, and from very weak univalence, I. Orton and
    A. Pitts' few special cases: [A = {a : A & Unit}], the exchange of
    two sigma types, a contractible type equal to [Unit], and the
    transports along the first two.

    Adapted from Coq-HoTT (commit fd312335), module
    Metatheory.UnivalenceVarieties; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, over
    SyntheticHomotopy/Retract for upstream's Idempotents. The fields of
    [VeryWeakUnivalence] carry the prefix [vwu_]; upstream's [unit],
    [flip] and [contract] would shadow the kernel's [flip].

    Contents:
    1. Weak, incoherent and very weak univalence
    2. Each implies univalence

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Metatheory.UnivalenceVarieties; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 79 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.SyntheticHomotopy Require Import FunextVarieties Retract.

Local Open Scope path_scope.

(** * 1. Weak, incoherent and very weak univalence *)

(** Equivalences become paths, with a computation rule and no
    uniqueness rule. *)
Definition WeakUnivalence :=
  { etop : forall A B, (A <~> B) -> (A = B) &
    forall A B (f : A <~> B), equiv_path A B (etop A B f) = f }.

(** The same for incoherent equivalences, with a pointwise computation
    rule. *)
Definition IncoherentWeakUnivalence :=
  { etop : forall A B (f : A -> B) (g : B -> A),
      (f o g == idmap) -> (g o f == idmap) -> (A = B) &
    forall A B f g H K, equiv_path A B (etop A B f g H K) == f }.

(** Orton and Pitts' special cases. *)
Record VeryWeakUnivalence :=
  { vwu_unit : forall A, A = { a : A & Unit };
    vwu_flip : forall A B (C : A -> B -> Type),
        { a : A & { b : B & C a b }} = { b : B & { a : A & C a b }};
    vwu_contract : forall A, Contr A -> A = Unit;
    vwu_unit_comp : forall A a, transport idmap (vwu_unit A) a = (a; tt);
    vwu_flip_comp : forall A B C (a : A) (b : B) (c : C a b),
        transport idmap (vwu_flip A B C) (a ; (b ; c)) = (b ; (a ; c))
  }.

(** Weak univalence's computation rule at the identity equivalence. *)
Example WeakUnivalence_idmap (wu : WeakUnivalence) (A : Type)
  : equiv_path A A (wu.1 A A equiv_idmap) = equiv_idmap
  := wu.2 A A equiv_idmap.

(** * 2. Each implies univalence *)

(** [{B & A = B}] is contractible and [{B & A <~> B}] a retract of it,
    so contractible; [equiv_path] is then an equivalence on total
    spaces, so on fibres. *)
Theorem WeakUnivalence_implies_Univalence :
  WeakUnivalence -> Univalence_type.
Proof.
  intros [etop H] A.
  apply isequiv_from_functor_sigma.
  srapply isequiv_contr_contr.
  srapply (contr_retracttype
            (Build_RetractOf _ _
                             (fun Be => (Be.1 ; equiv_path A Be.1 Be.2))
                             (fun Bf => (Bf.1 ; etop A Bf.1 Bf.2))
                             _)).
  intros [B f].
  refine (path_sigma' (fun B => A <~> B) 1 (H A B f)).
Qed.

(** These two need funext, so unlike univalence they probably do not
    give it. *)
Theorem IncoherentWeakUnivalence_implies_Univalence `{Funext} :
  IncoherentWeakUnivalence -> Univalence_type.
Proof.
  intros [etop K].
  apply WeakUnivalence_implies_Univalence.
  transparent assert (etop' : (forall A B, (A <~> B) -> (A = B))).
  { intros A B f.
    refine (etop A B f f^-1 _ _).
    - intros x; apply eisretr.
    - intros x; apply eissect. }
  exists etop'.
  intros A B f.
  apply path_equiv, path_arrow, K.
Qed.

(** An equivalence [f : A <~> B] gives the path
    [A = {a : A & {b : B & f a = b}} = {b : B & {a : A & f a = b}} = B],
    the middle by [vwu_flip] and the ends by [vwu_unit] and
    contractibility of the fibres. *)
Theorem VeryWeakUnivalence_implies_Univalence `{Funext} :
  VeryWeakUnivalence -> Univalence_type.
Proof.
  intros vwu. apply WeakUnivalence_implies_Univalence.
  simple refine (_;_).
  { intros A B f.
    refine (vwu_unit vwu A @ _ @ (vwu_unit vwu B)^).
    refine (_ @ vwu_flip vwu A B (fun a b => f a = b) @ _).
    - apply ap, path_arrow; intros a.
      symmetry; rapply (vwu_contract vwu).
    - apply ap, path_arrow; intros b.
      apply (vwu_contract vwu); exact _. }
  { intros A B f.
    apply path_equiv, path_arrow; intros a; cbn.
    rewrite !transport_pp.
    refine (moveR_transport_V idmap (vwu_unit vwu B) _ (f a) _).
    rewrite !(vwu_unit_comp vwu).
    rewrite <- !(transport_compose idmap sig).
    rewrite (transport_sigma' (C := fun P (a0 : A) => P a0)); cbn.
    refine (ap _ _ @ _).
    1:{ apply ap, ap.
        exact (path_contr _ (f a ; 1)). }
    rewrite (vwu_flip_comp vwu).
    rewrite transport_sigma'; cbn.
    apply ap, path_contr. }
Qed.
