(** Functorish type families. A family [F : Type -> Type] is functorish
    when it acts on maps and preserves identities; composition need not
    be preserved. Under univalence such an [F] carries equivalences to
    equivalences, and its action on an equivalence is transport along
    the path that univalence gives.

    Adapted from Coq-HoTT (commit fd312335), module Functorish (lines
    1–38); the Coq-HoTT contributors. The module is outside the closed
    core of Coq-HoTT (docs/standards/kernel.md), so it is re-proved
    here.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Functorish; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 38 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.Universe.

Local Open Scope path_scope.

Section Functorish.
Context `{Univalence}.

(* We do not need composition to be preserved. *)

Class Functorish (F : Type -> Type) := {
  fmap {A B} (f : A -> B) : F A -> F B ;
  fmap_idmap (A:Type) : fmap (idmap : A -> A) = idmap
}.

Global Arguments fmap F {FF} {A B} f _ : rename.
Global Arguments fmap_idmap F {FF A} : rename.

Context (F : Type -> Type).
Context {FF : Functorish F}.

Proposition isequiv_fmap {A B} (f : A -> B) `{IsEquiv _ _ f}
  : IsEquiv (fmap F f).
Proof.
  refine (equiv_induction (fun A' e => IsEquiv (fmap F e)) _ _ (Build_Equiv _ _ f _)).
  exact (transport _ (fmap_idmap F)^ _).
Defined. (* data: an instance of IsEquiv, whose inverse is computed with *)

Proposition fmap_agrees_with_univalence {A B} (f : A -> B) `{IsEquiv _ _ f}
  : fmap F f = equiv_path _ _ (ap F (path_universe f)).
Proof.
  refine (equiv_induction
    (fun A' e => fmap F e = equiv_path _ _ (ap F (path_universe e)))
    _ _ (Build_Equiv _ _ f _)).
  transitivity (idmap : F A -> F A).
  - apply fmap_idmap.
  - change (equiv_idmap A) with (equiv_path A A 1).
    rewrite (@eta_path_universe _ A A 1). exact 1.
Qed.

End Functorish.

(** The identity family is functorish, acting on a map by itself. *)
Definition functorish_idmap `{Univalence} : Functorish idmap
  := {| fmap A B f := f; fmap_idmap A := 1 |}.

Example fmap_functorish_idmap `{Univalence} {A B : Type} (f : A -> B) (a : A)
  : @fmap idmap functorish_idmap A B f a = f a
  := idpath.
