(** The loops of the type of short exact sequences of abelian groups
    at the split sequence [A -> A * B -> B]. Path data from the split
    sequence to itself are the homomorphisms [f : B -> A], each acting
    as [(a, b) |-> (a + f b, b)] ([abses_endomorphism_trivial]); under
    univalence these are the loops ([loops_abses]). A homomorphism
    [B -> A] also gives path data from any sequence [E] to itself,
    [e |-> e + i (f (p e))] ([hom_loops_data_abses]).

    Re-proved from Coq-HoTT Algebra.AbSES.Core
    ([abses_endomorphism_trivial], [loops_abses],
    [hom_loops_data_abses]). A homomorphism [B -> A] is a map with
    [IsGroupHom], where Coq-HoTT has [GroupHomomorphism]; the
    endomorphism of a homomorphism is [abses_split_endo], written out
    where Coq-HoTT builds it from [ab_biprod_rec] and
    [ab_biprod_corec].

    Contents:
    1. The loops of the split sequence

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbSES.Core
    (`abses_endomorphism_trivial` to `hom_loops_data_abses`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 753 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom AbSES AbSESPath AbSESPathData.

(** * 1. The loops of the split sequence *)

Section Loops.

  Context {B A : AbGroup}.

  (** A homomorphism [B -> A]. *)
  Local Notation abhom := {f : B -> A & IsGroupHom (abgroup_op B) (abgroup_op A) f}.

  (** The endomorphism [(a, b) |-> (a + f b, b)] of the split
      sequence. *)
  Definition abses_split_endo (f : abhom)
    : abses_path_data (abses_split B A) (abses_split B A).
  Proof.
    destruct f as [f hf].
    snrefine (fun x => (abgroup_op A (fst x) (f (snd x)), snd x); (_, _, _)).
    - constructor; intros [a b] [a' b']; cbn.
      apply path_prod; cbn; [|reflexivity].
      refine (ap (abgroup_op A _) (grouphom_op f b b') @ _).
      exact (abgroup_interchange _ _ _ _).
    - intro a; cbn.
      apply path_prod; cbn; [|reflexivity].
      exact (ap (abgroup_op A a) (grouphom_unit f) @ monoid_unit_r a).
    - intro x; reflexivity.
  Defined. (* data: path data, computed with *)

  (** Endomorphisms of the split sequence are homomorphisms [B -> A]. *)
  Lemma abses_endomorphism_trivial `{Funext}
    : abses_path_data (abses_split B A) (abses_split B A) <~> abhom.
  Proof.
    snapply equiv_adjointify.
    - intros [phi [[hom _] _]].
      exists (fun b => fst (phi (abgroup_unit A, b))).
      constructor; intros b b'.
      refine (ap (fun x => fst (phi x)) (path_prod' (monoid_unit_l _)^ idpath) @ _).
      exact (ap fst (grouphom_op phi (abgroup_unit A, b) (abgroup_unit A, b'))).
    - exact abses_split_endo.
    - intros [f hf].
      apply path_sigma_hprop, path_forall; intro b; cbn.
      exact (monoid_unit_l _).
    - intros [phi [[hom h] k]].
      apply path_sigma_hprop, path_forall; intros [a b]; cbn.
      apply path_prod; cbn.
      + refine (_ @ ap fst (grouphom_op phi (a, abgroup_unit B) (abgroup_unit A, b))^ @ _).
        * exact (ap (fun x => abgroup_op A x _) (ap fst (h a))^).
        * exact (ap (fun x => fst (phi x)) (path_prod' (monoid_unit_r a) (monoid_unit_l b))).
      + exact (k (a, b)).
  Defined. (* data: an equivalence, computed with *)

  (** The loops of the type of sequences, at the split sequence, are
      the homomorphisms [B -> A]. *)
  Definition loops_abses `{Univalence} : abhom <~> loops (pabses B A)
    := equiv_path_abses oE abses_endomorphism_trivial^-1.

  (** A homomorphism [f : B -> A] gives a loop at every sequence [E]:
      [e |-> e + i (f (p e))]. *)
  Definition hom_loops_data_abses (E : AbSES B A) (f : abhom) : abses_path_data E E.
  Proof.
    destruct f as [f hf].
    snrefine (fun e => abgroup_op E e (abses_inclusion E (f (abses_projection E e)));
              (_, _, _)).
    - constructor; intros x y.
      refine (ap (abgroup_op E _)
                (grouphom_op (fun e => abses_inclusion E (f (abses_projection E e))) x y)
              @ _).
      exact (abgroup_interchange _ _ _ _).
    - intro a.
      refine (ap (fun x => abgroup_op E _ (abses_inclusion E (f x))) (iscomplex_abses E a)
              @ _).
      refine (ap (abgroup_op E _) (grouphom_unit (fun b => abses_inclusion E (f b))) @ _).
      exact (monoid_unit_r _).
    - intro e; symmetry.
      refine (grouphom_op (abses_projection E) _ _ @ _).
      refine (ap (abgroup_op B _) (iscomplex_abses E _) @ _).
      exact (monoid_unit_r _).
  Defined. (* data: path data, computed with *)

End Loops.

Example abses_split_endo_apply {B A : AbGroup}
  (f : {f : B -> A & IsGroupHom (abgroup_op B) (abgroup_op A) f}) (a : A) (b : B)
  : (abses_split_endo f).1 (a, b) = (abgroup_op A a (f.1 b), b)
  := idpath.

Example hom_loops_data_abses_apply {B A : AbGroup} (E : AbSES B A)
  (f : {f : B -> A & IsGroupHom (abgroup_op B) (abgroup_op A) f}) (e : E)
  : (hom_loops_data_abses E f).1 e
    = abgroup_op E e (abses_inclusion E (f.1 (abses_projection E e)))
  := idpath.
