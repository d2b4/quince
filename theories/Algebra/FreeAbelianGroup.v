(** Free abelian groups. An abelian group [F] with a map [i : S -> F] is
    free on [S] when every map from [S] into an abelian group extends
    along [i] to a homomorphism, uniquely: the type of homomorphisms
    out of [F] restricting to a given map is contractible. The
    abelianisation of the free group on [S] is free on [S]: a map
    [f : S -> B] extends to the free group and then, [B] being abelian,
    to its abelianisation, and two homomorphisms agreeing on generators
    agree on the free group and so on its abelianisation.

    Re-proved from Coq-HoTT Algebra.AbGroups.FreeAbelianGroup
    ([FactorsThroughFreeAbGroup], [IsFreeAbGroupOn], [IsFreeAbGroup],
    [isfreeabgroup_isfreeabgroupon], [FreeAbGroup], [freeabgroup_in],
    [FreeAbGroup_rec], [FreeAbGroup_rec_beta_in],
    [FreeAbGroup_ind_homotopy], [isfreeabgroup_freeabgroup]) onto the
    Quince tower. Differences: the universal property quantifies over
    carriers with explicit operations, as AbelianizationUnique's
    [IsAbelianization] does, not over bundled abelian groups; the free
    abelian group is Abelianization's derived quotient of FreeGroup's
    free group, and its freeness is proved directly, since Quince has
    no class of free groups for upstream's
    [isfreeabgroupon_isabelianization_isfreegroup]; the functor
    instances are left out.

    Contents:
    1. Free abelian groups on a type
    2. The free abelian group
    3. Its freeness

    Layer: Algebra.
    Dependencies: GroupHom, AbHom, FreeGroupWords, FreeGroup,
    Abelianization; Hierarchy Operations, Notations, Monoid, Group,
    AlgebraStructures; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom AbHom FreeGroupWords FreeGroup Abelianization.

(** * 1. Free abelian groups on a type *)

(** The homomorphisms out of [F] restricting along [i] to [g]. *)
Definition FactorsThroughFreeAbGroup {S F : Type} (opF : F -> F -> F) (i : S -> F)
  {C : Type} (opC : C -> C -> C) (g : S -> C) : Type
  := {h : hom_carrier (opA := opF) (opB := opC) & forall s, h.1 (i s) = g s}.

Class IsFreeAbGroupOn (S : Type) {F : Type} (opF : F -> F -> F) (i : S -> F) :=
  contr_isfreeabgroupon : forall (C : Type) (opC : C -> C -> C) (eC : C) (invC : C -> C)
    `{!IsAbGroup opC eC invC} (g : S -> C), Contr (FactorsThroughFreeAbGroup opF i opC g).

(** An abelian group is free when it is free on some type, its basis. *)
Definition IsFreeAbGroup {F : Type} (opF : F -> F -> F) : Type
  := {S : Type & {i : S -> F & IsFreeAbGroupOn S opF i}}.

Definition isfreeabgroup_isfreeabgroupon (S : Type) {F : Type} (opF : F -> F -> F) (i : S -> F)
  (H : IsFreeAbGroupOn S opF i) : IsFreeAbGroup opF
  := (S; i; H).

Example factorsthroughfreeabgroup_unfold {S F C : Type} (opF : F -> F -> F) (i : S -> F)
  (opC : C -> C -> C) (g : S -> C)
  : FactorsThroughFreeAbGroup opF i opC g
    = {h : hom_carrier (opA := opF) (opB := opC) & forall s, h.1 (i s) = g s}
  := idpath.

(** * 2. The free abelian group *)

Section FreeAbGroup.

  Context (S : Type).

  Definition free_abgroup_carrier : Type
    := abel (op := @fg_mul S) (e := fg_unit) (inv := fg_inv).

  Definition free_abgroup_op : free_abgroup_carrier -> free_abgroup_carrier -> free_abgroup_carrier
    := abel_op (op := @fg_mul S) (e := fg_unit) (inv := fg_inv).

  Definition free_abgroup : AbGroup := abel_group (op := @fg_mul S) (e := fg_unit) (inv := fg_inv).

  Definition freeabgroup_in (s : S) : free_abgroup_carrier := abel_class (fg_gen s).

  Example free_abgroup_unit : abgroup_unit free_abgroup = abel_class fg_unit := idpath.

  Context {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsAbGroup opB eB invB}.

  Definition freeabgroup_rec (f : S -> B) : free_abgroup_carrier -> B
    := abel_rec (fg_rec (eB := eB) (invB := invB) f).

  Example freeabgroup_rec_class (f : S -> B) (w : fg_carrier S)
    : freeabgroup_rec f (abel_class w) = fg_rec (eB := eB) (invB := invB) f w := idpath.

  Global Instance isgrouphom_freeabgroup_rec (f : S -> B)
    : IsGroupHom free_abgroup_op opB (freeabgroup_rec f) := isgrouphom_abel_rec _.

  Lemma freeabgroup_rec_beta_in (f : S -> B) (s : S) : freeabgroup_rec f (freeabgroup_in s) = f s.
  Proof. exact (fg_rec_gen f s). Qed.

  (** Two homomorphisms agreeing on the generators are equal. *)
  Theorem freeabgroup_ind_homotopy (h k : free_abgroup_carrier -> B)
    `{!IsGroupHom free_abgroup_op opB h} `{!IsGroupHom free_abgroup_op opB k}
    (p : forall s, h (freeabgroup_in s) = k (freeabgroup_in s)) : forall z, h z = k z.
  Proof.
    pose (f := k o freeabgroup_in).
    assert (u : forall l : free_abgroup_carrier -> B, IsGroupHom free_abgroup_op opB l ->
                (forall s, l (freeabgroup_in s) = f s) -> forall z, l z = freeabgroup_rec f z).
    { intros l hl q. apply (abel_rec_unique _ l).
      exact (fg_rec_unique f (l o abel_class) q). }
    intro z. exact (u h _ p z @ (u k _ (fun _ => idpath) z)^).
  Qed.

End FreeAbGroup.

(** * 3. Its freeness *)

Global Instance isfreeabgroupon_free_abgroup `{Funext} (S : Type)
  : IsFreeAbGroupOn S (free_abgroup_op S) (freeabgroup_in S).
Proof.
  intros C opC eC invC ? g. srapply Build_Contr.
  - exact ((freeabgroup_rec S g; isgrouphom_freeabgroup_rec S g); freeabgroup_rec_beta_in S g).
  - intros [[h hh] p]. apply path_sigma_hprop. apply path_sigma_hprop. apply path_forall.
    exact (freeabgroup_ind_homotopy S _ _ (fun s => freeabgroup_rec_beta_in S g s @ (p s)^)).
Qed.

Definition isfreeabgroup_free_abgroup `{Funext} (S : Type) : IsFreeAbGroup (free_abgroup_op S)
  := isfreeabgroup_isfreeabgroupon S _ (freeabgroup_in S) _.

(** Extending [tt ↦ true] from [Unit] into the two-element group sends
    the generator to [true]. *)
Example freeabgroup_rec_xorb
  : freeabgroup_rec Unit (opB := xorb) (eB := false) (invB := idmap)
      (IsAbGroup0 := isabgroup_xorb) (fun _ => true) (freeabgroup_in Unit tt) = true
  := idpath.
