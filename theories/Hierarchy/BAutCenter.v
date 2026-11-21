(** The centers of [BAut X]. A section of a family [P] of sets over
    [BAut X] is an element of [P X] fixed by every automorphism of [X]
    ([baut_ind_hset]). So for a set [X], the loops of every element of
    [BAut X], chosen together, are the automorphisms of [X] commuting
    with every automorphism, the center of its automorphism group
    ([center_baut]); for a 1-type [X], the 2-loops chosen together are
    the families of loops [f x : x = x] natural in the automorphisms of
    [X] ([center2_baut]). Each takes the identity to the identity.

    Re-proved from Coq-HoTT (commit fd312335), module Universes.BAut,
    lines 98–228; the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md).

    Contents:
    1. Sections of families of sets
    2. The center
    3. The 2-center
    4. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Universes.BAut (lines 98–228); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 122 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import BAut MerelyRecHSet.

Local Open Scope type_scope.
Local Open Scope path_scope.

(** * 1. Sections of families of sets *)

(** The following lemma says that to define a section of a family [P] of hsets over [BAut X], it is equivalent to define an element of [P X] which is fixed by all automorphisms of [X]. *)
Lemma baut_ind_hset `{Univalence} X
      (** It ought to be possible to allow more generally [P : BAut X -> Type], but the proof would get more complicated, and this version suffices for present applications. *)
      (P : Type -> Type) `{forall (Z : BAut X), IsHSet (P Z)}
: { e : P (point (BAut X)) &
    forall g : X <~> X, transport P (path_universe g) e = e }
  <~> (forall (Z:BAut X), P Z).
Proof.
  refine (equiv_sig_ind _ oE _).
  (** We use the fact that maps out of a propositional truncation into an hset are equivalent to weakly constant functions. *)
  refine ((equiv_functor_forall'
             (P := fun Z => { f : (Z=X) -> P Z & WeaklyConstant f })
             1
             (fun Z => equiv_merely_rec_hset_if_domain _ _)) oE _); simpl.
  { intros p. change (IsHSet (P (BAut_pr1 X (Z ; tr p)))). exact _. }
  unfold WeaklyConstant.
  (** Now we peel away a bunch of contractible types. *)
  refine (equiv_sig_coind _ _ oE _).
  srapply equiv_functor_sigma'.
  1:exact (equiv_paths_ind_r X (fun x _ => P x)).
  intros p; cbn.
  refine (equiv_paths_ind_r X _ oE _).
  srapply equiv_functor_forall'.
  1:apply equiv_equiv_path.
  intros e; cbn.
  refine (_ oE equiv_moveL_transport_V _ _ _ _).
  apply equiv_concat_r.
  rewrite path_universe_transport_idmap, paths_ind_r_transport.
  reflexivity.
Defined. (* data: an equivalence *)

(** * 2. The center *)

(** This implies that if [X] is a set, then the center of [BAut X] is the set of automorphisms of [X] that commute with every other automorphism (i.e. the center, in the usual sense, of the group of automorphisms of [X]). *)

Definition center_baut `{Univalence} X `{IsHSet X}
: { f : X <~> X & forall g:X<~>X, g o f == f o g }
  <~> (forall Z:BAut X, Z = Z).
Proof.
  refine (equiv_functor_forall_id
            (fun Z => equiv_path_sigma_hprop Z Z) oE _).
  refine (baut_ind_hset X (fun Z => Z = Z) oE _).
  simpl.
  refine (equiv_functor_sigma' (equiv_path_universe X X) _); intros f.
  apply equiv_functor_forall_id; intros g; simpl.
  refine (_ oE equiv_path_arrow _ _).
  refine (_ oE equiv_path_equiv (g oE f) (f oE g)).
  revert g. equiv_intro (equiv_path X X) g.
  revert f. equiv_intro (equiv_path X X) f.
  refine (_ oE equiv_concat_l (equiv_path_pp _ _) _).
  refine (_ oE equiv_concat_r (equiv_path_pp _ _)^ _).
  refine (_ oE (equiv_ap (equiv_path X X) _ _)^-1).
  refine (equiv_concat_l (transport_paths_lr _ _) _ oE _).
  refine (equiv_concat_l (concat_pp_p _ _ _) _ oE _).
  refine (equiv_moveR_Vp _ _ _ oE _).
  refine (equiv_concat_l _ _ oE equiv_concat_r _ _).
  - apply concat2; apply eissect.
  - symmetry; apply concat2; apply eissect.
Defined. (* data: an equivalence *)

(** We show that this equivalence takes the identity equivalence to the identity in the center.  We have to be careful in this proof never to [simpl] or [unfold] too many things, or Coq will produce gigantic terms that take it forever to compute with. *)
Definition id_center_baut `{Univalence} X `{IsHSet X}
: center_baut X (exist
                   (fun (f:X<~>X) => forall (g:X<~>X), g o f == f o g)
                   (equiv_idmap X)
                   (fun (g:X<~>X) (x:X) => idpath (g x)))
  = fun Z => idpath Z.
Proof.
  apply path_forall; intros Z.
  assert (IsHSet (Z.1 = Z.1)) by exact _.
  baut_reduce.
  exact (ap (path_sigma_hprop _ _) path_universe_1
            @ path_sigma_hprop_1 _).
Qed.

(** * 3. The 2-center *)

(** Similarly, if [X] is a 1-type, we can characterize the 2-center of [BAut X]. *)

(** Coq is too eager about unfolding some things appearing in this proof. *)
Section Center2BAut.
  Local Arguments equiv_path_equiv : simpl never.
  Local Arguments equiv_path2_universe : simpl never.

  Definition center2_baut `{Univalence} X `{IsTrunc 1 X}
  : { f : forall x:X, x=x & forall (g:X<~>X) (x:X), ap g (f x) = f (g x) }
      <~> (forall Z:BAut X, (idpath Z) = (idpath Z)).
  Proof.
    refine ((equiv_functor_forall_id
               (fun Z => (equiv_concat_lr _ _)
                           oE (equiv_ap (equiv_path_sigma_hprop Z Z) 1%path 1%path))) oE _).
    { symmetry; apply path_sigma_hprop_1. }
    { apply path_sigma_hprop_1. }
    assert (forall Z:BAut X, IsHSet (idpath Z.1 = idpath Z.1)) by exact _.
    refine (baut_ind_hset X (fun Z => idpath Z = idpath Z) oE _).
    simple refine (equiv_functor_sigma' _ _).
    { refine (_ oE equiv_path2_universe 1 1).
      apply equiv_concat_lr.
      - symmetry; exact path_universe_1.
      - exact path_universe_1. }
    intros f.
    apply equiv_functor_forall_id; intros g.
    refine (_ oE equiv_path3_universe _ _).
    refine (dpath_paths2 (path_universe g) _ _ oE _).
    cbn.
    change (equiv_idmap X == equiv_idmap X) in f.
    refine (equiv_concat_lr _ _).
    - refine (_ @ (path2_universe_postcompose_idmap f g)^).
      abstract (rewrite !whiskerR_pp, !concat_pp_p; reflexivity).
    - refine (path2_universe_precompose_idmap f g @ _).
      abstract (rewrite !whiskerL_pp, !concat_pp_p; reflexivity).
  Defined. (* data: an equivalence *)

  (** Once again we compute it on the identity.  In this case it seems to be unavoidable to do some [simpl]ing (or at least [cbn]ing), making this proof somewhat slower. *)
  Definition id_center2_baut `{Univalence} X `{IsTrunc 1 X}
  : center2_baut X (exist
                      (fun (f:forall x:X, x=x) =>
                         forall (g:X<~>X) (x:X), ap g (f x) = f (g x))
                      (fun x => idpath x)
                      (fun (g:X<~>X) (x:X) => idpath (idpath (g x))))
    = fun Z => idpath (idpath Z).
  Proof.
    apply path_forall; intros Z.
    assert (IsHSet (idpath Z.1 = idpath Z.1)) by exact _.
    baut_reduce.
    cbn.
    rewrite equiv_path2_universe_1.
    rewrite concat_p1, concat_Vp.
    cbn.
    rewrite concat_p1; apply concat_Vp.
  Qed.

End Center2BAut.

(** * 4. Examples *)

(** The identity of [Bool] is central, and gives the constant loop. *)
Example center_baut_bool_id `{Univalence}
  : center_baut Bool (exist (fun f : Bool <~> Bool => forall g : Bool <~> Bool, g o f == f o g)
                       (equiv_idmap Bool) (fun g x => idpath (g x)))
    = fun Z => idpath Z
  := id_center_baut Bool.

(** A family of sets constant at [Bool] over [BAut Unit]: its sections
    are elements of [Bool] fixed by the automorphisms of [Unit]. *)
Example baut_ind_hset_unit `{Univalence}
  : { e : Bool & forall g : Unit <~> Unit,
        transport (fun _ => Bool) (path_universe g) e = e }
    <~> (BAut Unit -> Bool)
  := baut_ind_hset Unit (fun _ => Bool).
