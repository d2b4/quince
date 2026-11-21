(** Group actions. An action of a group with operation [op] and unit
    [e] on a set [X] is a map [act : A -> X -> X] with [e · x = x] and
    [(g h) · x = g · (h · x)]. Each [act g] is then an equivalence with
    inverse [act g⁻¹]. A group acts on itself by left multiplication,
    on any set trivially, and on the left cosets of any subgroup by
    [g · [x] = [g x]]. An equivariant map commutes with the actions;
    identities and composites are equivariant, and the projection onto
    the cosets is equivariant from left multiplication.

    Translated from UniMath Algebra.GroupAction ([ActionStructure],
    [ac_assoc], [is_equivariant], [is_equivariant_comp]; the module
    names no author) into the Coq-HoTT foundation; reproved as a class
    over an explicit action map rather than a record of a set with a
    structure. Upstream's [left_mult g] is the map [x ↦ g · x] of an
    action, here [act g] and [action_equiv]; the action of a group on
    itself by left multiplication is the action underlying upstream's
    [trivialTorsor], without the torsor structure; the trivial action
    and the equivariance of the identity are original. Upstream's
    [is_equivariant_identity] is the structure identity statement for
    actions, not the identity map, and is not ported. The coset action
    is original, on the left cosets of Coq-HoTT
    Algebra.Groups.QuotientGroup ([LeftCoset]), which has no action.

    Contents:
    1. Actions
    2. Examples: left multiplication, trivial, cosets
    3. Equivariant maps

    Layer: Algebra.

    Provenance: UniMath; module UniMath.Algebra.GroupAction; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 750 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import Subgroup NormalSubgroup LeftCoset.

(** * 1. Actions *)

Class IsAction {A X : Type} (op : A -> A -> A) (e : A) (act : A -> X -> X) := {
  action_set :: IsHSet X ;
  action_unit : forall x : X, act e x = x ;
  action_op : forall (g h : A) (x : X), act (op g h) x = act g (act h x) }.

Arguments action_unit {A X op e} act {_} x.
Arguments action_op {A X op e} act {_} g h x.

Section Action.

  Context {A X : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (act : A -> X -> X) `{!IsAction op e act}.

  Lemma action_inv_l (g : A) (x : X) : act (inv g) (act g x) = x.
  Proof.
    refine ((action_op act _ _ x)^ @ _ @ action_unit act x). exact (ap (fun w => act w x) (group_inv_l g)).
  Qed.

  Lemma action_inv_r (g : A) (x : X) : act g (act (inv g) x) = x.
  Proof.
    refine ((action_op act _ _ x)^ @ _ @ action_unit act x). exact (ap (fun w => act w x) (group_inv_r g)).
  Qed.

  Definition action_equiv (g : A) : X <~> X
    := equiv_adjointify (act g) (act (inv g)) (action_inv_r g) (action_inv_l g).

  Example action_equiv_apply (g : A) (x : X) : action_equiv g x = act g x := idpath.

End Action.

(** * 2. Examples: left multiplication, trivial, cosets *)

Section Examples.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Global Instance isaction_left_mult : IsAction op e op.
  Proof.
    constructor.
    - exact _.
    - exact monoid_unit_l.
    - intros g h x. exact (sg_assoc g h x)^.
  Defined. (* data: an instance whose fields are computed with *)

  (** Not an instance: with [action_set] it would send the search for
      [IsHSet X] round a loop. *)
  Definition isaction_trivial {X : Type} `{IsHSet X} : IsAction op e (fun (_ : A) (x : X) => x).
  Proof. constructor; [exact _ | intro x; reflexivity | intros g h x; reflexivity]. Defined. (* data: its value is computed with *)

  Example action_equiv_trivial {X : Type} `{IsHSet X} (g : A) (x : X)
    : action_equiv (IsAction0 := isaction_trivial) (fun _ y => y) g x = x := idpath.

  Context (H : A -> Type) `{!IsSubgroup op e inv H}.

  Local Notation C := (left_cosets (op := op) (inv := inv) H).
  Local Notation cls := (lcoset (op := op) (inv := inv) H).

  Definition coset_act (g : A) : C -> C.
  Proof.
    srapply Quotient_rec.
    - intro x. exact (cls (op g x)).
    - intros x y r. apply lcoset_path. refine (transport H _ r). group_paths op e inv.
  Defined. (* data: its value is computed with *)

  Example coset_act_class (g x : A) : coset_act g (cls x) = cls (op g x) := idpath.

  Global Instance isaction_cosets : IsAction op e coset_act.
  Proof.
    constructor.
    - exact _.
    - srapply Quotient_ind_hprop. intro x. exact (ap cls (monoid_unit_l x)).
    - intros g h. srapply Quotient_ind_hprop. intro x. exact (ap cls (sg_assoc g h x)^).
  Defined. (* data: an instance whose fields are computed with *)

End Examples.

(** * 3. Equivariant maps *)

Definition IsEquivariant {A X Y : Type} (actX : A -> X -> X) (actY : A -> Y -> Y) (f : X -> Y) : Type
  := forall (g : A) (x : X), f (actX g x) = actY g (f x).

Example isequivariant_id {A X : Type} (act : A -> X -> X) : IsEquivariant act act idmap
  := fun _ _ => idpath.

Lemma isequivariant_compose {A X Y Z : Type} {actX : A -> X -> X} {actY : A -> Y -> Y}
  {actZ : A -> Z -> Z} (f : X -> Y) (k : Y -> Z)
  : IsEquivariant actX actY f -> IsEquivariant actY actZ k -> IsEquivariant actX actZ (k o f).
Proof. intros pf pk g x. exact (ap k (pf g x) @ pk g (f x)). Qed.

Example isequivariant_lcoset {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsGroup op e inv} (H : A -> Type) `{!IsSubgroup op e inv H}
  : IsEquivariant op (coset_act (e := e) H) (lcoset (op := op) (inv := inv) H)
  := fun _ _ => idpath.
