(** The tactic [linarith]: linear arithmetic over any ordered field. A
    goal [a < b] or [a ≤ b] is negated by trichotomy, the order
    hypotheses over the same field are added to it as premises, and
    the resulting chain of implications into [Empty] is reified by Ltac
    into linear terms over an environment of atoms, so that its
    denotation is the goal itself up to conversion. LinarithSound.v's
    [linarith_sound] then reduces the goal to a Boolean check, which
    [vm_compute] decides.

    Original. The user interface follows Rocq Stdlib's Lra
    (rocq-stdlib 9.1.0) and the name Mathlib's [linarith]; there is no
    plugin and no certificate search, only FourierMotzkin.v's
    elimination. A product is linear when one factor is free of atoms,
    and an inverse when its argument is, so [x / 2] is half of [x];
    any other product or inverse, and any other subterm, is an atom.

    Contents:
    1. Atoms
    2. Reification
    3. The tactic

    Layer: Numbers.
    Dependencies: LinarithSound, LinearTerm, Rationals, OfQ, Hierarchy
    Operations, Notations, Orders, OrderedRing, HoTT Basics, Types,
    Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Numbers Require Import Rationals OfQ LinearTerm LinarithSound.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Atoms *)

Ltac linarith_find x l :=
  lazymatch l with
  | nil => constr:(@None nat)
  | cons x _ => constr:(Some O)
  | cons _ ?l' =>
      let r := linarith_find x l' in
      lazymatch r with
      | Some ?n => constr:(Some (S n))
      | None => constr:(@None nat)
      end
  end.

Ltac linarith_length l :=
  lazymatch l with
  | nil => constr:(O)
  | cons _ ?l' => let n := linarith_length l' in constr:(S n)
  end.

Ltac linarith_snoc x l :=
  lazymatch l with
  | @nil ?T => constr:(@cons T x (@nil T))
  | cons ?y ?l' => let r := linarith_snoc x l' in constr:(cons y r)
  end.

(** An atom is numbered by its first position in [l], appended if new. *)
Ltac linarith_atom x l :=
  let r := linarith_find x l in
  lazymatch r with
  | Some ?n => constr:((lin_var n, l))
  | None =>
      let n := linarith_length l in
      let l' := linarith_snoc x l in
      constr:((lin_var n, l'))
  end.

(** * 2. Reification *)

Ltac linarith_has_var t :=
  lazymatch t with
  | context [lin_var _] => constr:(true)
  | _ => constr:(false)
  end.

(** A product with a factor free of atoms is reified as a product, and
    the inverse of a term free of atoms as an inverse; any other product
    or inverse is an atom. *)
Ltac linarith_reify t l :=
  lazymatch t with
  | @zero _ _ => constr:((lin_zero, l))
  | @one _ _ => constr:((lin_one, l))
  | @plus _ _ ?a ?b =>
      let ra := linarith_reify a l in
      lazymatch ra with
      | (?ta, ?la) =>
          let rb := linarith_reify b la in
          lazymatch rb with (?tb, ?lb) => constr:((lin_add ta tb, lb)) end
      end
  | @mult _ _ ?a ?b =>
      let ra := linarith_reify a l in
      lazymatch ra with
      | (?ta, ?la) =>
          let rb := linarith_reify b la in
          lazymatch rb with
          | (?tb, ?lb) =>
              let va := linarith_has_var ta in
              let vb := linarith_has_var tb in
              lazymatch constr:((va, vb)) with
              | (true, true) => linarith_atom t l
              | _ => constr:((lin_mult ta tb, lb))
              end
          end
      end
  | @neg _ _ ?a =>
      let ra := linarith_reify a l in
      lazymatch ra with (?ta, ?la) => constr:((lin_neg ta, la)) end
  | @inv _ _ ?a =>
      let ra := linarith_reify a l in
      lazymatch ra with
      | (?ta, ?la) =>
          let va := linarith_has_var ta in
          lazymatch va with
          | false => constr:((lin_inv ta, la))
          | true => linarith_atom t l
          end
      end
  | @of_Q _ _ _ _ _ _ _ _ _ _ ?q => constr:((lin_const q, l))
  | _ => linarith_atom t l
  end.

Ltac linarith_reify_rel x y l :=
  let rx := linarith_reify x l in
  lazymatch rx with
  | (?tx, ?lx) =>
      let ry := linarith_reify y lx in
      lazymatch ry with (?ty, ?ly) => constr:((tx, ty, ly)) end
  end.

(** A goal [T1 -> ... -> Tn -> Empty] of order relations. *)
Ltac linarith_reify_hyps g l :=
  lazymatch g with
  | Empty => constr:((@nil LinHyp, l))
  | (@lt _ _ ?x ?y -> ?g') =>
      let r := linarith_reify_rel x y l in
      lazymatch r with
      | (?tx, ?ty, ?l1) =>
          let rg := linarith_reify_hyps g' l1 in
          lazymatch rg with
          | (?hs, ?l2) => constr:((cons (Build_LinHyp tx ty true) hs, l2))
          end
      end
  | (@le _ _ ?x ?y -> ?g') =>
      let r := linarith_reify_rel x y l in
      lazymatch r with
      | (?tx, ?ty, ?l1) =>
          let rg := linarith_reify_hyps g' l1 in
          lazymatch rg with
          | (?hs, ?l2) => constr:((cons (Build_LinHyp tx ty false) hs, l2))
          end
      end
  end.

(** * 3. The tactic *)

(** A hypothesis already added to the goal: [linarith_gen] changes its
    type to this, so that it is not matched again. *)
Definition linarith_used (T : Type) : Type := T.

(** Add each order hypothesis to the goal as a plain arrow, keeping it
    in the context. Reverting it instead would turn the goal into a
    dependent product when another hypothesis or an atom mentions its
    proof, as [0 ≤ f x hx] mentions [hx]. *)
Ltac linarith_gen F :=
  repeat match goal with
         | H : @lt F _ _ _ |- ?g =>
             let T := type of H in
             refine ((fun k : T -> g => k H) _);
             change (linarith_used T) in H
         | H : @le F _ _ _ |- ?g =>
             let T := type of H in
             refine ((fun k : T -> g => k H) _);
             change (linarith_used T) in H
         end.

Ltac linarith_close F :=
  linarith_gen F;
  lazymatch goal with
  | |- ?g =>
      let r := linarith_reify_hyps g (@nil F) in
      lazymatch r with
      | (?hs, ?l) =>
          change (hyps_arrow (F := F) (env_nth l) hs);
          apply linarith_sound;
          vm_compute; reflexivity
      end
  end.

(** Prove [a < b], [a ≤ b] or [Empty] from the order hypotheses over
    the same ordered field, when it follows linearly. *)
Ltac linarith :=
  lazymatch goal with
  | |- @lt ?F _ _ _ => apply (linarith_lt (F := F)); intro; linarith_close F
  | |- @le ?F _ _ _ => apply (linarith_le (F := F)); intro; linarith_close F
  | |- Empty =>
      match goal with
      | _ : @lt ?F _ _ _ |- _ => linarith_close F
      | _ : @le ?F _ _ _ |- _ => linarith_close F
      end
  end.
