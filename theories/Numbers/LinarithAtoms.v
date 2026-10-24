(** The atoms of [linarith]: the subterms its reification does not read
    as arithmetic, numbered by their first position in a list. They are
    compared syntactically or, in the later attempts of Linarith.v, up
    to beta and conversion, the head of each compared first so that two
    atoms that differ there are never unfolded.

    Original. Moved from Linarith.v on 2026-10-22.

    Contents:
    1. Atoms

    Layer: Numbers.
    Dependencies: LinearTerm, HoTT Basics, Types, Hierarchy List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List.
From Quince.Numbers Require Import LinearTerm.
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

(** The head of an application. *)
Ltac linarith_head t :=
  lazymatch t with
  | ?f _ => linarith_head f
  | _ => t
  end.

(** [true] when [x] and [y] have the same head and are convertible.
    The head is compared first, so two atoms that differ there, as two
    variables do, are never unfolded. *)
Ltac linarith_conv x y :=
  let hx := linarith_head x in
  let hy := linarith_head y in
  match constr:((hx, hy)) with
  | (?h, ?h) =>
      match constr:(tt) with
      | _ => let _ := constr:((@idpath _ x : @paths _ x y)) in constr:(true)
      | _ => constr:(false)
      end
  | _ => constr:(false)
  end.

Ltac linarith_find_conv x l :=
  lazymatch l with
  | nil => constr:(@None nat)
  | cons ?y ?l' =>
      let b := linarith_conv x y in
      lazymatch b with
      | true => constr:(Some O)
      | false =>
          let r := linarith_find_conv x l' in
          lazymatch r with
          | Some ?n => constr:(Some (S n))
          | None => constr:(@None nat)
          end
      end
  end.

(** An atom is numbered by its first position in [l], appended if new.
    With [c] false, atoms are compared syntactically; with [c] true, an
    atom is first reduced by beta, and one not found syntactically is
    looked for up to conversion. *)
Ltac linarith_atom c x l :=
  let x := lazymatch c with true => eval cbv beta in x | false => x end in
  let r := linarith_find x l in
  let r := lazymatch r with
           | Some _ => r
           | None => lazymatch c with
                     | true => linarith_find_conv x l
                     | false => r
                     end
           end in
  lazymatch r with
  | Some ?n => constr:((lin_var n, l))
  | None =>
      let n := linarith_length l in
      let l' := linarith_snoc x l in
      constr:((lin_var n, l'))
  end.
