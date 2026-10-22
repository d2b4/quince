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
    When the order hypotheses with atoms compared syntactically give no
    refutation, a second attempt reads each equality as two
    inequalities and compares atoms up to beta and conversion, so an
    [fsum] elaborated along two instance paths is one atom. A goal
    [a = b] is two goals [a ≤ b] and [b ≤ a]; any goal that is not an
    order relation, [Logic.False] among them, is proved by refuting the
    hypotheses. A failure says "no certificate".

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

(** * 2. Reification *)

Ltac linarith_has_var t :=
  lazymatch t with
  | context [lin_var _] => constr:(true)
  | _ => constr:(false)
  end.

(** A product with a factor free of atoms is reified as a product, and
    the inverse of a term free of atoms as an inverse; any other product
    or inverse is an atom. *)
Ltac linarith_reify c t l :=
  lazymatch t with
  | @zero _ _ => constr:((lin_zero, l))
  | @one _ _ => constr:((lin_one, l))
  | @plus _ _ ?a ?b =>
      let ra := linarith_reify c a l in
      lazymatch ra with
      | (?ta, ?la) =>
          let rb := linarith_reify c b la in
          lazymatch rb with (?tb, ?lb) => constr:((lin_add ta tb, lb)) end
      end
  | @mult _ _ ?a ?b =>
      let ra := linarith_reify c a l in
      lazymatch ra with
      | (?ta, ?la) =>
          let rb := linarith_reify c b la in
          lazymatch rb with
          | (?tb, ?lb) =>
              let va := linarith_has_var ta in
              let vb := linarith_has_var tb in
              lazymatch constr:((va, vb)) with
              | (true, true) => linarith_atom c t l
              | _ => constr:((lin_mult ta tb, lb))
              end
          end
      end
  | @neg _ _ ?a =>
      let ra := linarith_reify c a l in
      lazymatch ra with (?ta, ?la) => constr:((lin_neg ta, la)) end
  | @inv _ _ ?a =>
      let ra := linarith_reify c a l in
      lazymatch ra with
      | (?ta, ?la) =>
          let va := linarith_has_var ta in
          lazymatch va with
          | false => constr:((lin_inv ta, la))
          | true => linarith_atom c t l
          end
      end
  | @of_Q _ _ _ _ _ _ _ _ _ _ ?q => constr:((lin_const q, l))
  | _ => linarith_atom c t l
  end.

Ltac linarith_reify_rel c x y l :=
  let rx := linarith_reify c x l in
  lazymatch rx with
  | (?tx, ?lx) =>
      let ry := linarith_reify c y lx in
      lazymatch ry with (?ty, ?ly) => constr:((tx, ty, ly)) end
  end.

(** A goal [T1 -> ... -> Tn -> Empty] of order relations. *)
Ltac linarith_reify_hyps c g l :=
  lazymatch g with
  | Empty => constr:((@nil LinHyp, l))
  | (@lt _ _ ?x ?y -> ?g') =>
      let r := linarith_reify_rel c x y l in
      lazymatch r with
      | (?tx, ?ty, ?l1) =>
          let rg := linarith_reify_hyps c g' l1 in
          lazymatch rg with
          | (?hs, ?l2) => constr:((cons (Build_LinHyp tx ty true) hs, l2))
          end
      end
  | (@le _ _ ?x ?y -> ?g') =>
      let r := linarith_reify_rel c x y l in
      lazymatch r with
      | (?tx, ?ty, ?l1) =>
          let rg := linarith_reify_hyps c g' l1 in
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

(** Read each equality hypothesis over [F] as two inequalities. *)
Ltac linarith_add_eqs F :=
  repeat match goal with
         | H : @paths F ?x ?y |- _ =>
             pose proof (linarith_eq_le (F := F) x y H);
             pose proof (linarith_eq_le (F := F) y x (inverse H));
             change (linarith_used (@paths F x y)) in H
         end.

Ltac linarith_close c F :=
  linarith_gen F;
  lazymatch goal with
  | |- ?g =>
      let r := linarith_reify_hyps c g (@nil F) in
      lazymatch r with
      | (?hs, ?l) =>
          change (hyps_arrow (F := F) (env_nth l) hs);
          apply linarith_sound;
          vm_compute; reflexivity
      end
  end.

(** Refute the order hypotheses over [F]. The first attempt is the
    cheap one, order hypotheses with atoms compared syntactically; the
    second adds the equalities and compares atoms up to beta and
    conversion. *)
Ltac linarith_refute F :=
  first
    [ linarith_close false F
    | linarith_add_eqs F; linarith_close true F
    | fail 1 "linarith: no certificate; the goal does not follow"
        "linearly from the hypotheses over" F ].

(** Prove [a < b], [a ≤ b], [a = b] or [Empty] from the order and
    equality hypotheses over the same ordered field, when it follows
    linearly. A goal [Logic.False], or any other goal, is proved by
    refuting the hypotheses; a goal [Build_HProp T] as [T]. *)
Ltac linarith :=
  lazymatch goal with
  | |- @lt ?F _ _ _ => apply (linarith_lt (F := F)); intro; linarith_refute F
  | |- @le ?F _ _ _ => apply (linarith_le (F := F)); intro; linarith_refute F
  | |- @trunctype_type _ (@Build_TruncType _ ?T _) => change T; linarith
  | |- Empty =>
      first
        [ match goal with
          | _ : @lt ?F _ _ _ |- _ => linarith_refute F
          | _ : @le ?F _ _ _ |- _ => linarith_refute F
          end
        | fail 1 "linarith: no certificate from the order hypotheses" ]
  | |- @paths ?F _ _ =>
      first
        [ refine (linarith_eq (F := F) _ _ _ _); linarith
        | refine (Empty_rec _); linarith ]
  | |- _ => refine (Empty_rec _); linarith
  end.
