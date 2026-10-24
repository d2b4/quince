(** The terms of a binding signature whose operations form a set are a
    set in every scope. A term is coded as a tree of the kernel's indexed
    W-type: its label is the scope with a variable or an operation, its
    children are the arguments of the operation, and the scope of the
    [i]th child is the scope of the term extended by the variables the
    [i]th argument binds. The index of a label is its scope, a first
    projection whose fibres are [Fin n + sig_op], sets; the kernel's
    truncation theorem for indexed W-types makes the trees sets, and the
    terms are a retract of the trees.

    Decoding a tree gives back the term it codes, up to Funext, since
    arguments are functions of their position; this retraction is all
    the proof needs, and the trees are not shown to be the terms.

    Original. The kernel's [istrunc_iwtype] (Coq-HoTT Types.IWType,
    after Jasper Hugunin) proves the truncation of indexed W-types.

    Contents:
    1. Terms as indexed W-trees
    2. The terms form a set

    Layer: TypeTheory.
    Dependencies: Binding; HoTT Basics, Types, Spaces.Nat.Core,
    Hierarchy/FinSets, Types.IWType, HFiber, Truncations.Core,
    Modalities.ReflectiveSubuniverse.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Types.IWType HFiber
  Truncations.Core Modalities.ReflectiveSubuniverse.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding.

(** * 1. Terms as indexed W-trees *)

Section TermTree.

  Context (Sg : BindingSig).

  (** A label is a scope with a variable of it or an operation. *)
  Definition TmLabel : Type := {n : nat & Fin n + sig_op Sg}.

  Definition TmChild (a : TmLabel) : Type
    := match a.2 with inl _ => Empty | inr c => Fin (sig_arity c) end.

  Definition tm_child_scope (a : TmLabel) : TmChild a -> nat
    := match a return TmChild a -> nat with
       | (n; inl _) => Empty_rec
       | (n; inr c) => fun i => (sig_bind c i + n)%nat
       end.

  Definition TmTree : nat -> Type := IW nat TmLabel TmChild pr1 tm_child_scope.

  Fixpoint tm_to_tree {n : nat} (t : Tm Sg n) : TmTree n
    := match t with
       | @tvar _ n x => iw_sup _ _ _ _ tm_child_scope (n; inl x) (fun e => Empty_rec e)
       | @top _ n c ts => iw_sup _ _ _ _ tm_child_scope (n; inr c) (fun i => tm_to_tree (ts i))
       end.

  Fixpoint tm_of_tree {n : nat} (w : TmTree n) : Tm Sg n
    := match w with
       | iw_sup a ws =>
           match a return (forall y : TmChild a, TmTree (tm_child_scope a y)) -> Tm Sg a.1 with
           | (n; inl x) => fun _ => tvar x
           | (n; inr c) => fun ws => top c (fun i => tm_of_tree (ws i))
           end ws
       end.

  Lemma tm_of_to_tree `{Funext} {n : nat} (t : Tm Sg n) : tm_of_tree (tm_to_tree t) = t.
  Proof.
    induction t as [n x | n c ts IH].
    - reflexivity.
    - exact (ap (top c) (path_forall _ _ IH)).
  Qed.

End TermTree.

Arguments tm_to_tree {Sg n} t.
Arguments tm_of_tree {Sg n} w.

(** The root of [λx. λy. x y] is an abstraction in the empty scope. *)
Example tm_tree_label
  : iw_label (tm_to_tree lam_apply) = ((0%nat; inr false) : TmLabel lam_sig)
  := idpath.

(** Decoding the code of a term gives back its de Bruijn tree. *)
Example tm_of_tree_apply : lam_tree (tm_of_tree (tm_to_tree lam_apply)) = lam_tree lam_apply
  := idpath.

(** * 2. The terms form a set *)

Section TermSet.

  Context `{Funext} (Sg : BindingSig) `{IsHSet (sig_op Sg)}.

  #[local] Instance istruncmap_tm_label : IsTruncMap 0 (pr1 : TmLabel Sg -> nat).
  Proof.
    intro n. exact (istrunc_equiv_istrunc _ (hfiber_fibration n _)).
  Qed.

  Global Instance ishset_tm (n : nat) : IsHSet (Tm Sg n).
  Proof.
    exact (inO_retract_inO (Tr 0) _ (TmTree Sg n) tm_to_tree tm_of_tree (tm_of_to_tree Sg)).
  Qed.

End TermSet.

(** The λ-terms in any scope form a set. *)
Example ishset_lam_tm `{Funext} : IsHSet (Tm lam_sig 2) := _.
