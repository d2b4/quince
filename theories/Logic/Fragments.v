(** Syntactic fragments of first-order formulas, as predicates on
    [form]: the negative fragment, built from [⊥] and atoms by [→], [∧]
    and [∀], over which Kripke completeness and the Tarski results are
    stated, its [⊥]-free part, over which completeness for all
    standard models holds, and the quantifier-free formulas, over which
    the Heyting semantics and the subformula property are worked.
    Quantifier-free formulas stay quantifier-free under substitution.

    Original. Moved here from [Logic/KripkeComplete] ([neg_fragment]),
    [Logic/HeytingSemantics] ([qfree]) and [Logic/G3Properties]
    ([qfree_fsubst]), so that syntactic files need not import
    semantics for them; [min_fragment] added for [Logic/UniversalForce].

    Contents:
    1. The negative fragment
    2. Quantifier-free formulas
    3. The minimal fragment

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding.
From Quince.Logic Require Import Syntax.

(** * 1. The negative fragment *)

(** Formulas built from [⊥] and atoms by [→], [∧] and [∀]. *)
Fixpoint neg_fragment {Sg : FolSig} {n : nat} (φ : form Sg n) : Type
  := match φ with
     | @fbot _ _ => Unit
     | @fatom _ _ _ _ => Unit
     | @fimp _ _ φ ψ => (neg_fragment φ * neg_fragment ψ)%type
     | @fand _ _ φ ψ => (neg_fragment φ * neg_fragment ψ)%type
     | @forr _ _ _ _ => Empty
     | @fall _ _ φ => neg_fragment φ
     | @fex _ _ _ => Empty
     end.

Example neg_fragment_rel_total : neg_fragment rel_total = Empty := idpath.

(** * 2. Quantifier-free formulas *)

Fixpoint qfree {Sg : FolSig} {n : nat} (φ : form Sg n) : Type
  := match φ with
     | @fbot _ _ => Unit
     | @fatom _ _ _ _ => Unit
     | @fimp _ _ φ ψ => (qfree φ * qfree ψ)%type
     | @fand _ _ φ ψ => (qfree φ * qfree ψ)%type
     | @forr _ _ φ ψ => (qfree φ * qfree ψ)%type
     | @fall _ _ _ => Empty
     | @fex _ _ _ => Empty
     end.

(** Peirce's law at the atoms [x R y] and [y R x]. *)
Example qfree_peirce
  : let P := rel_atom (n := 2) var0 var1 in
    let Q := rel_atom (n := 2) var1 var0 in
    qfree (fimp (fimp (fimp P Q) P) P)
  := ((tt, tt, tt), tt).

Lemma qfree_fsubst {Sg : FolSig} {m : nat} (φ : form Sg m) {n : nat}
  (σ : Fin m -> term Sg n)
  : qfree φ -> qfree (fsubst φ σ).
Proof.
  revert n σ.
  induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                 | m φ IH | m φ IH]; intros n σ; cbn.
  1, 2: exact idmap.
  1, 2, 3: intros [h k]; exact (IHφ _ σ h, IHψ _ σ k).
  1, 2: exact idmap.
Defined. (* data: the witness is the result *)

(** * 3. The minimal fragment *)

(** Formulas built from atoms by [→], [∧] and [∀]: the negative fragment without [⊥]. *)
Fixpoint min_fragment {Sg : FolSig} {n : nat} (φ : form Sg n) : Type
  := match φ with
     | @fbot _ _ => Empty
     | @fatom _ _ _ _ => Unit
     | @fimp _ _ φ ψ => (min_fragment φ * min_fragment ψ)%type
     | @fand _ _ φ ψ => (min_fragment φ * min_fragment ψ)%type
     | @forr _ _ _ _ => Empty
     | @fall _ _ φ => min_fragment φ
     | @fex _ _ _ => Empty
     end.

(** Peirce's law at the atoms [x R y] and [y R x] is in the minimal fragment. *)
Example min_fragment_peirce
  : let P := rel_atom (n := 2) var0 var1 in
    let Q := rel_atom (n := 2) var1 var0 in
    min_fragment (fimp (fimp (fimp P Q) P) P)
  := ((tt, tt, tt), tt).

Example min_fragment_fbot {Sg : FolSig} {n : nat} : min_fragment (fbot (Sg := Sg) (n := n)) = Empty
  := idpath.

Lemma min_neg_fragment {Sg : FolSig} {n : nat} (φ : form Sg n) (h : min_fragment φ)
  : neg_fragment φ.
Proof.
  induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                 | m φ IH | m φ IH]; cbn in *.
  - destruct h.
  - exact tt.
  - exact (IHφ (fst h), IHψ (snd h)).
  - exact (IHφ (fst h), IHψ (snd h)).
  - destruct h.
  - exact (IH h).
  - destruct h.
Qed.
