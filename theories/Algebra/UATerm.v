(** Terms of a signature. Given a family of variables, one type for
    each sort, a term of a sort is a variable of that sort or a symbol
    applied to terms of its argument sorts. A family of relations on
    the variables extends to terms of possibly different sorts: two
    variables are related when their sorts are equal and the variables
    are related along that path, two applications when the symbols are
    equal and the arguments are related position by position, and
    nothing else is related. When the relations on variables are
    propositions, reflexive, symmetric or transitive, so is the
    extension; so it carries an equivalence relation on the variables
    to one on terms. With paths as the relation this gives a notion of
    equality of terms that works with induction, used in [UATermSet].

    Re-proved from Coq-HoTT Algebra.Universal.TermAlgebra
    ([CarriersTermAlgebra], [CarriersTermAlgebra_rec],
    [ExtendDRelTermAlgebra], [ExtendRelTermAlgebra],
    [hprop_extend_drel_term_algebra],
    [reflexive_extend_rel_term_algebra],
    [symmetric_extend_drel_term_algebra],
    [transitive_extend_drel_term_algebra],
    [equivrel_extend_rel_term_algebra]; the module names no author), for
    the finite arities of [UAlgebra] and Hierarchy's [IsEquivRel].

    Contents:
    1. Terms
    2. Extending relations to terms
    3. The extension of an equivalence relation

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Universal.TermAlgebra; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 392 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Orders.
From Quince.Algebra Require Import UAlgebra.

Local Unset Elimination Schemes.

(** * 1. Terms *)

Inductive Term {σ : Signature} (C : Carriers σ) : Carriers σ :=
  | tvar : forall s, C s -> Term C s
  | tops : forall u : ua_symbol σ, DomOperation (Term C) u -> Term C (ua_cod u).

Arguments tvar {σ C} s x.
Arguments tops {σ C} u a.

Scheme Term_ind := Induction for Term Sort Type.
Arguments Term_ind {σ}.

Definition Term_rect {σ : Signature} := @Term_ind σ.

Definition Term_rec {σ : Signature} (C : Carriers σ) (P : ua_sort σ -> Type)
  (vs : forall s, C s -> P s)
  (os : forall (u : ua_symbol σ) (a : DomOperation (Term C) u),
        (forall i : Fin (ua_arity u), P (ua_dom u i)) -> P (ua_cod u))
  (s : ua_sort σ) (T : Term C s)
  : P s
  := Term_ind C (fun s _ => P s) vs os s T.

(** In the signature of pointed magmas, [x + 0] for a variable [x]. *)
Example term_plus_zero : @Term pointed_magma_signature (fun _ => Unit) tt.
Proof.
  refine (tops (σ := pointed_magma_signature) true _). intros [i | i].
  - exact (tvar (σ := pointed_magma_signature) (C := fun _ => Unit) tt tt).
  - exact (tops (σ := pointed_magma_signature) false (Empty_ind _)).
Qed.

(** * 2. Extending relations to terms *)

Fixpoint extend_drel {σ : Signature} {C : Carriers σ} (R : forall s, Relation (C s))
  {s1 s2 : ua_sort σ} (S : Term C s1) (T : Term C s2) : Type
  := match S, T with
     | tvar s1 x, tvar s2 y => {p : s1 = s2 & R s2 (p # x) y}
     | tops u1 a, tops u2 b =>
         {p : u1 = u2 & forall i : Fin (ua_arity u1),
           extend_drel R (a i) (b (transport (fun v => Fin (ua_arity v)) p i))}
     | _, _ => Empty
     end.

Definition extend_rel {σ : Signature} {C : Carriers σ} (R : forall s, Relation (C s))
  {s : ua_sort σ} : Relation (Term C s)
  := extend_drel R.

Example extend_rel_var {σ : Signature} {C : Carriers σ} (R : forall s, Relation (C s))
  (s : ua_sort σ) (x y : C s) (r : R s x y) : extend_rel R (tvar s x) (tvar s y)
  := (idpath; r).

Section ExtendRel.

  Context {σ : Signature} {C : Carriers σ} (R : forall s, Relation (C s)).

  Global Instance ishprop_extend_drel `{Funext} `{!forall s, is_mere_relation (C s) (R s)}
    {s1 s2 : ua_sort σ} (S : Term C s1) (T : Term C s2)
    : IsHProp (extend_drel R S T).
  Proof. generalize dependent s2. induction S; intros s2 T; destruct T; exact _. Qed.

  Global Instance reflexive_extend_rel `{!forall s, Reflexive (R s)} {s : ua_sort σ}
    : Reflexive (@extend_rel σ C R s).
  Proof.
    intro S. induction S as [| u c h].
    - by exists idpath.
    - exists idpath. intro i. apply h.
  Qed.

  Lemma symmetric_extend_drel `{!forall s, Symmetric (R s)} {s1 s2 : ua_sort σ}
    (S : Term C s1) (T : Term C s2) (h : extend_drel R S T)
    : extend_drel R T S.
  Proof.
    generalize dependent s2.
    induction S as [| u c h]; intros s2 [] p.
    - destruct p as [p1 p2]. induction p1. exists idpath. by symmetry.
    - elim p.
    - elim p.
    - destruct p as [p f]. induction p. exists idpath. intro i. apply h. apply f.
  Qed.

  Global Instance symmetric_extend_rel `{!forall s, Symmetric (R s)} {s : ua_sort σ}
    : Symmetric (@extend_rel σ C R s).
  Proof. intros S T. apply symmetric_extend_drel. Qed.

  Lemma transitive_extend_drel `{!forall s, Transitive (R s)} {s1 s2 s3 : ua_sort σ}
    (S : Term C s1) (T : Term C s2) (U : Term C s3)
    (h1 : extend_drel R S T) (h2 : extend_drel R T U)
    : extend_drel R S U.
  Proof.
    generalize dependent s3. generalize dependent s2.
    induction S as [| u c h]; intros s2 [? d | ? d] h2 s3 [] h3;
      destruct h2 as [p2 P2], h3 as [p3 P3] || by (elim h2 || elim h3).
    - exists (p2 @ p3). rewrite transport_pp. induction p2, p3. by transitivity d.
    - exists (p2 @ p3). intro i. induction p2. apply (h i _ (d i)).
      + apply P2.
      + rewrite concat_1p. apply P3.
  Qed.

  Global Instance transitive_extend_rel `{!forall s, Transitive (R s)} {s : ua_sort σ}
    : Transitive (@extend_rel σ C R s).
  Proof. intros S T U. apply transitive_extend_drel. Qed.

  (** * 3. The extension of an equivalence relation *)

  Global Instance isequivrel_extend_rel `{Funext} `{!forall s, IsEquivRel (R s)} (s : ua_sort σ)
    : IsEquivRel (@extend_rel σ C R s).
  Proof. constructor; exact _. Qed.

End ExtendRel.
