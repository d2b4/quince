(** Terms form sets. Extending paths between variables to terms gives a
    relation on terms of each sort that is a reflexive family of
    propositions, the variables being sets; a term related to another
    of a possibly different sort is equal to it after transport along a
    path of sorts, and the sorts and symbols form sets, so related
    terms of one sort are equal. A reflexive family of propositions
    implying equality makes a type a set. So, for variables in sets,
    the terms of each sort form a set, and with the symbols applied as
    operations they are an algebra: the term algebra. Variables and
    applications of a symbol are injective.

    Re-proved from Coq-HoTT Algebra.Universal.TermAlgebra
    ([ExtendPathTermAlgebra], [reflexive_extend_path_term_algebra_path],
    [dependent_path_extend_path_term_algebra],
    [path_extend_path_term_algebra], [hset_carriers_term_algebra],
    [equiv_path_extend_path_term_algebra], [TermAlgebra],
    [isinj_var_term_algebra], [isinj_ops_term_algebra]; the module
    names no author), for the finite arities of [UAlgebra]. Injectivity
    of variables and of applications assumes Funext and variables in
    sets, as the term algebra does; upstream's [isinj_var_term_algebra]
    assumes neither and [isinj_ops_term_algebra] only Funext.

    Contents:
    1. Paths of terms
    2. The term algebra

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Universal.TermAlgebra; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 392 upstream lines; adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.HSet.
From Quince.Hierarchy Require Import FinSets.
From Quince.Algebra Require Import UAlgebra UATerm.

(** * 1. Paths of terms *)

Section TermPaths.

  Context `{Funext} {σ : Signature} {C : Carriers σ} `{!forall s, IsHSet (C s)}.

  Definition term_path_rel {s : ua_sort σ} (S T : Term C s) : Type
    := extend_rel (fun s => paths) S T.

  Example term_path_rel_var (s : ua_sort σ) (x : C s) : term_path_rel (tvar s x) (tvar s x)
    := (idpath; idpath).

  Global Instance reflexive_term_path_rel (s : ua_sort σ) : Reflexive (@term_path_rel s).
  Proof. by apply reflexive_extend_rel. Qed.

  Lemma term_path_rel_path {s : ua_sort σ} {S T : Term C s} (p : S = T) : term_path_rel S T.
  Proof. induction p. apply reflexive_term_path_rel. Qed.

  Global Instance ishprop_term_path_rel (s : ua_sort σ) (S T : Term C s)
    : IsHProp (term_path_rel S T).
  Proof. exact _. Qed.

  Lemma dependent_path_extend_drel {s1 s2 : ua_sort σ} (S : Term C s1) (T : Term C s2)
    (e : extend_drel (fun s => paths) S T)
    : {p : s1 = s2 & p # S = T}.
  Proof.
    generalize dependent s2.
    induction S as [| u c h]; intros s2 [? d | ? d] e; solve [elim e] || destruct e as [p e].
    - exists p. by induction p, e.
    - induction p. exists idpath. cbn. apply ap. funext a.
      destruct (h a _ (d a) (e a)) as [p q].
      by induction (hset_path2 idpath p).
  Qed.

  Lemma path_term_path_rel {s : ua_sort σ} (S T : Term C s) (e : term_path_rel S T) : S = T.
  Proof.
    destruct (dependent_path_extend_drel S T e) as [p q].
    by induction (hset_path2 idpath p).
  Qed.

  Global Instance ishset_term (s : ua_sort σ) : IsHSet (Term C s).
  Proof.
    apply (@ishset_hrel_subpaths _ term_path_rel).
    - apply reflexive_term_path_rel.
    - exact _.
    - exact path_term_path_rel.
  Qed.

  Definition equiv_term_path_rel {s : ua_sort σ} (S T : Term C s) : term_path_rel S T <~> (S = T)
    := equiv_iff_hprop (path_term_path_rel S T) term_path_rel_path.

End TermPaths.

(** * 2. The term algebra *)

Definition term_algebra `{Funext} {σ : Signature} (C : Carriers σ) `{!forall s, IsHSet (C s)}
  : UAlgebra σ
  := Build_UAlgebra (Term C) (@tops _ C).

Example term_algebra_ops `{Funext} {σ : Signature} (C : Carriers σ) `{!forall s, IsHSet (C s)}
  (u : ua_symbol σ) (a : DomOperation (Term C) u)
  : ops (term_algebra C) u a = tops u a := idpath.

Lemma isinj_tvar `{Funext} {σ : Signature} (C : Carriers σ) `{!forall s, IsHSet (C s)}
  (s : ua_sort σ) (x y : C s)
  : tvar s x = tvar s y -> x = y.
Proof.
  intro p. apply term_path_rel_path in p. destruct p as [p1 p2].
  by destruct (hset_path2 p1 idpath)^.
Qed.

Lemma isinj_tops `{Funext} {σ : Signature} (C : Carriers σ) `{!forall s, IsHSet (C s)}
  (u : ua_symbol σ) (a b : DomOperation (Term C) u)
  : tops u a = tops u b -> a = b.
Proof.
  intro p. apply term_path_rel_path in p. destruct p as [p1 p2].
  destruct (hset_path2 p1 idpath)^.
  funext i. apply path_term_path_rel. apply p2.
Qed.
