(** The weak call-by-value λ-calculus L as a machine model: closed
    de Bruijn terms, the deterministic step [(λs)(λt) ≻ s[0 := λt]]
    with its two congruence rules, time as the number of steps to an
    abstraction and space as the largest size along the way. Here, the
    step: it is a function, and the closed terms with no step are
    exactly the abstractions. Time and space are in
    [Complexity/WeakCbvMeasures].

    Original, following Forster, Kunze and Roth, "The weak call-by-value
    λ-calculus is reasonable for both time and space", arXiv 1902.07515v1
    (2019): Definition 1 (p. 2), time and space of a reduction to an
    abstraction; Definition 4 (p. 6), the step; section 2.1 (p. 6), the
    size [‖n‖ = 1 + n], [‖λs‖ = 1 + ‖s‖], [‖st‖ = 1 + ‖s‖ + ‖t‖]. Their
    Definition 3, a capturing substitution on raw terms, is replaced by
    the well-scoped [inst] of [TypeTheory/Substitution], which agrees with
    it on the closed terms the step reaches. The proofs are original.

    Contents:
    1. Reading a term: discrimination and injectivity
    2. The step
    3. Determinism and the closed normal forms

    Layer: Complexity.
    Dependencies: TypeTheory Binding, Substitution, NormalForm;
    Hierarchy FinSets; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding Substitution NormalForm.

Local Open Scope nat_scope.

(** The λ-terms in scope [n]; [Ter 0] are the closed ones. *)
Notation Ter := (Tm lam_sig).

(** * 1. Reading a term: discrimination and injectivity *)

(** Whether a term is an application. *)
Definition tm_is_app {n : nat} (t : Ter n) : Bool
  := match t with
     | @tvar _ _ _ => false
     | @top _ _ c _ => c
     end.

(** The function of an application, the term itself otherwise. *)
Definition app_left {n : nat} (t : Ter n) : Ter n
  := match t with
     | @tvar _ _ x => tvar x
     | @top _ k c ts =>
         (if c return (forall i, Tm lam_sig (@sig_bind lam_sig c i + k)) -> Ter k
          then fun ts => ts (inl (inr tt)) else fun ts => top (Sg := lam_sig) false ts) ts
     end.

(** The argument of an application, the term itself otherwise. *)
Definition app_right {n : nat} (t : Ter n) : Ter n
  := match t with
     | @tvar _ _ x => tvar x
     | @top _ k c ts =>
         (if c return (forall i, Tm lam_sig (@sig_bind lam_sig c i + k)) -> Ter k
          then fun ts => ts (inr tt) else fun ts => top (Sg := lam_sig) false ts) ts
     end.

(** The body of an abstraction, the innermost variable otherwise. *)
Definition abs_body {n : nat} (t : Ter n) : Ter (S n)
  := match t with
     | @tvar _ k _ => tvar var0
     | @top _ k c ts =>
         (if c return (forall i, Tm lam_sig (@sig_bind lam_sig c i + k)) -> Ter (S k)
          then fun _ => tvar var0 else fun ts => ts (inr tt)) ts
     end.

Example app_left_apply : app_left (lam_app lam_apply lam_apply) = lam_apply := idpath.

Lemma lam_app_inj {n : nat} {s s' t t' : Ter n} (p : lam_app s t = lam_app s' t')
  : (s = s') * (t = t').
Proof.
  exact (ap app_left p, ap app_right p).
Defined. (* data: the two paths, transported along by the proofs below *)

Lemma lam_abs_inj {n : nat} {u u' : Ter (S n)} (p : lam_abs u = lam_abs u') : u = u'.
Proof.
  exact (ap abs_body p).
Defined. (* data: the path, transported along by the proofs below *)

Lemma lam_abs_ne_app {n : nat} {u : Ter (S n)} {s t : Ter n} : lam_abs u <> lam_app s t.
Proof.
  intro p. exact (false_ne_true (ap tm_is_app p)).
Qed.

(** Without Funext an operation's arguments, a function, need not be
    the function [lam_app] or [lam_abs] builds; with it they are. *)
Section Eta.
  Context `{Funext}.

  Lemma top_true_eta {n : nat}
    (ts : forall i, Tm lam_sig (@sig_bind lam_sig true i + n))
    : top (Sg := lam_sig) true ts = lam_app (ts (inl (inr tt))) (ts (inr tt)).
  Proof.
    unfold lam_app. apply ap. apply path_forall.
    intros [[[] | []] | []]; reflexivity.
  Qed.

  Lemma top_false_eta {n : nat}
    (ts : forall i, Tm lam_sig (@sig_bind lam_sig false i + n))
    : top (Sg := lam_sig) false ts = lam_abs (ts (inr tt)).
  Proof.
    unfold lam_abs. apply ap. apply path_forall.
    intros [[] | []]; reflexivity.
  Qed.
End Eta.

(** * 2. The step *)

(** Forster, Kunze and Roth's Definition 4 on closed terms: a redex of
    two abstractions contracts, and evaluation runs the function first,
    then the argument. *)
Inductive lstep : Ter 0 -> Ter 0 -> Type :=
| lstep_beta (s t : Ter 1) : lstep (lam_app (lam_abs s) (lam_abs t)) (inst s (lam_abs t))
| lstep_appl (s s' t : Ter 0) : lstep s s' -> lstep (lam_app s t) (lam_app s' t)
| lstep_appr (s : Ter 1) (t t' : Ter 0)
  : lstep t t' -> lstep (lam_app (lam_abs s) t) (lam_app (lam_abs s) t').

(** The identity [λx. x]. *)
Definition lam_id : Ter 0 := lam_abs (tvar var0).

Example lstep_id_id : lstep (lam_app lam_id lam_id) lam_id
  := lstep_beta (tvar var0) (tvar var0).

(** A closed term is a value when it is an abstraction. *)
Definition IsAbs (t : Ter 0) : Type := {u : Ter 1 & t = lam_abs u}.

Example isabs_id : IsAbs lam_id := (tvar var0; idpath).

(** * 3. Determinism and the closed normal forms *)

Lemma lstep_is_app {s t : Ter 0} (h : lstep s t) : tm_is_app s = true.
Proof.
  destruct h; reflexivity.
Qed.

Lemma lstep_abs_normal (u : Ter 1) : IsNormalForm lstep (lam_abs u).
Proof.
  intros b h. exact (false_ne_true (lstep_is_app h)).
Qed.

Lemma isabs_normal {t : Ter 0} (a : IsAbs t) : IsNormalForm lstep t.
Proof.
  destruct a as [u p]. rewrite p. exact (lstep_abs_normal u).
Qed.

Lemma lstep_functional_at {a b : Ter 0} (h : lstep a b)
  : forall {a' b' : Ter 0}, lstep a' b' -> a = a' -> b = b'.
Proof.
  induction h as [s t | s s' t h IH | s t t'' h IH]; intros a' b' h' pa;
    destruct h' as [s0 t0 | s0 s0' t0 h0 | s0 t0 t0' h0];
    destruct (lam_app_inj pa) as [p q].
  - destruct (lam_abs_inj p), (lam_abs_inj q). reflexivity.
  - destruct p. destruct (lstep_abs_normal _ _ h0).
  - destruct q. destruct (lstep_abs_normal _ _ h0).
  - destruct (lstep_abs_normal _ _ (transport (fun x => lstep x s') p h)).
  - destruct q. exact (ap (fun x => lam_app x t) (IH _ _ h0 p)).
  - destruct (lstep_abs_normal _ _ (transport (fun x => lstep x s') p h)).
  - destruct (lstep_abs_normal _ _ (transport (fun x => lstep x t'') q h)).
  - destruct p. destruct (lstep_abs_normal _ _ h0).
  - destruct (lam_abs_inj p). exact (ap (lam_app (lam_abs s)) (IH _ _ h0 q)).
Qed.

Theorem lstep_functional {s t t' : Ter 0} (h : lstep s t) (h' : lstep s t') : t = t'.
Proof.
  exact (lstep_functional_at h h' idpath).
Qed.

Section Progress.
  Context `{Funext}.

  (** A closed term steps or is an abstraction; terms in a larger
      scope are not asked about, which lets the induction run over
      [Tm]. *)
  Lemma lstep_progress_scope {n : nat} (t : Ter n)
    : match n return Ter n -> Type with
      | O => fun t => ({t' : Ter 0 & lstep t t'} + IsAbs t)%type
      | S _ => fun _ => Unit
      end t.
  Proof.
    induction t as [n x | n c ts IH]; destruct n; try exact tt.
    - destruct x.
    - destruct c.
      + rewrite top_true_eta.
        destruct (IH (inl (inr tt))) as [[s' h] | [u p]].
        * exact (inl (_; lstep_appl _ _ _ h)).
        * rewrite p. destruct (IH (inr tt)) as [[t' h] | [v q]].
          -- exact (inl (_; lstep_appr _ _ _ h)).
          -- rewrite q. exact (inl (_; lstep_beta _ _)).
      + rewrite top_false_eta. exact (inr (_; idpath)).
  Qed.

  Theorem lstep_progress (t : Ter 0) : ({t' : Ter 0 & lstep t t'} + IsAbs t)%type.
  Proof.
    exact (lstep_progress_scope t).
  Qed.

  (** The only closed terms with no step are the abstractions
      (Forster, Kunze and Roth, after Definition 4). *)
  Theorem lstep_normal_abs (t : Ter 0) : IsNormalForm lstep t <-> IsAbs t.
  Proof.
    split.
    - intro nf. destruct (lstep_progress t) as [[t' h] | a].
      + destruct (nf t' h).
      + exact a.
    - exact isabs_normal.
  Qed.
End Progress.
