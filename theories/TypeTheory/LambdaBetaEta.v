(** The untyped λ-terms up to β- and up to βη-equality as relative
    monads on [Fin]. β is [(λx. b) a ∼ b[a/x]] and η is
    [λx. c x ∼ c] for [x] not free in [c], that is, [c] weakened past
    the binder. Substituting in both sides of either rule gives an
    instance of the same rule, so the conversion each generates is
    stable under substitution ([SyntaxConversion]) and the terms up to
    it are relative monads on [Fin] ([SyntaxQuotient]): [Lamβ] and
    [Lamβη]. Every β-equality is a βη-equality, so the classes map
    [Lam → Lamβ → Lamβη] by relative monad morphisms.

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, Example
    2.4 (page 5): "the relative monads [Lamβ] and [Lamβη] over [Jf]
    by quotienting over β-equality (resp. βη-equality)", with [Lam]
    the well-scoped terms of [Binding]'s [lam_sig]. The rules are
    stated in the paper by name only; here they are the usual ones in
    de Bruijn form. The morphisms are not in the paper.

    Contents:
    1. Application and abstraction under substitution
    2. β and βη
    3. Stability under substitution
    4. The relative monads [Lamβ] and [Lamβη]

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category Functor RelativeMonad RelativeMonadMor.
From Quince.TypeTheory Require Import Binding Substitution TermSet SyntaxMonad SyntaxConversion
  SyntaxQuotient.

(** * 1. Application and abstraction under substitution *)

Lemma subst_lam_app_tm `{Funext} {m n : nat} (s t : Tm lam_sig m) (σ : Fin m -> Tm lam_sig n)
  : subst (lam_app s t) σ = lam_app (subst s σ) (subst t σ).
Proof.
  unfold lam_app. cbn. apply ap. apply path_forall. intros [i | i]; reflexivity.
Qed.

(** Under [λ] the substitution is lifted past the bound variable. *)
Example subst_lam_abs {m n : nat} (b : Tm lam_sig (S m)) (σ : Fin m -> Tm lam_sig n)
  : subst (lam_abs b) σ = lam_abs (subst b (lift_sub 1 σ))
  := idpath.

(** * 2. β and βη *)

(** [(λx. b) a ∼ b[a/x]]. *)
Inductive beta_ax : forall n : nat, Tm lam_sig n -> Tm lam_sig n -> Type :=
| beta_rule {n : nat} (b : Tm lam_sig (S n)) (a : Tm lam_sig n)
  : beta_ax n (lam_app (lam_abs b) a) (inst b a).

(** β, and [λx. c x ∼ c] with [c] weakened past the binder. *)
Inductive beta_eta_ax : forall n : nat, Tm lam_sig n -> Tm lam_sig n -> Type :=
| be_beta {n : nat} (b : Tm lam_sig (S n)) (a : Tm lam_sig n)
  : beta_eta_ax n (lam_app (lam_abs b) a) (inst b a)
| be_eta {n : nat} (c : Tm lam_sig n)
  : beta_eta_ax n (lam_abs (lam_app (rename c fin_incl) (tvar var0))) c.

(** [(λx. x) y ∼ y], computing [inst]. *)
Example beta_ax_id (n : nat) (y : Fin n)
  : beta_ax n (lam_app (lam_abs (tvar var0)) (tvar y)) (tvar y)
  := beta_rule (tvar var0) (tvar y).

(** [λx. y x ∼ y], computing the weakening of [y]. *)
Example beta_eta_ax_var (n : nat) (y : Fin n)
  : beta_eta_ax n (lam_abs (lam_app (tvar (fin_incl y)) (tvar var0))) (tvar y)
  := be_eta (tvar y).

(** * 3. Stability under substitution *)

Section Stable.

  Context `{Funext}.

  Lemma subst_beta_redex {m n : nat} (b : Tm lam_sig (S m)) (a : Tm lam_sig m)
    (σ : Fin m -> Tm lam_sig n)
    : (subst (lam_app (lam_abs b) a) σ = lam_app (lam_abs (subst b (lift_sub 1 σ))) (subst a σ))
      * (subst (inst b a) σ = inst (subst b (lift_sub 1 σ)) (subst a σ)).
  Proof. exact (subst_lam_app_tm _ _ σ, subst_inst b a σ). Qed.

  Lemma subst_eta_redex {m n : nat} (c : Tm lam_sig m) (σ : Fin m -> Tm lam_sig n)
    : subst (lam_abs (lam_app (rename c fin_incl) (tvar var0))) σ
      = lam_abs (lam_app (rename (subst c σ) fin_incl) (tvar var0)).
  Proof.
    refine (ap lam_abs (subst_lam_app_tm (m := S m) _ _ (lift_sub 1 σ) @ _)).
    apply (ap (fun u => lam_app u _)).
    exact (subst_rename c fin_incl _ @ (rename_subst c σ fin_incl)^).
  Qed.

  Theorem beta_stable : AxSubstStable beta_ax.
  Proof.
    intros m n s t σ h. revert σ. destruct h as [k b a]. intro σ. destruct (subst_beta_redex b a σ) as [p q].
    rewrite p, q. exact (sc_ax _ _ _ (beta_rule _ _)).
  Qed.

  Theorem beta_eta_stable : AxSubstStable beta_eta_ax.
  Proof.
    intros m n s t σ h. revert σ. destruct h as [k b a | k c]; intro σ.
    - destruct (subst_beta_redex b a σ) as [p q].
      rewrite p, q. exact (sc_ax _ _ _ (be_beta _ _)).
    - rewrite subst_eta_redex. exact (sc_ax _ _ _ (be_eta _)).
  Qed.

  (** Every β-equality is a βη-equality. *)
  Lemma beta_le_beta_eta {n : nat} {s t : Tm lam_sig n} (h : beta_ax n s t)
    : sconv beta_eta_ax s t.
  Proof. destruct h as [k b a]. exact (sc_ax _ _ _ (be_beta b a)). Qed.

  (** * 4. The relative monads [Lamβ] and [Lamβη] *)

  Definition lam_beta_relmonad : RelMonad fin_functor := quot_relmonad beta_ax beta_stable.

  Definition lam_beta_eta_relmonad : RelMonad fin_functor
    := quot_relmonad beta_eta_ax beta_eta_stable.

  (** The classes of the λ-terms, and β-classes in βη-classes. *)
  Definition lam_beta_mor : RelMonadMor (syntax_relmonad lam_sig) lam_beta_relmonad
    := qcls_mor beta_ax beta_stable.

  Definition lam_beta_eta_mor : RelMonadMor lam_beta_relmonad lam_beta_eta_relmonad
    := qcoarsen_mor beta_ax beta_eta_ax beta_stable beta_eta_stable
         (fun n s t h => beta_le_beta_eta h).

  (** In [Lamβ], [(λx. x) y] is [y]: the unit at [y]. *)
  Example lam_beta_id_app (n : nat) (y : Fin n)
    : lam_beta_mor.1 n (lam_app (lam_abs (tvar var0)) (tvar y)) = r_eta lam_beta_relmonad n y
    := qcls_conv beta_ax (sc_ax _ _ _ (beta_ax_id n y)).

  (** In [Lamβη], [λx. y x] is [y]. *)
  Example lam_beta_eta_var (n : nat) (y : Fin n)
    : qcls beta_eta_ax (lam_abs (lam_app (tvar (fin_incl y)) (tvar var0)))
      = r_eta lam_beta_eta_relmonad n y
    := qcls_conv beta_eta_ax (sc_ax _ _ _ (beta_eta_ax_var n y)).

  (** The β-class of a term goes to its βη-class. *)
  Example lam_beta_eta_mor_qcls (n : nat) (t : Tm lam_sig n)
    : lam_beta_eta_mor.1 n (qcls beta_ax t) = qcls beta_eta_ax t
    := idpath.

End Stable.
