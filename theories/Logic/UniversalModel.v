(** The universal Kripke model of cut-free intuitionistic derivability.
    A world is a context [Γ] in a scope [n]; the domain at it is the
    terms in scope [n]. A world [(n; Γ)] is below [(n'; Γ')] when
    [n ≤ n'] and [Γ], with its variables read in the larger scope, is
    merely included in [Γ'], so that the order is a proposition. Along
    [n ≤ n'] terms and formulas move by [fin_lift], the inclusion of
    [Fin n] into [Fin n'] as its first [n] elements.

    Function symbols build terms, an atom is forced at [(n; Γ)] when it
    merely has a G3 derivation from [Γ], and [⊥] when [Γ] merely
    derives [⊥]. The model is exploding.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Definition 46 and Corollary 48 (pp.
    18-19), there with unscoped contexts and LJT derivations; here the
    worlds carry their scope, which the universal quantifier extends,
    and derivations are in [Logic/SequentG3]'s G3.

    Contents:
    1. Lifting along a larger scope
    2. Worlds
    3. The model
    4. The model is exploding

    Layer: Logic.
    Dependencies: Logic Syntax, ContextIncl, NaturalDeduction,
    SequentG3, G3Structural, CutAdmissible, KripkeModel, KripkeSound;
    TypeTheory Binding, Substitution; Hierarchy Operations, Notations,
    Orders, FinSets, List, ListLength; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax ContextIncl NaturalDeduction SequentG3 G3Structural
  CutAdmissible KripkeModel KripkeSound.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Lifting along a larger scope *)

Fixpoint fin_lift {n n' : nat} (p : leq n n') : Fin n -> Fin n'
  := match p in leq _ n' return Fin n -> Fin n' with
     | leq_refl => idmap
     | leq_succ_r _ p => fun x => fin_incl (fin_lift p x)
     end.

Example fin_lift_succ_var0 {n : nat} : fin_lift (leq_succ_r (leq_refl (S n))) var0 = var1
  := idpath.

Lemma fin_lift_refl {n : nat} (p : leq n n) (x : Fin n) : fin_lift p x = x.
Proof.
  destruct (path_ishprop (leq_refl n) p). reflexivity.
Qed.

Lemma fin_lift_trans {a b c : nat} (p : leq a b) (q : leq b c) (r : leq a c) (x : Fin a)
  : fin_lift r x = fin_lift q (fin_lift p x).
Proof.
  revert r. induction q as [| c q IH]; intro r.
  - exact (ap (fun p' => fin_lift p' x) (path_ishprop r p)).
  - destruct (path_ishprop (leq_succ_r (leq_trans p q)) r).
    exact (ap fin_incl (IH _)).
Qed.

Section Universal.

  Context {Sg : FolSig}.

  Definition tlift {n n' : nat} (p : leq n n') (t : term Sg n) : term Sg n'
    := subst t (fun x => tvar (fin_lift p x)).

  Definition ctx_lift {n n' : nat} (p : leq n n') (Γ : list (form Sg n)) : list (form Sg n')
    := ctx_subst Γ (fun x => tvar (fin_lift p x)).

  (** Lifting into the next scope is weakening. *)
  Example ctx_lift_succ {n : nat} (Γ : list (form Sg n))
    : ctx_lift (leq_succ_r (leq_refl n)) Γ = ctx_shift Γ
    := idpath.

  (** * 2. Worlds *)

  Definition uworld : Type := {n : nat & list (form Sg n)}.

  Global Instance le_uworld : Le uworld
    := fun w v => {p : leq w.1 v.1 & merely (ctx_incl (ctx_lift p w.2) v.2)}.

  (** A list is included in [Δ] when the image of each member is. *)
  Lemma ctx_incl_subst {n n' : nat} {Γ : list (form Sg n)} {Δ : list (form Sg n')}
    (σ : Fin n -> term Sg n') (h : forall φ, InList φ Γ -> InList (fsubst φ σ) Δ)
    : ctx_incl (ctx_subst Γ σ) Δ.
  Proof.
    intros ψ i. destruct (inlist_map' _ Γ ψ i) as [φ [p j]].
    destruct p. exact (h φ j).
  Defined. (* data: membership is proof-relevant *)

  Context `{Funext}.

  Lemma tlift_refl {n : nat} (p : leq n n) (t : term Sg n) : tlift p t = t.
  Proof.
    exact (subst_ext t _ _ (fun x => ap tvar (fin_lift_refl p x)) @ subst_var t).
  Qed.

  Lemma tlift_tlift {a b c : nat} (p : leq a b) (q : leq b c) (r : leq a c) (t : term Sg a)
    : tlift q (tlift p t) = tlift r t.
  Proof.
    refine (subst_subst t _ _ @ _).
    exact (subst_ext t _ _ (fun x => ap tvar (fin_lift_trans p q r x)))^.
  Qed.

  Lemma fsubst_lift_refl {n : nat} (p : leq n n) (φ : form Sg n)
    : fsubst φ (fun x => tvar (fin_lift p x)) = φ.
  Proof.
    exact (fsubst_ext φ _ _ (fun x => ap tvar (fin_lift_refl p x)) @ fsubst_var φ).
  Qed.

  Lemma fsubst_lift_trans {a b c : nat} (p : leq a b) (q : leq b c) (r : leq a c)
    (φ : form Sg a)
    : fsubst φ (fun x => tvar (fin_lift r x))
      = fsubst (fsubst φ (fun x => tvar (fin_lift p x))) (fun x => tvar (fin_lift q x)).
  Proof.
    refine (_ @ (fsubst_fsubst φ _ _)^).
    exact (fsubst_ext φ _ _ (fun x => ap tvar (fin_lift_trans p q r x))).
  Qed.

  Lemma ctx_incl_lift_refl {n : nat} (p : leq n n) (Γ : list (form Sg n))
    : ctx_incl (ctx_lift p Γ) Γ.
  Proof.
    apply ctx_incl_subst. intros φ i.
    exact (transport (fun ψ => InList ψ Γ) (fsubst_lift_refl p φ)^ i).
  Defined. (* data: membership is proof-relevant *)

  Global Instance ispreorder_uworld : IsPreOrder uworld.
  Proof.
    constructor.
    - intros w v. exact _.
    - intros [n Γ]. exact (leq_refl n; tr (ctx_incl_lift_refl _ Γ)).
    - intros [a Γ] [b Δ] [c Θ] [p hp] [q hq]. refine (leq_trans p q; _).
      strip_truncations. apply tr, ctx_incl_subst. intros φ i.
      refine (transport (fun ψ => InList ψ Θ) (fsubst_lift_trans p q _ φ)^ _).
      exact (hq _ (inlist_map _ Δ _ (hp _ (inlist_map _ Γ φ i)))).
  Qed.

  (** A derivation at [w] moves to every later world. *)
  Lemma g3i_uworld {w v : uworld} (h : w ≤ v) {φ : form Sg w.1} (d : g3i w.2 φ)
    : merely (g3i v.2 (fsubst φ (fun x => tvar (fin_lift h.1 x)))).
  Proof.
    destruct h as [p hp]. strip_truncations.
    exact (tr (g3i_weaken (g3i_subst d _) _ hp)).
  Qed.

  (** * 3. The model *)

  Definition umodel : KripkeInterp Sg uworld
    := {| kdom := fun w => term Sg w.1 ;
          kdom_map := fun w v h t => tlift h.1 t ;
          kfunc := fun w f xs => top (Sg := term_sig Sg) f xs ;
          kpred := fun w P xs => Build_HProp (merely (g3i w.2 (fatom P xs))) ;
          kbot := fun w => Build_HProp (merely (g3i w.2 fbot)) |}.

  Global Instance iskripkemodel_umodel : IsKripkeModel Sg uworld umodel.
  Proof.
    simple refine (Build_IsKripkeModel _ _ _ _ ispreorder_uworld _ _ _ _ _).
    - intros w h t. exact (tlift_refl h.1 t).
    - intros u v w h h' t. exact (tlift_tlift h.1 h'.1 _ t).
    - intros. reflexivity.
    - intros w v h P xs d. strip_truncations. exact (g3i_uworld h d).
    - intros w v h d. strip_truncations. exact (g3i_uworld h d).
  Qed.

  (** Evaluation in the universal model is substitution. *)
  Lemma keval_umodel {w : uworld} {m : nat} (t : term Sg m) (σ : Fin m -> term Sg w.1)
    : keval umodel (w := w) t σ = subst t σ.
  Proof.
    induction t as [m x | m f ts IH]; cbn.
    - reflexivity.
    - exact (ap (top f) (path_forall _ _ (fun i => IH i σ))).
  Qed.

  (** * 4. The model is exploding *)

  Theorem umodel_exploding : IsExploding umodel.
  Proof.
    intros m φ. induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                               | m φ IH | m φ IH]; intros w ρ b; cbn.
    - exact b.
    - strip_truncations. exact (tr (g3i_cut b (g3_botL (inlist_here _ _)))).
    - intros v h _. exact (IHψ v _ (kbot_mono _ _ h b)).
    - exact (IHφ w ρ b, IHψ w ρ b).
    - exact (tr (inl (IHφ w ρ b))).
    - intros v h d. exact (IH v _ (kbot_mono _ _ h b)).
    - exact (tr (inl b)).
  Qed.

End Universal.

Arguments uworld Sg : clear implicits.
