(** The terms of bounded distributive lattices, and the normal form of
    a monotone Boolean function. A term in [n] names is a name, [1],
    [0], a meet or a join; substitution puts a term for each name and
    obeys the three substitution laws. Evaluating a term on [2] gives a
    monotone function, and evaluation carries substitution to the
    substitution of [MonotoneBool]. Every monotone function is the
    evaluation of a term: on no names it is a constant, and on [n + 1]
    names it is [f₀ ∨ (x ∧ f₁)], where [f₀] and [f₁] set the last name
    [x] to [0] and to [1], since [f₀ ≤ f₁] by monotonicity (Shannon's
    expansion). So the morphisms of the cube category with connections
    are the tuples of terms, identified when they agree on [2].

    Original, following Buchholtz and Morehouse, "Varieties of cubical
    sets", RAMiCS 2017, arXiv 1701.08189v2, Definition 2 and
    Proposition 2 (page 6): the cube category is the syntactic
    category of the theory of the interval, and without reversal two
    terms are equal in that theory exactly when their functions on [2]
    agree.

    Contents:
    1. Terms and substitution
    2. Evaluation on 2
    3. The normal form of a monotone function
    4. Morphisms of the cubes with connections as terms

    Layer: TypeTheory.
    Dependencies: MonotoneBool, DedekindCube; Categories Category;
    OrderTheory PartialOrder; Hierarchy FinSets, FinSnoc; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets FinSnoc.
From Quince.OrderTheory Require Import PartialOrder.
From Quince.Categories Require Import Category.
From Quince.TypeTheory Require Import MonotoneBool DedekindCube.

(** * 1. Terms and substitution *)

Inductive lat_term (n : nat) : Type :=
| lt_var : Fin n -> lat_term n
| lt_top : lat_term n
| lt_bot : lat_term n
| lt_meet : lat_term n -> lat_term n -> lat_term n
| lt_join : lat_term n -> lat_term n -> lat_term n.

Arguments lt_var {n} i.
Arguments lt_top {n}.
Arguments lt_bot {n}.
Arguments lt_meet {n} s t.
Arguments lt_join {n} s t.

(** Substitute [σ i] for the name [i]. *)
Fixpoint lt_bind {m n : nat} (σ : Fin m -> lat_term n) (t : lat_term m) : lat_term n
  := match t with
     | lt_var i => σ i
     | lt_top => lt_top
     | lt_bot => lt_bot
     | lt_meet s t => lt_meet (lt_bind σ s) (lt_bind σ t)
     | lt_join s t => lt_join (lt_bind σ s) (lt_bind σ t)
     end.

Example lt_bind_var {m n : nat} (σ : Fin m -> lat_term n) (i : Fin m)
  : lt_bind σ (lt_var i) = σ i
  := idpath.

Lemma lt_var_bind {n : nat} (t : lat_term n) : lt_bind lt_var t = t.
Proof.
  induction t as [i| | |s IHs t IHt|s IHs t IHt]; cbn.
  1-3: reflexivity.
  - exact (ap011 lt_meet IHs IHt).
  - exact (ap011 lt_join IHs IHt).
Qed.

Lemma lt_bind_bind {l m n : nat} (σ : Fin l -> lat_term m) (τ : Fin m -> lat_term n)
  (t : lat_term l)
  : lt_bind τ (lt_bind σ t) = lt_bind (fun i => lt_bind τ (σ i)) t.
Proof.
  induction t as [i| | |s IHs t IHt|s IHs t IHt]; cbn.
  1-3: reflexivity.
  - exact (ap011 lt_meet IHs IHt).
  - exact (ap011 lt_join IHs IHt).
Qed.

(** Weakening: a term in [n] names is one in [n + 1]. *)
Definition lt_wk {n : nat} (t : lat_term n) : lat_term (S n)
  := lt_bind (fun i => lt_var (inl i : Fin (S n))) t.

(** * 2. Evaluation on 2 *)

Fixpoint lt_eval {n : nat} (t : lat_term n) : mono_bool n
  := match t with
     | lt_var i => mbf_var i
     | lt_top => mbf_const true
     | lt_bot => mbf_const false
     | lt_meet s t => mbf_meet (lt_eval s) (lt_eval t)
     | lt_join s t => mbf_join (lt_eval s) (lt_eval t)
     end.

Lemma lt_eval_bind_pt {m n : nat} (σ : Fin m -> lat_term n) (t : lat_term m) (v : Fin n -> Bool)
  : (lt_eval (lt_bind σ t)).1 v = (lt_eval t).1 (fun i => (lt_eval (σ i)).1 v).
Proof.
  induction t as [i| | |s IHs t IHt|s IHs t IHt]; cbn.
  1-3: reflexivity.
  - exact (ap011 andb IHs IHt).
  - exact (ap011 orb IHs IHt).
Qed.

Lemma lt_eval_bind `{Funext} {m n : nat} (σ : Fin m -> lat_term n) (t : lat_term m)
  : lt_eval (lt_bind σ t) = mbf_bind (fun i => lt_eval (σ i)) (lt_eval t).
Proof. apply path_mono_bool. exact (lt_eval_bind_pt σ t). Qed.

(** * 3. The normal form of a monotone function *)

(** Set the last name to [b]. *)
Definition mbf_restrict {n : nat} (f : mono_bool (S n)) (b : Bool) : mono_bool n
  := (fun w => f.1 (fin_snoc w b);
      fun w w' h => f.2 _ _ (fun i => match i return bool_rel (fin_snoc w b i) (fin_snoc w' b i)
                                    with inl j => h j | inr _ => po_refl bool_partial_order b end)).

(** Shannon's expansion on the last name. *)
Fixpoint mbf_nf (n : nat) : mono_bool n -> lat_term n
  := match n return mono_bool n -> lat_term n with
     | O => fun f => if f.1 (fun i : Fin 0 => match i return Bool with end) then lt_top else lt_bot
     | S n' => fun f => lt_join (lt_wk (mbf_nf n' (mbf_restrict f false)))
                                (lt_meet (lt_var (inr tt : Fin (S n')))
                                         (lt_wk (mbf_nf n' (mbf_restrict f true))))
     end.

(** The first [x] of two names [x], [y] is
    [(0 ∨ (x ∧ 1)) ∨ (y ∧ (0 ∨ (x ∧ 1)))]. *)
Example mbf_nf_var
  : mbf_nf 2 (mbf_var (inl (inr tt) : Fin 2))
    = lt_join (lt_join lt_bot (lt_meet (lt_var (inl (inr tt) : Fin 2)) lt_top))
              (lt_meet (lt_var (inr tt : Fin 2))
                       (lt_join lt_bot (lt_meet (lt_var (inl (inr tt) : Fin 2)) lt_top)))
  := idpath.

Section NormalForm.

  Context `{Funext}.

  Lemma lt_eval_nf_pt (n : nat) (f : mono_bool n) (v : Fin n -> Bool)
    : (lt_eval (mbf_nf n f)).1 v = f.1 v.
  Proof.
    revert f v. induction n as [|n IH]; intros f v.
    - cbn.
      assert (p : (fun i : Fin 0 => match i return Bool with end) = v)
        by (apply path_forall; intros []).
      destruct p. destruct (f.1 _); reflexivity.
    - (* [f₀ ≤ f₁], so [f₀ ∨ (b ∧ f₁)] is [f₀] at [b = 0] and [f₁] at [b = 1]. *)
      assert (step : forall (w : Fin n -> Bool) (b : Bool),
                 (lt_eval (mbf_nf n.+1 f)).1 (fin_snoc w b) = f.1 (fin_snoc w b)).
      { intros w b. cbn [mbf_nf lt_eval mbf_join mbf_meet pr1].
        rewrite !lt_eval_bind_pt, !IH. cbn.
        pose proof (f.2 (fin_snoc w false) (fin_snoc w true)
          (fun i => match i return bool_rel (fin_snoc w false i) (fin_snoc w true i) with
                    | inl j => po_refl bool_partial_order (w j) | inr _ => tt end)) as mono.
        revert mono. destruct b; cbn.
        all: change (fun i : Fin n => w i) with w.
        all: destruct (f.1 (fin_snoc w false)), (f.1 (fin_snoc w true)); intro mono;
          try reflexivity.
        destruct mono. }
      exact (ap (lt_eval (mbf_nf n.+1 f)).1 (fin_snoc_eta v)^ @ step _ _
             @ ap f.1 (fin_snoc_eta v)).
  Qed.

  (** Every monotone function is the evaluation of a term. *)
  Theorem lt_eval_nf (n : nat) (f : mono_bool n) : lt_eval (mbf_nf n f) = f.
  Proof. exact (path_mono_bool _ _ (lt_eval_nf_pt n f)). Qed.

End NormalForm.

(** * 4. Morphisms of the cubes with connections as terms *)

Section Cubes.

  Context `{Funext}.

  (** The morphism from [m] to [n] given by [n] terms in [m] names. *)
  Definition dcube_of_terms {m n : nat} (τ : Fin n -> lat_term m) : hom (dcube m) (dcube n)
    := fun j => lt_eval (τ j).

  (** Every morphism is given by terms. *)
  Theorem dcube_hom_terms {m n : nat} (f : hom (dcube m) (dcube n))
    : {τ : Fin n -> lat_term m & dcube_of_terms τ = f}.
  Proof.
    exists (fun j => mbf_nf m (f j)). apply path_forall. intro j. exact (lt_eval_nf m (f j)).
  Defined. (* data: the terms, the normal forms [mbf_nf], which compute *)

  (** Composition is substitution of terms. *)
  Lemma dcube_comp_terms {l m n : nat} (σ : Fin m -> lat_term l) (τ : Fin n -> lat_term m)
    : cat_comp (dcube_of_terms σ) (dcube_of_terms τ)
      = dcube_of_terms (fun j => lt_bind σ (τ j)).
  Proof.
    apply path_forall. intro j. exact (lt_eval_bind σ (τ j))^.
  Qed.

End Cubes.
