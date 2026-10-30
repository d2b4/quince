(** Kripke models with expanding domains, and forcing of first-order
    formulas in them. A model is a preordered set of worlds; each world
    [w] has a domain [kdom K w], and a step [w ≤ v] maps the domain of
    [w] into that of [v], functorially and naturally in the function
    symbols. Predicates and [⊥] are interpreted at each world as
    propositions, monotone along the order.

    A formula in scope [m] is forced at a world [w] under an assignment
    [ρ : Fin m -> kdom K w]. An implication and a universal quantifier
    quantify over later worlds, the quantifier also over the later
    world's domain; a disjunction and an existential quantifier are
    truncated, so that forcing is a proposition. An existential is also
    forced at a world that forces [⊥], whose domain may be empty, so
    that such a world of an exploding model forces every formula (the
    universal model of [Logic/UniversalModel] needs this at scope 0).
    Forcing is monotone
    along the order and depends on a substitution only through the
    values of its terms.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Definition 43 (p. 17), there with
    one domain for all worlds and the universal quantifier at the same
    world. Here domains expand along the order, so that the universal
    quantifier ranges over the elements of later worlds; scoped syntax
    asks for this in the universal model, whose domain at a context in
    scope [n] is the terms in scope [n].

    Contents:
    1. Kripke models
    2. Evaluation of terms
    3. Forcing
    4. Monotonicity
    5. Substitution

    Layer: Logic.
    Dependencies: Logic Syntax; TypeTheory Binding, Substitution;
    Hierarchy Operations, Notations, Orders, FinSets, List; HoTT Basics,
    Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders FinSets List.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax.
Local Open Scope hierarchy_scope.

(** * 1. Kripke models *)

Record KripkeInterp (Sg : FolSig) (W : Type) `{Le W} := {
  kdom : W -> Type ;
  kdom_map : forall {w v : W}, w ≤ v -> kdom w -> kdom v ;
  kfunc : forall (w : W) (f : fol_func Sg), (Fin (fol_func_arity f) -> kdom w) -> kdom w ;
  kpred : forall (w : W) (P : fol_pred Sg), (Fin (fol_pred_arity P) -> kdom w) -> HProp ;
  kbot : W -> HProp }.

Arguments kdom {Sg W _} K w : rename.
Arguments kdom_map {Sg W _} K {w v} h a : rename.
Arguments kfunc {Sg W _} K w f xs : rename.
Arguments kpred {Sg W _} K w P xs : rename.
Arguments kbot {Sg W _} K w : rename.

Class IsKripkeModel (Sg : FolSig) (W : Type) `{Le W} (K : KripkeInterp Sg W) := {
  kripke_preorder :: IsPreOrder W ;
  kdom_map_id : forall (w : W) (h : w ≤ w) (a : kdom K w), kdom_map K h a = a ;
  kdom_map_comp : forall (u v w : W) (h : u ≤ v) (h' : v ≤ w) (a : kdom K u),
      kdom_map K h' (kdom_map K h a) = kdom_map K (transitivity h h') a ;
  kfunc_natural : forall (w v : W) (h : w ≤ v) f xs,
      kdom_map K h (kfunc K w f xs) = kfunc K v f (fun i => kdom_map K h (xs i)) ;
  kpred_mono : forall (w v : W) (h : w ≤ v) P xs,
      kpred K w P xs -> kpred K v P (fun i => kdom_map K h (xs i)) ;
  kbot_mono : forall (w v : W) (h : w ≤ v), kbot K w -> kbot K v }.

(** An assignment in scope [S m]: [d] for the new index 0, [ρ] for the
    others. *)
Definition kenv_cons {A : Type} {m : nat} (ρ : Fin m -> A) (d : A) : Fin (S m) -> A
  := fun x => match x with inl y => ρ y | inr _ => d end.

Example env_cons_var0 {A : Type} {m : nat} (ρ : Fin m -> A) (d : A)
  : kenv_cons ρ d var0 = d
  := idpath.

(** * 2. Evaluation of terms *)

Section Forcing.

  Context {Sg : FolSig} {W : Type} `{Le W} (K : KripkeInterp Sg W).

  Fixpoint keval {w : W} {m : nat} (t : term Sg m) : (Fin m -> kdom K w) -> kdom K w
    := match t with
       | @tvar _ _ x => fun ρ => ρ x
       | @top _ _ f ts => fun ρ => kfunc K w f (fun i => keval (ts i) ρ)
       end.

  Example keval_tvar {w : W} {m : nat} (x : Fin m) (ρ : Fin m -> kdom K w)
    : keval (tvar x) ρ = ρ x
    := idpath.

  (** * 3. Forcing *)

  Fixpoint kforce {m : nat} (φ : form Sg m) : forall (w : W), (Fin m -> kdom K w) -> Type
    := match φ with
       | @fbot _ _ => fun w ρ => kbot K w
       | @fatom _ _ P ts => fun w ρ => kpred K w P (fun i => keval (ts i) ρ)
       | @fimp _ _ φ ψ => fun w ρ => forall (v : W) (h : w ≤ v),
           kforce φ v (fun x => kdom_map K h (ρ x)) -> kforce ψ v (fun x => kdom_map K h (ρ x))
       | @fand _ _ φ ψ => fun w ρ => (kforce φ w ρ * kforce ψ w ρ)%type
       | @forr _ _ φ ψ => fun w ρ => hor (kforce φ w ρ) (kforce ψ w ρ)
       | @fall _ _ φ => fun w ρ => forall (v : W) (h : w ≤ v) (d : kdom K v),
           kforce φ v (kenv_cons (fun x => kdom_map K h (ρ x)) d)
       | @fex _ _ φ => fun w ρ =>
           hor (kbot K w) (hexists (fun d : kdom K w => kforce φ w (kenv_cons ρ d)))
       end.

  Example kforce_fand {m : nat} (φ ψ : form Sg m) (w : W) (ρ : Fin m -> kdom K w)
    : kforce (fand φ ψ) w ρ = (kforce φ w ρ * kforce ψ w ρ)%type
    := idpath.

  (** Forcing of every formula at every world under every assignment. *)
  Definition kforce_ctx {m : nat} (Γ : list (form Sg m)) (w : W) (ρ : Fin m -> kdom K w)
    : Type
    := forall ψ, InList ψ Γ -> kforce ψ w ρ.

  Definition kforce_ctx_nil {m : nat} (w : W) (ρ : Fin m -> kdom K w) : kforce_ctx nil w ρ
    := fun ψ i => Empty_rec i.

  Context `{Funext}.

  Global Instance ishprop_kforce {m : nat} (φ : form Sg m) (w : W) (ρ : Fin m -> kdom K w)
    : IsHProp (kforce φ w ρ).
  Proof.
    revert w ρ. induction φ; intros w ρ; cbn; exact _.
  Qed.

  Lemma kforce_ext {m : nat} (φ : form Sg m) (w : W) (ρ ρ' : Fin m -> kdom K w)
    (h : forall x, ρ x = ρ' x) : kforce φ w ρ -> kforce φ w ρ'.
  Proof.
    exact (transport (kforce φ w) (path_forall _ _ h)).
  Defined. (* data: forcing is transported along the assignments *)

  Lemma keval_ext {w : W} {m : nat} (t : term Sg m) (ρ ρ' : Fin m -> kdom K w)
    (h : forall x, ρ x = ρ' x) : keval t ρ = keval t ρ'.
  Proof.
    exact (ap (keval t) (path_forall _ _ h)).
  Qed.

  Context `{!IsKripkeModel Sg W K}.

  (** * 4. Monotonicity *)

  Lemma keval_map {w v : W} (h : w ≤ v) {m : nat} (t : term Sg m) (ρ : Fin m -> kdom K w)
    : kdom_map K h (keval t ρ) = keval t (fun x => kdom_map K h (ρ x)).
  Proof.
    induction t as [m x | m f ts IH]; cbn.
    - reflexivity.
    - refine (kfunc_natural _ _ h f _ @ _).
      exact (ap (kfunc K v f) (path_forall _ _ (fun i => IH i ρ))).
  Qed.

  Lemma kforce_mono {m : nat} (φ : form Sg m) (w v : W) (h : w ≤ v) (ρ : Fin m -> kdom K w)
    : kforce φ w ρ -> kforce φ v (fun x => kdom_map K h (ρ x)).
  Proof.
    revert w v h ρ.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IH | m φ IH];
      intros w v h ρ; cbn.
    - exact (kbot_mono _ _ h).
    - intro p. exact (transport (kpred K v P) (path_forall _ _ (fun i => keval_map h (ts i) ρ))
        (kpred_mono _ _ h P _ p)).
    - intros f u g a.
      pose (e := fun x => kdom_map_comp w v u h g (ρ x)).
      refine (kforce_ext ψ u _ _ (fun x => (e x)^) (f u (transitivity h g) _)).
      exact (kforce_ext φ u _ _ e a).
    - exact (functor_prod (IHφ _ _ h ρ) (IHψ _ _ h ρ)).
    - exact (Trunc_functor (-1) (functor_sum (IHφ _ _ h ρ) (IHψ _ _ h ρ))).
    - intros f u g d.
      refine (kforce_ext φ u _ _ _ (f u (transitivity h g) d)).
      intros [y | []].
      + exact (kdom_map_comp w v u h g (ρ y))^.
      + reflexivity.
    - refine (Trunc_functor (-1) (functor_sum (kbot_mono _ _ h) (Trunc_functor (-1) _))).
      intros [d p]. exists (kdom_map K h d).
      refine (kforce_ext φ v _ _ _ (IH _ _ h _ p)).
      intros [y | []]; reflexivity.
  Qed.

  (** * 5. Substitution *)

  Lemma keval_subst {w : W} {l m : nat} (t : term Sg l) (σ : Fin l -> term Sg m)
    (ρ : Fin m -> kdom K w)
    : keval (subst t σ) ρ = keval t (fun x => keval (σ x) ρ).
  Proof.
    induction t as [l x | l f ts IH]; cbn.
    - reflexivity.
    - exact (ap (kfunc K w f) (path_forall _ _ (fun i => IH i σ))).
  Qed.

  Lemma keval_rename {w : W} {l m : nat} (t : term Sg l) (r : Fin l -> Fin m)
    (ρ : Fin m -> kdom K w)
    : keval (rename t r) ρ = keval t (fun x => ρ (r x)).
  Proof.
    exact (ap (fun s => keval s ρ) (rename_as_subst t r) @ keval_subst t _ ρ).
  Qed.

  (** [σ] lifted under a binder, evaluated in an extended assignment. *)
  Lemma keval_lift_sub {w : W} {l m : nat} (σ : Fin l -> term Sg m) (ρ : Fin m -> kdom K w)
    (d : kdom K w) (x : Fin (S l))
    : keval (lift_sub 1 σ x) (kenv_cons ρ d) = kenv_cons (fun y => keval (σ y) ρ) d x.
  Proof.
    destruct x as [y | []].
    - exact (keval_rename (σ y) fin_incl _).
    - reflexivity.
  Qed.

  Lemma kforce_fsubst {l m : nat} (φ : form Sg l) (σ : Fin l -> term Sg m) (w : W)
    (ρ : Fin m -> kdom K w)
    : kforce (fsubst φ σ) w ρ <-> kforce φ w (fun x => keval (σ x) ρ).
  Proof.
    revert m σ w ρ.
    induction φ as [l | l P ts | l φ IHφ ψ IHψ | l φ IHφ ψ IHψ | l φ IHφ ψ IHψ | l φ IH | l φ IH];
      intros m σ w ρ; cbn.
    - exact (idmap, idmap).
    - pose (p := path_forall _ _ (fun i => keval_subst (ts i) σ ρ)).
      exact (transport (kpred K w P) p, transport (kpred K w P) p^).
    - pose (e := fun v (h : w ≤ v) x => (keval_map h (σ x) ρ)^).
      split; intros f v h a.
      + refine (kforce_ext ψ v _ _ (e v h) (fst (IHψ _ σ v _) (f v h _))).
        exact (snd (IHφ _ σ v _) (kforce_ext φ v _ _ (fun x => (e v h x)^) a)).
      + refine (snd (IHψ _ σ v _) (kforce_ext ψ v _ _ (fun x => (e v h x)^) (f v h _))).
        exact (kforce_ext φ v _ _ (e v h) (fst (IHφ _ σ v _) a)).
    - exact (functor_prod (fst (IHφ _ σ w ρ)) (fst (IHψ _ σ w ρ)),
             functor_prod (snd (IHφ _ σ w ρ)) (snd (IHψ _ σ w ρ))).
    - exact (Trunc_functor (-1) (functor_sum (fst (IHφ _ σ w ρ)) (fst (IHψ _ σ w ρ))),
             Trunc_functor (-1) (functor_sum (snd (IHφ _ σ w ρ)) (snd (IHψ _ σ w ρ)))).
    - assert (e : forall v (h : w ≤ v) d x,
                 keval (lift_sub 1 σ x) (kenv_cons (fun y => kdom_map K h (ρ y)) d)
                 = kenv_cons (fun y => kdom_map K h (keval (σ y) ρ)) d x).
      { intros v h d [y | []].
        - exact (keval_rename (σ y) fin_incl _ @ (keval_map h (σ y) ρ)^).
        - reflexivity. }
      split; intros f v h d.
      + exact (kforce_ext φ v _ _ (e v h d) (fst (IH _ _ v _) (f v h d))).
      + exact (snd (IH _ _ v _) (kforce_ext φ v _ _ (fun x => (e v h d x)^) (f v h d))).
    - split; refine (Trunc_functor (-1) (functor_sum idmap (Trunc_functor (-1) _)));
        intros [d p]; exists d.
      + exact (kforce_ext φ w _ _ (keval_lift_sub σ ρ d) (fst (IH _ _ w _) p)).
      + exact (snd (IH _ _ w _) (kforce_ext φ w _ _ (fun x => (keval_lift_sub σ ρ d x)^) p)).
  Qed.

End Forcing.
