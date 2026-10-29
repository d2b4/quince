(** Normal and neutral forms of simply typed λ-terms. Over a set [B] of
    base types, a neutral term of type [A] in [Γ] is a variable or the
    application of a neutral term of type [A ⇒ A'] to a normal term of
    type [A]; a normal term is a neutral term at a base type or an
    abstraction of a normal term. Normal terms are η-long: a normal term
    of an arrow type is an abstraction. Both embed into the terms and
    are renamed along renamings, functorially and compatibly with the
    embedding. Erasing the types sends them to plain de Bruijn trees,
    [Binding]'s [LamTree], and erasure is injective: a neutral term
    determines its type, and a normal term of a given type is
    determined by its tree. Since trees have decidable paths, so have
    normal and neutral terms, which are therefore sets.

    Original, following Abel, *Normalization by Evaluation: Dependent
    Types and Impredicativity*, Habilitationsschrift, LMU München,
    Figure 2.3 (printed p. 11): the normal terms [Γ ⊢ v ⇇ T] and the
    neutral terms [Γ ⊢ u ⇉ T], here without System T's natural
    numbers and recursor; a neutral term is a normal term at a base
    type only. The injectivity of erasure is the bidirectional reading
    of the two judgements: neutral terms infer their type, normal terms
    are checked against it.

    Contents:
    1. Neutral and normal terms
    2. Renaming
    3. Erasure to de Bruijn trees
    4. Decidable paths

    Layer: TypeTheory.
    Dependencies: SimpleTypes, SimpleLambda, FreeSCwF, Binding;
    Hierarchy List; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.TypeTheory Require Import SimpleTypes FreeSCwF SimpleLambda Binding.

(** * 1. Neutral and normal terms *)

Section Normal.

  Context {B : HSet}.

  Local Notation T := (stype_hset B).

  Inductive ne : list T -> T -> Type :=
  | ne_var {Γ : list T} {A : T} : fvar Γ A -> ne Γ A
  | ne_app {Γ : list T} {A A' : T} : ne Γ (tarr A A') -> nf Γ A -> ne Γ A'
  with nf : list T -> T -> Type :=
  | nf_ne {Γ : list T} {b : B} : ne Γ (tbase b) -> nf Γ (tbase b)
  | nf_lam {Γ : list T} {A A' : T} : nf (cons A Γ) A' -> nf Γ (tarr A A').

  (** [λ f. λ x. f x], η-long at [(b ⇒ b) ⇒ b ⇒ b]. *)
  Example nf_apply (b : B) : nf nil (tarr (tarr (tbase b) (tbase b)) (tarr (tbase b) (tbase b)))
    := nf_lam (nf_lam (nf_ne (ne_app (ne_var (inl (inr idpath) : fvar (cons _ (cons _ nil)) _))
                                (nf_ne (ne_var (inr idpath : fvar (cons _ _) _)))))).

  Fixpoint ne_emb {Γ : list T} {A : T} (n : ne Γ A) : ltm B Γ A
    := match n with
       | ne_var _ _ v => lvar v
       | ne_app _ _ _ n m => lapp (ne_emb n) (nf_emb m)
       end
  with nf_emb {Γ : list T} {A : T} (m : nf Γ A) : ltm B Γ A
    := match m with
       | nf_ne _ _ n => ne_emb n
       | nf_lam _ _ _ m => llam (nf_emb m)
       end.

  Example nf_emb_apply (b : B)
    : nf_emb (nf_apply b)
      = llam (llam (lapp (lvar (inl (inr idpath) : fvar (cons _ (cons _ nil)) _)) lzero))
    := idpath.

  (** * 2. Renaming *)

  Fixpoint ne_ren {Γ : list T} {A : T} (n : ne Γ A) : forall {Δ : list T}, Ren Γ Δ -> ne Δ A
    := match n with
       | ne_var _ _ v => fun Δ ρ => ne_var (ρ _ v)
       | ne_app _ _ _ n m => fun Δ ρ => ne_app (ne_ren n ρ) (nf_ren m ρ)
       end
  with nf_ren {Γ : list T} {A : T} (m : nf Γ A) : forall {Δ : list T}, Ren Γ Δ -> nf Δ A
    := match m with
       | nf_ne _ _ n => fun Δ ρ => nf_ne (ne_ren n ρ)
       | nf_lam _ _ _ m => fun Δ ρ => nf_lam (nf_ren m (llift_ren ρ _))
       end.

  (** Weakening shifts a free variable. *)
  Example ne_ren_wk (A A'' : T)
    : ne_ren (ne_var (inr idpath : fvar (cons A nil) A)) (wk_ren (cons A nil) A'')
      = ne_var (inl (inr idpath) : fvar (cons A'' (cons A nil)) A) := idpath.

  Fixpoint ne_ren_ext {Γ : list T} {A : T} (n : ne Γ A) {Δ : list T} (ρ ρ' : Ren Γ Δ)
    (h : forall A v, ρ A v = ρ' A v) {struct n}
    : ne_ren n ρ = ne_ren n ρ'
  with nf_ren_ext {Γ : list T} {A : T} (m : nf Γ A) {Δ : list T} (ρ ρ' : Ren Γ Δ)
    (h : forall A v, ρ A v = ρ' A v) {struct m}
    : nf_ren m ρ = nf_ren m ρ'.
  Proof.
    - destruct n as [Γ A v | Γ A A' n m]; cbn.
      + exact (ap ne_var (h A v)).
      + exact (ap011 ne_app (ne_ren_ext _ _ n _ _ _ h) (nf_ren_ext _ _ m _ _ _ h)).
    - destruct m as [Γ b n | Γ A A' m]; cbn.
      + exact (ap nf_ne (ne_ren_ext _ _ n _ _ _ h)).
      + exact (ap nf_lam (nf_ren_ext _ _ m _ _ _ (llift_ren_ext ρ ρ' h A))).
  Qed.

  Fixpoint ne_ren_id {Γ : list T} {A : T} (n : ne Γ A) : ne_ren n (fun A v => v) = n
  with nf_ren_id {Γ : list T} {A : T} (m : nf Γ A) : nf_ren m (fun A v => v) = m.
  Proof.
    - destruct n as [Γ A v | Γ A A' n m]; cbn.
      + reflexivity.
      + exact (ap011 ne_app (ne_ren_id _ _ n) (nf_ren_id _ _ m)).
    - destruct m as [Γ b n | Γ A A' m]; cbn.
      + exact (ap nf_ne (ne_ren_id _ _ n)).
      + refine (ap nf_lam (_ @ nf_ren_id _ _ m)). apply nf_ren_ext.
        intros A'' [v | e]; reflexivity.
  Qed.

  Fixpoint ne_ren_ren {Γ : list T} {A : T} (n : ne Γ A) {Δ Θ : list T} (ρ : Ren Γ Δ)
    (ρ' : Ren Δ Θ) {struct n}
    : ne_ren (ne_ren n ρ) ρ' = ne_ren n (fun A v => ρ' A (ρ A v))
  with nf_ren_ren {Γ : list T} {A : T} (m : nf Γ A) {Δ Θ : list T} (ρ : Ren Γ Δ)
    (ρ' : Ren Δ Θ) {struct m}
    : nf_ren (nf_ren m ρ) ρ' = nf_ren m (fun A v => ρ' A (ρ A v)).
  Proof.
    - destruct n as [Γ A v | Γ A A' n m]; cbn.
      + reflexivity.
      + exact (ap011 ne_app (ne_ren_ren _ _ n _ _ _ _) (nf_ren_ren _ _ m _ _ _ _)).
    - destruct m as [Γ b n | Γ A A' m]; cbn.
      + exact (ap nf_ne (ne_ren_ren _ _ n _ _ _ _)).
      + refine (ap nf_lam (nf_ren_ren _ _ m _ _ _ _ @ _)). apply nf_ren_ext.
        intros A'' [v | e]; reflexivity.
  Qed.

  (** Embedding commutes with renaming. *)
  Fixpoint ne_emb_ren {Γ : list T} {A : T} (n : ne Γ A) {Δ : list T} (ρ : Ren Γ Δ) {struct n}
    : ne_emb (ne_ren n ρ) = lren (ne_emb n) ρ
  with nf_emb_ren {Γ : list T} {A : T} (m : nf Γ A) {Δ : list T} (ρ : Ren Γ Δ) {struct m}
    : nf_emb (nf_ren m ρ) = lren (nf_emb m) ρ.
  Proof.
    - destruct n as [Γ A v | Γ A A' n m]; cbn.
      + reflexivity.
      + exact (ap011 lapp (ne_emb_ren _ _ n _ _) (nf_emb_ren _ _ m _ _)).
    - destruct m as [Γ b n | Γ A A' m]; cbn.
      + exact (ne_emb_ren _ _ n _ _).
      + exact (ap llam (nf_emb_ren _ _ m _ _)).
  Qed.

  (** * 3. Erasure to de Bruijn trees *)

  (** The position of a variable, counted from the head of the context. *)
  Fixpoint fvar_index {Γ : list T} {A : T} : fvar Γ A -> nat
    := match Γ return fvar Γ A -> nat with
       | nil => Empty_rec
       | cons A' Γ => fun v => match v with
                               | inl v => S (fvar_index v)
                               | inr _ => O
                               end
       end.

  Fixpoint ne_tree {Γ : list T} {A : T} (n : ne Γ A) : LamTree
    := match n with
       | ne_var _ _ v => lt_var (fvar_index v)
       | ne_app _ _ _ n m => lt_app (ne_tree n) (nf_tree m)
       end
  with nf_tree {Γ : list T} {A : T} (m : nf Γ A) : LamTree
    := match m with
       | nf_ne _ _ n => ne_tree n
       | nf_lam _ _ _ m => lt_abs (nf_tree m)
       end.

  Example nf_tree_apply (b : B)
    : nf_tree (nf_apply b) = lt_abs (lt_abs (lt_app (lt_var 1) (lt_var 0))) := idpath.

  (** Codes of paths of trees, as [SimpleTypes]' codes of paths of types. *)
  Fixpoint lt_code (s t : LamTree) : Type
    := match s, t with
       | lt_var i, lt_var j => i = j
       | lt_app s1 s2, lt_app t1 t2 => lt_code s1 t1 * lt_code s2 t2
       | lt_abs s, lt_abs t => lt_code s t
       | _, _ => Empty
       end.

  Fixpoint lt_code_refl (s : LamTree) : lt_code s s
    := match s with
       | lt_var i => idpath
       | lt_app s1 s2 => (lt_code_refl s1, lt_code_refl s2)
       | lt_abs s => lt_code_refl s
       end.

  Definition lt_encode {s t : LamTree} (h : s = t) : lt_code s t
    := transport (lt_code s) h (lt_code_refl s).

  Fixpoint lt_code_dec (s t : LamTree) : Decidable (lt_code s t)
    := match s, t return Decidable (lt_code s t) with
       | lt_var i, lt_var j => dec_paths i j
       | lt_app s1 s2, lt_app t1 t2 => @decidable_prod _ _ (lt_code_dec s1 t1) (lt_code_dec s2 t2)
       | lt_abs s, lt_abs t => lt_code_dec s t
       | lt_var _, lt_app _ _ | lt_var _, lt_abs _ | lt_app _ _, lt_var _
       | lt_app _ _, lt_abs _ | lt_abs _, lt_var _ | lt_abs _, lt_app _ _ => inr idmap
       end.

  Example lt_code_dec_apply
    : lt_code_dec (lt_app (lt_var 1) (lt_var 0)) (lt_abs (lt_var 0)) = inr idmap
    := idpath.

  (** A variable is determined by its position, and determines its type. *)
  Lemma fvar_index_inj {Γ : list T} {A A' : T} (v : fvar Γ A) (w : fvar Γ A')
    (h : fvar_index v = fvar_index w)
    : {q : A = A' & transport (fvar Γ) q v = w}.
  Proof.
    induction Γ as [|A0 Γ IH] in A, A', v, w, h |- *.
    - destruct v.
    - destruct v as [v | e], w as [w | e']; cbn in h.
      + destruct (IH _ _ v w (ap nat_pred h)) as [q p]. exists q. destruct q, p. reflexivity.
      + exact (Empty_rec (neq_nat_zero_succ _ h^)).
      + exact (Empty_rec (neq_nat_zero_succ _ h)).
      + exists (e^ @ e'). destruct e, e'. reflexivity.
  Qed.

  Fixpoint ne_tree_inj {Γ : list T} {A : T} (n : ne Γ A) {A' : T} (n' : ne Γ A')
    (h : lt_code (ne_tree n) (ne_tree n')) {struct n}
    : {q : A = A' & transport (ne Γ) q n = n'}
  with nf_tree_inj {Γ : list T} {A : T} (m : nf Γ A) {A' : T} (m' : nf Γ A') (q : A = A')
    (h : lt_code (nf_tree m) (nf_tree m')) {struct m}
    : transport (nf Γ) q m = m'.
  Proof.
    - destruct n as [Γ A v | Γ A1 A n m]; destruct n' as [Γ' A' w | Γ' A2 A' n' m']; cbn in h.
      + destruct (fvar_index_inj v w h) as [q p]. exists q. destruct q, p. reflexivity.
      + destruct h.
      + destruct h.
      + destruct h as [h1 h2].
        destruct (ne_tree_inj _ _ n _ n' h1) as [q p].
        destruct (stype_encode q) as [c1 c2].
        destruct (stype_decode _ _ c1), (stype_decode _ _ c2).
        induction (path_ishprop idpath q). destruct p.
        exists idpath. exact (ap (ne_app n) (nf_tree_inj _ _ m _ m' idpath h2)).
    - destruct m as [Γ b n | Γ A1 A m]; destruct m' as [Γ' b' n' | Γ' A2 A' m']; cbn in h.
      + destruct (ne_tree_inj _ _ n _ n' h) as [q' p].
        induction (path_ishprop q' q). destruct p.
        destruct (stype_encode q' : b = b').
        induction (path_ishprop idpath q'). reflexivity.
      + exact (Empty_rec (stype_encode q)).
      + exact (Empty_rec (stype_encode q)).
      + destruct (stype_encode q) as [c1 c2].
        destruct (stype_decode _ _ c1), (stype_decode _ _ c2).
        induction (path_ishprop idpath q).
        exact (ap nf_lam (nf_tree_inj _ _ m _ m' idpath h)).
  Qed.

  (** * 4. Decidable paths *)

  Global Instance decidablepaths_nf (Γ : list T) (A : T) : DecidablePaths (nf Γ A).
  Proof.
    intros m m'. destruct (lt_code_dec (nf_tree m) (nf_tree m')) as [h | h].
    - exact (inl (nf_tree_inj m m' idpath h)).
    - exact (inr (fun p => h (lt_encode (ap nf_tree p)))).
  Defined. (* computes: dec_nf_apply *)

  Global Instance decidablepaths_ne (Γ : list T) (A : T) : DecidablePaths (ne Γ A).
  Proof.
    intros n n'. destruct (lt_code_dec (ne_tree n) (ne_tree n')) as [h | h].
    - apply inl. destruct (ne_tree_inj n n' h) as [q p].
      exact (ap (fun q => transport (ne Γ) q n) (path_ishprop idpath q) @ p).
    - exact (inr (fun p => h (lt_encode (ap ne_tree p)))).
  Defined. (* computes: dec_ne_var *)

  (** [λ f. λ x. x] is not [λ f. λ x. f x]. *)
  Example dec_nf_apply (b : B)
    : (if dec_paths (nf_lam (nf_lam (nf_ne (ne_var (inr idpath : fvar (cons (tbase b) _) _)))))
            (nf_apply b)
       then false else true) = true
    := idpath.

  (** The two variables of [[A; A]] differ. *)
  Example dec_ne_var (A : T)
    : (if dec_paths (ne_var (inr idpath : fvar (cons A (cons A nil)) A))
            (ne_var (inl (inr idpath) : fvar (cons A (cons A nil)) A))
       then false else true) = true
    := idpath.

  Global Instance ishset_nf (Γ : list T) (A : T) : IsHSet (nf Γ A) := _.
  Global Instance ishset_ne (Γ : list T) (A : T) : IsHSet (ne Γ A) := _.

End Normal.

Arguments ne B Γ A : clear implicits.
Arguments nf B Γ A : clear implicits.
