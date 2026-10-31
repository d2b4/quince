(** Soundness of the regular calculus: a sequent derivable from a
    regular theory holds in every model of the theory in a regular
    category. A structure is a model of a theory ([RegModel]) when
    each axiom [φ ⊢_n ψ] has [⟦φ⟧ ≤ ⟦ψ⟧] as subobjects of [X^n]; then
    every derivation of [φ ⊢_n ψ] gives [⟦φ⟧ ≤ ⟦ψ⟧] ([reg_soundness]).

    Since [S ≤ T] is a factorisation of [S]'s monic through [T], each
    rule for equality is checked on factorisations: a morphism [u]
    factors through [⟦s = t⟧] exactly when [u · ⟦s⟧ = u · ⟦t⟧]
    ([factors_req]), through a finite conjunction when it factors through
    each conjunct ([factors_rconj]), and through an atom when [u] followed
    by the tuple of its terms factors through the predicate
    ([factors_ratom]). The rule for [∃] is the adjunction [∃ ⊣ π^*]
    with Lemma 3.3, [rinterp_rshift], and the substitution rule is
    [rinterp_rsubst]. The Frobenius rule is [regular_frobenius], again
    with Lemma 3.3. In sets ([hset_regular]) the relation symbol read
    as equality is a model of the axiom [R(x₁, x₀) ⊢ x₁ = x₀]
    ([hset_eq_model]).

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Lemma 4.1 (Soundness)
    and its proof, pp. 20-21. Butz states the lemma with
    [{x | φ} ≤ {x | φ}], a misprint for [ψ]; his proof uses the
    equaliser of the pair of projections for rules 3.2 and 3.3, which
    here are the factorisations through the pullback of the diagonal.

    Contents:
    1. Factorisations through interpretations
    2. Models and soundness
    3. Sets

    Layer: Logic.
    Dependencies: RegularSemantics, RegularCalculus, FinitePowers,
    RegularCategory, RegularSyntax, Syntax, Subobject, SubobjectPullback,
    SubobjectImage, SubobjectExists, SubobjectStable; TypeTheory Binding;
    Categories Category; Hierarchy FinSets, Notations, Orders; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Notations Orders.
From Quince.TypeTheory Require Import Binding.
From Quince.Categories Require Import Category.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus Subobject SubobjectPullback
  SubobjectImage SubobjectExists SubobjectStable RegularCategory FinitePowers RegularSemantics.

Local Open Scope hierarchy_scope.

(** * 1. Factorisations through interpretations *)

Section Factor.

  Context {C : PreCategory} {R : IsRegular C} {Sg : FolSig} (M : RegStructure R Sg).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation X := (rs_carrier M).
  Local Notation pw := (fpow tz PB X).

  Lemma factors_req {n : nat} {a : C} (u : hom a (pw n)) (s t : term Sg n)
    : FactorsThrough u (rinterp M (req s t))
      <-> cat_comp u (rinterp_term M s) = cat_comp u (rinterp_term M t).
  Proof.
    split.
    - intro g. apply (fst (factors_diag tz PB _ _)).
      exact (factors_path (pull_factors PB _ g) (pbpair_comp tz PB _ _ _)).
    - intro p. apply (factors_pull PB _).
      refine (factors_path _ (pbpair_comp tz PB _ _ _)^).
      exact (snd (factors_diag tz PB _ _) p).
  Qed.

  Lemma factors_rconj {n k : nat} {a : C} (u : hom a (pw n)) (φs : Fin k -> rform Sg n)
    : FactorsThrough u (rinterp M (rconj k φs)) <-> forall i, FactorsThrough u (rinterp M (φs i)).
  Proof.
    induction k as [|k IH].
    - split; [intros _ [] | intros _; exact (factors_top u)].
    - split.
      + intros g [i|[]].
        * exact (fst (IH _) (factors_le g (sub_meet_l PB _ _)) i).
        * exact (factors_le g (sub_meet_r PB _ _)).
      + intro h. exact (factors_meet PB (snd (IH _) (fun i => h (inl i))) (h (inr tt))).
  Qed.

  Lemma factors_reqs {n k : nat} {a : C} (u : hom a (pw n)) (s t : Fin k -> term Sg n)
    : FactorsThrough u (rinterp M (reqs s t))
      <-> forall i, cat_comp u (rinterp_term M (s i)) = cat_comp u (rinterp_term M (t i)).
  Proof.
    split.
    - intros g i. exact (fst (factors_req u _ _) (fst (factors_rconj u _) g i)).
    - intro p. apply (snd (factors_rconj u _)). intro i. exact (snd (factors_req u _ _) (p i)).
  Qed.

  Definition factors_ratom {n : nat} {a : C} (u : hom a (pw n)) (P : fol_pred Sg)
    (ts : Fin (fol_pred_arity P) -> term Sg n)
    : FactorsThrough u (rinterp M (ratom P ts))
      <-> FactorsThrough (cat_comp u (ftuple tz PB X (fun i => rinterp_term M (ts i))))
            (rs_pred M P)
    := (pull_factors PB _, factors_pull PB _).

  (** Tuples of terms agreeing after [u] agree after [u]. *)
  Lemma ftuple_terms_path {n k : nat} {a : C} (u : hom a (pw n)) (s t : Fin k -> term Sg n)
    (p : forall i, cat_comp u (rinterp_term M (s i)) = cat_comp u (rinterp_term M (t i)))
    : cat_comp u (ftuple tz PB X (fun i => rinterp_term M (s i)))
      = cat_comp u (ftuple tz PB X (fun i => rinterp_term M (t i))).
  Proof.
    refine (ftuple_comp tz PB X _ _ @ _ @ (ftuple_comp tz PB X _ _)^).
    exact (ftuple_ext tz PB X _ _ p).
  Qed.

End Factor.

(** * 2. Models and soundness *)

Section Soundness.

  Context `{Funext} {C : PreCategory} {R : IsRegular C} {Sg : FolSig} (M : RegStructure R Sg).

  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).

  (** Every axiom holds in [M]. *)
  Definition RegModel (T : RegTheory Sg) : Type
    := forall (n : nat) (φ ψ : rform Sg n), T n φ ψ -> rinterp M φ ≤ rinterp M ψ.

  Definition reg_empty_model : RegModel (reg_empty_theory Sg) := fun _ _ _ e => Empty_rec e.

  (** Butz's Lemma 4.1. *)
  Theorem reg_soundness (T : RegTheory Sg) (mT : RegModel T) {n : nat} {φ ψ : rform Sg n}
    (d : rderiv T φ ψ) : rinterp M φ ≤ rinterp M ψ.
  Proof.
    induction d.
    - exact (mT _ _ _ t).
    - exact (sub_le_refl _).
    - exact (sub_le_trans IHd1 IHd2).
    - exact (sub_le_trans (fst (rinterp_rsubst M φ σ))
               (sub_le_trans (sub_pull_mono PB _ IHd) (snd (rinterp_rsubst M ψ σ)))).
    - exact (sub_le_top _).
    - exact (sub_le_trans IHd (sub_meet_l PB _ _)).
    - exact (sub_le_trans IHd (sub_meet_r PB _ _)).
    - exact (sub_meet_glb PB IHd1 IHd2).
    - apply (snd (sub_exists_adj PB IM _ _ _)).
      exact (sub_le_trans IHd (fst (rinterp_rshift M p))).
    - refine (sub_le_trans _ (snd (rinterp_rshift M p))).
      exact (fst (sub_exists_adj PB IM _ _ _) IHd).
    - refine (sub_le_trans (fst (regular_frobenius R _ _ _)) _).
      apply (sub_exists_mono IM).
      exact (sub_meet_mono PB (sub_le_refl _) (snd (rinterp_rshift M p))).
    - apply (snd (factors_req M _ t t)). reflexivity.
    - apply (snd (factors_req M _ t s)).
      exact (fst (factors_req M _ s t) (sub_le_refl _))^.
    - apply (snd (factors_req M _ s u)).
      exact (fst (factors_req M _ s t) (sub_meet_l PB _ _)
             @ fst (factors_req M _ t u) (sub_meet_r PB _ _)).
    - apply (snd (factors_req M _ _ _)).
      refine (assoc _ _ _ @ _ @ assoc' _ _ _).
      exact (ap (fun w => cat_comp w _)
               (ftuple_terms_path M _ s t (fst (factors_reqs M _ s t) (sub_le_refl _)))).
    - apply (snd (factors_ratom M _ P t)).
      refine (factors_path (fst (factors_ratom M _ P s) (sub_meet_r PB _ _)) _).
      exact (ftuple_terms_path M _ s t (fst (factors_reqs M _ s t) (sub_meet_l PB _ _))).
  Qed.

End Soundness.

Example reg_empty_model_unfold `{Funext} {C : PreCategory} {R : IsRegular C} {Sg : FolSig}
  (M : RegStructure R Sg) {n : nat} (φ ψ : rform Sg n) (e : Empty)
  : reg_empty_model M n φ ψ e = Empty_rec e := idpath.

(** * 3. Sets *)

(** One axiom in scope 2: [R(x₁, x₀) ⊢ x₁ = x₀]. *)
Definition rel_eq_theory : RegTheory rel_sig
  := fun n => match n with
              | 2%nat => fun φ ψ => prod (ratom (Sg := rel_sig) tt tvar = φ)
                                         (req (tvar var1) (tvar var0) = ψ)
              | _ => fun _ _ => Empty
              end.

Example rel_eq_theory_axiom
  : rel_eq_theory 2%nat (ratom (Sg := rel_sig) tt tvar) (req (tvar var1) (tvar var0))
  := (idpath, idpath).

(** In sets, the relation read as equality is a model of it. *)
Lemma hset_eq_model `{Funext} (A : HSet) : RegModel (hset_eq_structure A) rel_eq_theory.
Proof.
  intros [|[|[|n]]] φ ψ e; [destruct e | destruct e | | destruct e].
  destruct e as [[] []].
  apply (snd (factors_req (hset_eq_structure A) _ _ _)).
  pose (g := fst (factors_ratom (hset_eq_structure A) _ tt tvar) (sub_le_refl _)).
  apply path_forall. intro d.
  exact (transport _ (ap10 g.2 d @ ap10 (ftuple_fproj (reg_isterminal hset_regular)
                                           (reg_pullbacks hset_regular) A (n := 2)) _)
           (g.1 d).2).
Qed.

(** So, by soundness, the relation is symmetric there. *)
Example hset_eq_model_sym `{Funext} (A : HSet)
  : rinterp (hset_eq_structure A) (ratom (Sg := rel_sig) tt tvar)
    ≤ rinterp (hset_eq_structure A) (req (tvar var0) (tvar var1) : rform rel_sig 2)
  := reg_soundness _ rel_eq_theory (hset_eq_model A)
       (rd_cut _ _ _ (rd_ax _ _ rel_eq_theory_axiom) (rd_eq_sym rel_eq_theory _ _)).
