(** The formulas [⊤], [∧], atoms and equations in the generic
    structure [U] of [Logic/RegularGeneric]: each is interpreted as its
    own subobject [rt_sub φ = {x̄ | φ}] of [X^n], in the sense that an
    arrow into [X^n] factors through one exactly when it factors
    through the other. An arrow [g] factors through [rt_sub φ] when
    [g] followed by the inverse comparison factors through the image
    of [{x̄ | φ}] in [{x̄ | ⊤}] ([factors_rt_sub_iff]), where
    [Logic/RegularInclFactor] decides it, carried along the embedding
    ([factors_ff_incl_subst] and its siblings: an arrow of [D] into an
    image is merely an image, and factoring is a proposition); the inverse comparison carries a term to its graph and
    a substitution [⟦σ⟧] to its tuple ([rt_cmp_inv_term],
    [rt_cmp_inv_sub]), so [{x̄ | φ[σ]}] is the pullback of [{ȳ | φ}]
    along [⟦σ⟧] ([factors_rt_sub_subst]) and the atom and the equation
    have the factorisations of their interpretations
    ([factors_rt_sub_atom], [factors_rt_sub_req]). The existential and
    the induction over formulas are a later step.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 6, p. 29:
    "for regular formulae [φ(z̄)] that [{z̄ | φ}^(U) = {z̄ | φ}]", which
    Butz calls an easy induction and does not prove. Here equality of
    subobjects is factoring the same arrows, and the cases are proved
    separately.

    Contents:
    1. Along the embedding
    2. Through the comparison
    3. Examples

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding.
From Quince.Categories Require Import Category Functor FullyFaithful Iso FullyFaithfulPullbacks.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus Subobject SubobjectImage
  SubobjectStable RegularCategory FinitePowers RegularSemantics RegularSoundness RegularSynCat
  RegularTuples RegularGenericPower RegularGeneric RegularInclFactor SubobjectFullyFaithful.

(** * 1. Along the embedding *)

(** The factorisations of [Logic/RegularInclFactor], for an arrow of
    [D] into the image of [{x̄ | ⊤}]: each is a proposition, so the
    arrow may be taken to be an image. *)
Section Embedding.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {D : PreCategory}
    (E : FFOnto (rt_cat T) D).

  Local Notation F := (ffo_functor E).
  Local Notation FT := (FactorsThrough (C := D)).
  Local Notation incl φ := (sub_ff E (rt_incl T φ)).

  Local Ltac reduce c h := revert c h; refine (ff_surj_ind F (ffo_surj E) _ _); intro c;
    refine (ff_hom_ind F (ffo_ff E) _ _); intro h.

  Lemma factors_ff_incl_top {n : nat} {c : D} (h : hom c (F (rt_pow n))) : FT h (incl rtop).
  Proof. reduce c h. exact (snd (factors_ff_iff E h _) (factors_rt_incl_top T h)). Qed.

  Lemma factors_ff_incl_and {n : nat} {c : D} (h : hom c (F (rt_pow n))) (φ ψ : rform Sg n)
    : FT h (incl (rand φ ψ)) <-> FT h (incl φ) * FT h (incl ψ).
  Proof.
    reduce c h.
    refine (iff_compose (factors_ff_iff E h _) (iff_compose (factors_rt_incl_and T h φ ψ) _)).
    exact (fun f => (snd (factors_ff_iff E h _) (fst f), snd (factors_ff_iff E h _) (snd f)),
           fun f => (fst (factors_ff_iff E h _) (fst f), fst (factors_ff_iff E h _) (snd f))).
  Qed.

  Lemma factors_ff_incl_subst {n m : nat} {c : D} (h : hom c (F (rt_pow n)))
    (σ : Fin m -> term Sg n) (φ : rform Sg m)
    : FT h (incl (rsubst φ σ)) <-> FT (cat_comp h (fmor F (rt_tuple T σ))) (incl φ).
  Proof.
    reduce c h.
    refine (iff_compose (factors_ff_iff E h _) (iff_compose (factors_rt_incl_subst T h σ φ) _)).
    refine (iff_compose (iff_inverse (factors_ff_iff E _ _)) _).
    pose (p := fmor_comp F h (rt_tuple T σ)).
    exact (fun f => factors_path f p, fun f => factors_path f p^).
  Qed.

  Lemma factors_ff_incl_req {n : nat} {c : D} (h : hom c (F (rt_pow n))) (s t : term Sg n)
    : FT h (incl (req s t))
      <-> cat_comp h (fmor F (rt_tuple T (fun _ : Fin 1 => s)))
          = cat_comp h (fmor F (rt_tuple T (fun _ : Fin 1 => t))).
  Proof.
    reduce c h.
    refine (iff_compose (factors_ff_iff E h _) (iff_compose (factors_rt_incl_req T h s t) _)).
    pose (p := fun u => fmor_comp F h (rt_tuple T (fun _ : Fin 1 => u))).
    split; intro e.
    - exact ((p s)^ @ ap (fmor F) e @ p t).
    - exact (@equiv_inv _ _ _ (@isequiv_ap _ _ (@fmor _ _ F _ _) (ffo_ff E _ _) _ _)
               (p s @ e @ (p t)^)).
  Qed.

End Embedding.

(** * 2. Through the comparison *)

Section Comparison.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {D : PreCategory} (R : IsRegular D)
    (E : FFOnto (rt_cat T) D).

  Local Notation F := (ffo_functor E).
  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation X := (F (rt_pow (Sg := Sg) 1)).
  Local Notation pw := (fpow tz PB X).
  Local Notation κ := (rt_cmp T R E).
  Local Notation κiso n := (isiso_rt_cmp T R E n).
  Local Notation κinv n := (iso_inv (isiso_rt_cmp T R E n)).
  Local Notation U := (rt_generic T R E).
  Local Notation FT := (FactorsThrough (C := D)).
  Local Notation incl φ := (sub_ff E (rt_incl T φ)).

  (** [g] factors through [{x̄ | φ}] in [X^n] when [g · κ⁻¹] does in
      [{x̄ | ⊤}]. *)
  Lemma factors_rt_sub_iff {n : nat} {c : D} (g : hom c (pw n)) (φ : rform Sg n)
    : FT g (rt_sub T R E φ) <-> FT (cat_comp g (κinv n)) (incl φ).
  Proof.
    split.
    - intros [k p]. exists k.
      exact ((id_right _)^ @ ap (cat_comp _) (iso_sect (κiso n))^ @ assoc _ _ _
             @ ap (fun w => cat_comp w _) (assoc' _ _ _ @ p)).
    - intros [k p]. exists k.
      exact (assoc _ _ _ @ ap (fun w => cat_comp w _) p @ assoc' _ _ _
             @ ap (cat_comp g) (iso_retr (κiso n)) @ id_right _).
  Qed.

  (** The inverse comparison carries a term to its graph. *)
  Lemma rt_cmp_inv_term {n : nat} (t : term Sg n)
    : cat_comp (κinv n) (fmor F (rt_tuple T (fun _ : Fin 1 => t))) = rinterp_term U t.
  Proof.
    refine (ap (cat_comp _) (rt_cmp_term T R E t)^ @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) (iso_retr (κiso n)) @ id_left _).
  Qed.

  Lemma rt_cmp_inv_sub {m n : nat} (σ : Fin m -> term Sg n)
    : cat_comp (κinv n) (fmor F (rt_tuple T σ)) = cat_comp (rinterp_sub U σ) (κinv m).
  Proof.
    refine ((id_right _)^ @ ap (cat_comp _) (iso_sect (κiso m))^ @ assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) (assoc' _ _ _ @ ap (cat_comp _) (rt_cmp_sub T R E σ)^ @ assoc _ _ _) @ _).
    exact (ap (fun w => cat_comp (cat_comp w _) _) (iso_retr (κiso n)) @ ap (fun w => cat_comp w _) (id_left _)).
  Qed.

  Lemma factors_rt_sub_top {n : nat} {c : D} (g : hom c (pw n)) : FT g (rt_sub T R E (rtop (n := n))).
  Proof. exact (snd (factors_rt_sub_iff g rtop) (factors_ff_incl_top T E _)). Qed.

  Lemma factors_rt_sub_and {n : nat} {c : D} (g : hom c (pw n)) (φ ψ : rform Sg n)
    : FT g (rt_sub T R E (rand φ ψ)) <-> FT g (rt_sub T R E φ) * FT g (rt_sub T R E ψ).
  Proof.
    split.
    - intro f. destruct (fst (factors_ff_incl_and T E _ φ ψ) (fst (factors_rt_sub_iff g _) f)) as [f1 f2].
      exact (snd (factors_rt_sub_iff g φ) f1, snd (factors_rt_sub_iff g ψ) f2).
    - intros [f1 f2]. apply (snd (factors_rt_sub_iff g _)).
      exact (snd (factors_ff_incl_and T E _ φ ψ) (fst (factors_rt_sub_iff g φ) f1, fst (factors_rt_sub_iff g ψ) f2)).
  Qed.

  (** [{x̄ | φ[σ]}] is the pullback of [{ȳ | φ}] along [⟦σ⟧]. *)
  Lemma factors_rt_sub_subst {m n : nat} {c : D} (g : hom c (pw n))
    (σ : Fin m -> term Sg n) (φ : rform Sg m)
    : FT g (rt_sub T R E (rsubst φ σ)) <-> FT (cat_comp g (rinterp_sub U σ)) (rt_sub T R E φ).
  Proof.
    refine (iff_compose (factors_rt_sub_iff g _) (iff_compose (factors_ff_incl_subst T E _ σ φ) _)).
    refine (iff_compose _ (iff_inverse (factors_rt_sub_iff _ φ))).
    pose (p := assoc' _ _ _ @ ap (cat_comp g) (rt_cmp_inv_sub σ) @ assoc _ _ _).
    exact (fun f => factors_path f p, fun f => factors_path f p^).
  Qed.

  (** The atom [P(t̄)]. *)
  Theorem factors_rt_sub_atom {n : nat} {c : D} (g : hom c (pw n))
    (P : fol_pred Sg) (ts : Fin (fol_pred_arity P) -> term Sg n)
    : FT g (rt_sub T R E (ratom P ts)) <-> FT g (rinterp U (ratom P ts)).
  Proof.
    refine (iff_compose _ (iff_inverse (factors_ratom U g P ts))).
    exact (factors_rt_sub_subst g ts (ratom P tvar)).
  Qed.

  (** The equation [s = t]. *)
  Theorem factors_rt_sub_req {n : nat} {c : D} (g : hom c (pw n)) (s t : term Sg n)
    : FT g (rt_sub T R E (req s t)) <-> FT g (rinterp U (req s t)).
  Proof.
    refine (iff_compose (factors_rt_sub_iff g _) (iff_compose (factors_ff_incl_req T E _ s t) _)).
    refine (iff_compose _ (iff_inverse (factors_req U g s t))).
    pose (p := fun u => assoc' _ _ _ @ ap (cat_comp g) (rt_cmp_inv_term u)).
    split; intro e; [exact ((p s)^ @ e @ p t) | exact (p s @ e @ (p t)^)].
  Qed.

End Comparison.

(** * 3. Examples *)

(** [rt_sub φ] is [rt_incl φ] followed by the comparison. *)
Example rt_sub_mor {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {D : PreCategory}
  (R : IsRegular D) (E : FFOnto (rt_cat T) D) {n : nat} (φ : rform Sg n)
  : sub_mor (rt_sub T R E φ) = cat_comp (sub_mor (sub_ff E (rt_incl T φ))) (rt_cmp T R E n)
  := idpath.

(** An atom is the substitution of its terms in the atom on the
    variables, which [factors_rt_sub_atom] uses. *)
Example ratom_rsubst_var {Sg : FolSig} {n : nat} (P : fol_pred Sg)
  (ts : Fin (fol_pred_arity P) -> term Sg n)
  : rsubst (ratom P tvar) ts = ratom P ts := idpath.

