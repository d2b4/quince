(** The formulas [⊤], [∧], atoms and equations in the generic
    structure [U] of [Logic/RegularGeneric]: each is interpreted as its
    own subobject [rt_sub φ = {x̄ | φ}] of [X^n], in the sense that an
    arrow into [X^n] factors through one exactly when it factors
    through the other. An arrow [g] factors through [rt_sub φ] when
    [g] followed by the inverse comparison factors through [{x̄ | φ}]
    in [{x̄ | ⊤}] ([factors_rt_sub_iff]), where [Logic/RegularInclFactor]
    decides it; the inverse comparison carries a term to its graph and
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
    1. Through the comparison
    2. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus, Subobject,
    SubobjectImage, SubobjectStable, RegularCategory, FinitePowers,
    RegularSemantics, RegularSoundness, RegularSynCat, RegularTuples,
    RegularGenericPower, RegularGeneric, RegularInclFactor; Categories
    Category, Iso; TypeTheory Binding; Hierarchy FinSets; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding.
From Quince.Categories Require Import Category Iso.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus Subobject SubobjectImage
  SubobjectStable RegularCategory FinitePowers RegularSemantics RegularSoundness RegularSynCat
  RegularTuples RegularGenericPower RegularGeneric RegularInclFactor.

(** * 1. Through the comparison *)

Section Comparison.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence} (R : IsRegular (rt_cat T)).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation X := (rt_pow (Sg := Sg) 1).
  Local Notation pw := (fpow tz PB X).
  Local Notation κ := (rt_cmp T R).
  Local Notation κiso n := (isiso_rt_cmp T R n).
  Local Notation κinv n := (iso_inv (isiso_rt_cmp T R n)).
  Local Notation U := (rt_generic T R).
  Local Notation FT := (FactorsThrough (C := rt_cat T)).

  (** [g] factors through [{x̄ | φ}] in [X^n] when [g · κ⁻¹] does in
      [{x̄ | ⊤}]. *)
  Lemma factors_rt_sub_iff {n : nat} {c : rt_ob (Sg := Sg)} (g : hom (A := rt_cat T) c (pw n))
    (φ : rform Sg n)
    : FT g (rt_sub T R φ) <-> FT (cat_comp g (κinv n)) (rt_incl T φ).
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
    : cat_comp (A := rt_cat T) (κinv n) (rt_tuple T (fun _ : Fin 1 => t)) = rinterp_term U t.
  Proof.
    refine (ap (cat_comp _) (rt_cmp_term T R t)^ @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) (iso_retr (κiso n)) @ id_left _).
  Qed.

  Lemma rt_cmp_inv_sub {m n : nat} (σ : Fin m -> term Sg n)
    : cat_comp (A := rt_cat T) (κinv n) (rt_tuple T σ) = cat_comp (rinterp_sub U σ) (κinv m).
  Proof.
    refine ((id_right _)^ @ ap (cat_comp _) (iso_sect (κiso m))^ @ assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) (assoc' _ _ _ @ ap (cat_comp _) (rt_cmp_sub T R σ)^ @ assoc _ _ _) @ _).
    exact (ap (fun w => cat_comp (cat_comp w _) _) (iso_retr (κiso n)) @ ap (fun w => cat_comp w _) (id_left _)).
  Qed.

  Lemma factors_rt_sub_top {n : nat} {c : rt_ob (Sg := Sg)} (g : hom (A := rt_cat T) c (pw n))
    : FT g (rt_sub T R (rtop (n := n))).
  Proof. exact (snd (factors_rt_sub_iff g rtop) (factors_rt_incl_top T _)). Qed.

  Lemma factors_rt_sub_and {n : nat} {c : rt_ob (Sg := Sg)} (g : hom (A := rt_cat T) c (pw n))
    (φ ψ : rform Sg n)
    : FT g (rt_sub T R (rand φ ψ)) <-> FT g (rt_sub T R φ) * FT g (rt_sub T R ψ).
  Proof.
    split.
    - intro f. destruct (fst (factors_rt_incl_and T _ φ ψ) (fst (factors_rt_sub_iff g _) f)) as [f1 f2].
      exact (snd (factors_rt_sub_iff g φ) f1, snd (factors_rt_sub_iff g ψ) f2).
    - intros [f1 f2]. apply (snd (factors_rt_sub_iff g _)).
      exact (snd (factors_rt_incl_and T _ φ ψ) (fst (factors_rt_sub_iff g φ) f1, fst (factors_rt_sub_iff g ψ) f2)).
  Qed.

  (** [{x̄ | φ[σ]}] is the pullback of [{ȳ | φ}] along [⟦σ⟧]. *)
  Lemma factors_rt_sub_subst {m n : nat} {c : rt_ob (Sg := Sg)} (g : hom (A := rt_cat T) c (pw n))
    (σ : Fin m -> term Sg n) (φ : rform Sg m)
    : FT g (rt_sub T R (rsubst φ σ)) <-> FT (cat_comp g (rinterp_sub U σ)) (rt_sub T R φ).
  Proof.
    refine (iff_compose (factors_rt_sub_iff g _) (iff_compose (factors_rt_incl_subst T _ σ φ) _)).
    refine (iff_compose _ (iff_inverse (factors_rt_sub_iff _ φ))).
    pose (p := assoc' _ _ _ @ ap (cat_comp g) (rt_cmp_inv_sub σ) @ assoc _ _ _).
    exact (fun f => factors_path f p, fun f => factors_path f p^).
  Qed.

  (** The atom [P(t̄)]. *)
  Theorem factors_rt_sub_atom {n : nat} {c : rt_ob (Sg := Sg)} (g : hom (A := rt_cat T) c (pw n))
    (P : fol_pred Sg) (ts : Fin (fol_pred_arity P) -> term Sg n)
    : FT g (rt_sub T R (ratom P ts)) <-> FT g (rinterp U (ratom P ts)).
  Proof.
    refine (iff_compose _ (iff_inverse (factors_ratom U g P ts))).
    exact (factors_rt_sub_subst g ts (ratom P tvar)).
  Qed.

  (** The equation [s = t]. *)
  Theorem factors_rt_sub_req {n : nat} {c : rt_ob (Sg := Sg)} (g : hom (A := rt_cat T) c (pw n))
    (s t : term Sg n)
    : FT g (rt_sub T R (req s t)) <-> FT g (rinterp U (req s t)).
  Proof.
    refine (iff_compose (factors_rt_sub_iff g _) (iff_compose (factors_rt_incl_req T _ s t) _)).
    refine (iff_compose _ (iff_inverse (factors_req U g s t))).
    pose (p := fun u => assoc' _ _ _ @ ap (cat_comp g) (rt_cmp_inv_term u)).
    split; intro e; [exact ((p s)^ @ e @ p t) | exact (p s @ e @ (p t)^)].
  Qed.

End Comparison.

(** * 2. Examples *)

(** [rt_sub φ] is [rt_incl φ] followed by the comparison. *)
Example rt_sub_mor {Sg : FolSig} (T : RegTheory Sg) `{Univalence} (R : IsRegular (rt_cat T))
  {n : nat} (φ : rform Sg n)
  : sub_mor (rt_sub T R φ) = cat_comp (A := rt_cat T) (sub_mor (rt_incl T φ)) (rt_cmp T R n)
  := idpath.

(** An atom is the substitution of its terms in the atom on the
    variables, which [factors_rt_sub_atom] uses. *)
Example ratom_rsubst_var {Sg : FolSig} {n : nat} (P : fol_pred Sg)
  (ts : Fin (fol_pred_arity P) -> term Sg n)
  : rsubst (ratom P tvar) ts = ratom P ts := idpath.

