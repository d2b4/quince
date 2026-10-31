(** The existential in the generic structure [U] of
    [Logic/RegularGeneric], and every regular formula: Butz's
    [{z̄ | φ}^(U) = {z̄ | φ}]. The graph of the first [n] variables is
    an arrow [{x̄, y | φ} -> {x̄ | ∃y φ}] ([rfun_rex_proj]); it is a cover,
    [∃y φ(x̄, y) ⊢ ∃x̄' y' (φ(x̄', y') ∧ x̄' = x̄)] ([rd_rex_cover]), so a
    regular epi by Butz's Lemma 6.2 (ii), and followed by the
    inclusion of [{x̄ | ∃y φ}] it is the inclusion of [{x̄, y | φ}]
    followed by the projection ([rt_incl_wk]). Through the comparison
    this is a regular epi-mono factorisation of [rt_sub φ] followed by
    the projection [X^(n+1) -> X^n] ([rex_factorisation]), so
    [rt_sub (∃y φ)] is the image of [rt_sub φ] ([rt_sub_rex]). With
    the cases of [Logic/RegularGenericForm], induction on [φ] shows
    that an arrow into [X^n] factors through [rinterp U φ] exactly
    when it factors through [rt_sub φ] ([factors_rinterp_generic]), so
    the two are equal in the preorder of subobjects
    ([rinterp_generic]).

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 6, p. 29:
    "for regular formulae [φ(z̄)] that [{z̄ | φ}^(U) = {z̄ | φ}]", which
    Butz calls an easy induction and does not prove.

    Contents:
    1. The projection is a cover
    2. The image of the projection
    3. Every formula
    4. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus,
    RegularDerived, RegularBlock, RegularFunctional, RegularCompose,
    RegularLaws, RegularProduct, RegularPullback, RegularCover,
    RegularCoverEpi, RegularEpi, Subobject, SubobjectImage,
    SubobjectPullback, SubobjectExists, SubobjectStable,
    RegularCategory, RegularImage, FinitePowers, RegularSemantics,
    RegularSoundness, RegularSynCat, RegularTerminal, RegularMonic,
    RegularTuples, RegularGenericPower, RegularGeneric,
    RegularInclFactor, RegularGenericForm; Categories Category, Iso,
    MonicEpi; TypeTheory Binding, Substitution; Hierarchy FinSets,
    FinBlocks, Notations, Orders; HoTT Basics, Types, Truncations.Core,
    Colimits.Quotient, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks Notations Orders.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category Iso MonicEpi.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularDerived RegularBlock
  RegularFunctional RegularCompose RegularLaws RegularProduct RegularPullback RegularCover
  RegularCoverEpi RegularEpi Subobject SubobjectImage SubobjectPullback SubobjectExists SubobjectStable
  RegularCategory RegularImage FinitePowers RegularSemantics RegularSoundness RegularSynCat
  RegularTerminal RegularMonic RegularTuples RegularGenericPower RegularGeneric RegularInclFactor
  RegularGenericForm.

Local Open Scope hierarchy_scope.

(** * 1. The projection is a cover *)

Section Cover.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.
  Context {n : nat} (φ : rform Sg (S n)).

  Local Notation wk := (fun i : Fin n => (tvar (inl i : Fin (S n)) : term Sg (S n))).

  (** [φ(x̄, y) ⊢ ∃y' φ(x̄, y')]. *)
  Definition rd_rex_wk : rderiv T φ (rsubst (rex φ) wk).
  Proof.
    cbn [rsubst].
    refine (transport (fun ψ => rderiv T ψ _) _
              (rd_ex_intro T (rsubst φ (lift_sub 1 wk)) (tvar (inr tt : Fin (S n))))).
    unfold rinst. refine (rsubst_rsubst _ _ _ @ _ @ rsubst_var φ).
    apply rsubst_ext. intros [i|[]]; reflexivity.
  Defined. (* data: a derivation, which the functional formula uses *)

  Definition rex_proj_functional : RFunctional T φ (rex φ) (rgraph φ wk)
    := rgraph_functional T rd_rex_wk.

  (** [∃y φ(x̄, y) ⊢ ∃x̄' y' (φ(x̄', y') ∧ x̄' = x̄)]. *)
  Definition rd_rex_cover : rderiv T (rex φ) (rexs (S n) (rconv (rgraph φ wk))).
  Proof.
    refine (rd_exs_elim T 1 φ _ _).
    pose proof (rd_subst _ _ (fin_app n (S n) wk tvar) (rd_image_corestrict T (φ := rgraph φ wk))) as d.
    rewrite rgraph_at in d.
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ (transport (rderiv T φ) (rsubst_var φ)^ (rd_refl φ))
                            (rd_reqs_refl T _))
              (transport (rderiv T _) _ d)).
    refine (rsubst_rsubst_pw _ _ _ _ _). intro i. exact (fin_app_l n (S n) _ _ i).
  Defined. (* data: a derivation, which the cover uses *)

End Cover.

(** * 2. The image of the projection *)

Section Image.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence} (R : IsRegular (rt_cat T)).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).
  Local Notation wk n := (fun i : Fin n => (tvar (inl i : Fin (S n)) : term Sg (S n))).

  Context {n : nat} (φ : rform Sg (S n)).

  (** [{x̄, y | φ} → {x̄ | ∃y φ}], the graph of [x̄]. *)
  Definition rfun_rex_proj : rfun T ((S n; φ) : rt_ob) ((n; rex φ) : rt_ob)
    := (rgraph φ (wk n); rex_proj_functional T φ).

  Definition isregularepi_rex_proj : @IsRegularEpi (rt_cat T) _ _ (class_of _ rfun_rex_proj)
    := isregularepi_rt_cover T rfun_rex_proj (rd_rex_cover T φ).

  (** The inclusion of [{x̄, y | φ}] followed by the projection. *)
  Lemma rt_incl_wk
    : cat_comp (A := rt_cat T) (sub_mor (rt_incl T φ)) (rt_wk T n)
      = cat_comp (A := rt_cat T) (class_of _ rfun_rex_proj) (sub_mor (rt_incl T (rex φ))).
  Proof.
    pose (f0 := (rgraph φ (wk n); rgraph_functional T (p := rtop) (rd_top φ))
                : rfun T ((S n; φ) : rt_ob) (rt_pow n)).
    refine ((rt_eq_of_deriv T f0 (rfun_comp T (rfun_incl T (rd_top φ)) (rfun_tuple T (wk n)))
               (rd_graph_comp T (ts := tvar) (r' := rtop) (rd_top _) (wk n)))^ @ _).
    exact (rt_eq_of_deriv T f0 (rfun_comp T rfun_rex_proj (rfun_incl T (rd_top _)))
             (rd_rcomp_id_r_inv T (rex_proj_functional T φ))).
  Qed.

  (** [{x̄, y | φ} ↠ {x̄ | ∃y φ} ↣ X^n]. *)
  Definition rex_factorisation
    : @RegEpiMonoFactorisation (rt_cat T) _ _ (cat_comp (sub_mor (rt_sub T R φ)) (pbpr1 tz PB)).
  Proof.
    refine (Build_RegEpiMonoFactorisation (C := rt_cat T) ((n; rex φ) : rt_ob)
              (class_of _ rfun_rex_proj) (sub_mor (rt_sub T R (rex φ))) isregularepi_rex_proj
              (sub_monic (rt_sub T R (rex φ))) _).
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) rt_incl_wk^ @ assoc' _ _ _ @ _ @ assoc _ _ _).
    exact (ap (cat_comp _) (rt_cmp_succ_pr1 T R n)^).
  Defined. (* data: the factorisation, whose image is used *)

  (** [{x̄ | ∃y φ}] is the image of [{x̄, y | φ}] under the projection. *)
  Theorem rt_sub_rex
    : (sub_exists IM (pbpr1 tz PB) (rt_sub T R φ) ≤ rt_sub T R (rex φ))
      * (rt_sub T R (rex φ) ≤ sub_exists IM (pbpr1 tz PB) (rt_sub T R φ)).
  Proof. exact (image_unique _ (image_of_factorisation rex_factorisation)). Qed.

End Image.

(** * 3. Every formula *)

Section Formula.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence} (R : IsRegular (rt_cat T)).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).
  Local Notation X := (rt_pow (Sg := Sg) 1).
  Local Notation pw := (fpow tz PB X).
  Local Notation U := (rt_generic T R).
  Local Notation FT := (FactorsThrough (C := rt_cat T)).

  (** Butz: [{z̄ | φ}^(U) = {z̄ | φ}], as factoring the same arrows. *)
  Theorem factors_rinterp_generic {n : nat} (φ : rform Sg n) {c : rt_ob (Sg := Sg)}
    (g : hom (A := rt_cat T) c (pw n))
    : FT g (rinterp U φ) <-> FT g (rt_sub T R φ).
  Proof.
    revert c g. induction φ as [n | n s t | n P ts | n φ IHφ ψ IHψ | n φ IH]; intros c g.
    - exact (fun _ => factors_rt_sub_top T R g, fun _ => factors_top g).
    - exact (iff_inverse (factors_rt_sub_req T R g s t)).
    - exact (iff_inverse (factors_rt_sub_atom T R g P ts)).
    - refine (iff_compose _ (iff_inverse (factors_rt_sub_and T R g φ ψ))).
      split.
      + intro f. exact (fst (IHφ _ g) (factors_le f (sub_meet_l PB _ _)),
                        fst (IHψ _ g) (factors_le f (sub_meet_r PB _ _))).
      + intros [f1 f2]. exact (factors_meet PB (snd (IHφ _ g) f1) (snd (IHψ _ g) f2)).
    - pose (le1 := fst (IH _ (sub_mor (rinterp U φ))) (sub_le_refl _)).
      pose (le2 := snd (IH _ (sub_mor (rt_sub T R φ))) (sub_le_refl _)).
      destruct (rt_sub_rex T R φ) as [a b].
      split.
      + intro f. exact (factors_le f (sub_le_trans (sub_exists_mono IM _ le1) a)).
      + intro f. exact (factors_le f (sub_le_trans b (sub_exists_mono IM _ le2))).
  Qed.

  Corollary rinterp_generic {n : nat} (φ : rform Sg n)
    : (rinterp U φ ≤ rt_sub T R φ) * (rt_sub T R φ ≤ rinterp U φ).
  Proof.
    exact (fst (factors_rinterp_generic φ (sub_mor (rinterp U φ))) (sub_le_refl _),
           snd (factors_rinterp_generic φ (sub_mor (rt_sub T R φ))) (sub_le_refl _)).
  Qed.

End Formula.

(** * 4. Examples *)

(** [∃y φ] is the one-variable block [∃], which [rd_rex_cover]
    eliminates. *)
Example rex_rexs_one {Sg : FolSig} {n : nat} (φ : rform Sg (S n)) : rexs 1 φ = rex φ := idpath.

(** The projection's formula is [φ(x̄, y) ∧ x̄ = x̄']. *)
Example rfun_rex_proj_form {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {n : nat}
  (φ : rform Sg (S n))
  : (rfun_rex_proj T φ).1 = rgraph φ (fun i : Fin n => tvar (inl i : Fin (S n))) := idpath.

(** The factorisation's monic is that of [{x̄ | ∃y φ}]. *)
Example rex_factorisation_sub {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  (R : IsRegular (rt_cat T)) {n : nat} (φ : rform Sg (S n))
  : fac_mono (rex_factorisation T R φ) = sub_mor (rt_sub T R (rex φ)) := idpath.
