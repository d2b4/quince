(** Soundness of Butz's calculus for many-sorted regular logic
    ([Logic/SortedRegularCalculus]) in a regular category, for the
    interpretation of [Logic/SortedSemantics]. A structure is a model of
    a theory ([SModel]) when each axiom [φ ⇒ ψ] has
    [{F | φ} ≤ {F | ψ}] in every context [F] holding the free variables
    of both; then every derivable [φ ⊢_F ψ] has [{F | φ} ≤ {F | ψ}]
    ([sorted_soundness]).

    The rules for equality are checked on factorisations: [u] factors
    through [{F | s = t}] exactly when [u · s = u · t]
    ([factors_sfeq]), and through the conjunction of the equations
    [xᵢ = yᵢ] exactly when [u] equalises each pair of projections
    ([factors_sveqs]). Weakening (rule 1.3) and the passage to the
    context of rule 2.3's first half use the inclusion of contexts
    ([sinterp_incl] of [Logic/SortedSubstitution]); rule 1.4 is
    Lemma 3.4 ([sinterp_subst_remove]);
    rule 2.3 is the adjunction [∃_π ⊣ π^*] with Lemma 3.3, and its first
    half also the unit [ψ ≤ ∃y ψ] in the context [(y, F)]
    ([sinterp_ex_unit]).

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Lemma 4.1 (Soundness)
    and its proof, pp. 20-21, and the definition of a model, pp. 13-14.
    Butz states the lemma with [{x̄ | φ} ≤ {x̄ | φ}], a misprint for
    [ψ]. Differences: a model satisfies each axiom in every context
    holding its free variables, where Butz takes the tuple of its free
    variables; contexts are lists, which may repeat a variable
    ([Logic/SortedSemantics]); and rule 2.3's first half, from
    [∃y ψ ⊢_F p] to [ψ ⊢_{(y, F)} p], allows [y] in [F], so it uses the
    unit in the context [(y, F)] and the inclusion of [F] in it, where
    Butz cites Lemma 3.3.

    Contents:
    1. Factorisations through interpretations
    2. The unit of [∃]
    3. Models and soundness

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListPairs Notations.
From Quince.Categories Require Import Category Terminal.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectImage SubobjectExists
  SubobjectStable RegularCategory FinitePowers ExtensionSquare SortedRegularSyntax
  SortedRegularCalculus SortedSemantics SortedSubstitution.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Factorisations through interpretations *)

Section Factor.

  Context `{Funext} {C : PreCategory} {R : IsRegular C} {Sg : SortedSig} (M : SortedStructure R Sg).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation Xs := (sst_obj M).

  Lemma factors_sfeq {Γ : SortedCtx Sg} {a : C} (u : hom a (ctx_ob M Γ)) {X : ss_sort Sg}
    (s t : sterm Sg X) (h : FvIn (sfeq X s t) Γ)
    : FactorsThrough u (sinterp M (sfeq X s t) Γ h)
      <-> cat_comp u (sinterp_term M Γ s (fun x hx => h x (inl hx)))
          = cat_comp u (sinterp_term M Γ t (fun x hx => h x (inr hx))).
  Proof.
    split.
    - intro g. apply (fst (factors_diag tz PB _ _)).
      exact (factors_path (pull_factors PB _ g) (pbpair_comp tz PB u _ _)).
    - intro p. apply (factors_pull PB _).
      refine (factors_path _ (pbpair_comp tz PB u _ _)^).
      exact (snd (factors_diag tz PB _ _) p).
  Qed.

  (** An equation between variables. *)
  Lemma factors_sfeq_var {Γ : SortedCtx Sg} {a : C} (u : hom a (ctx_ob M Γ)) (X : ss_sort Sg)
    (i₁ i₂ : nat) (h : FvIn (sfeq X (stvar X i₁) (stvar X i₂)) Γ)
    : FactorsThrough u (sinterp M (sfeq X (stvar X i₁) (stvar X i₂)) Γ h)
      <-> forall h₁ h₂, cat_comp u (ctx_proj M Γ (X, i₁) h₁) = cat_comp u (ctx_proj M Γ (X, i₂) h₂).
  Proof.
    split.
    - intros g h₁ h₂. refine (ap (cat_comp u) (ctx_proj_irr M Γ (X, i₁) _ _) @ _
                              @ ap (cat_comp u) (ctx_proj_irr M Γ (X, i₂) _ _)).
      exact (fst (factors_sfeq u _ _ h) g).
    - intro p. apply (snd (factors_sfeq u _ _ h)). exact (p _ _).
  Qed.

  Definition factors_sfrel {Γ : SortedCtx Sg} {a : C} (u : hom a (ctx_ob M Γ)) (Rl : ss_rel Sg)
    (ts : forall k, sterm Sg (ss_rel_dom Rl k)) (h : FvIn (sfrel Rl ts) Γ)
    : FactorsThrough u (sinterp M (sfrel Rl ts) Γ h)
      <-> FactorsThrough
            (cat_comp u (famtup tz PB (fun k => Xs (ss_rel_dom Rl k))
                           (fun k => sinterp_term M Γ (ts k) (fun x hx => h x (k; hx)))))
            (sst_rel M Rl)
    := (pull_factors PB _, factors_pull PB _).

  (** The conjunction of the equations [s i, v₁ i = s i, v₂ i]. *)
  Lemma factors_sveqs {Γ : SortedCtx Sg} {a : C} (u : hom a (ctx_ob M Γ)) {k : nat}
    (s : Fin k -> ss_sort Sg) (v₁ v₂ : Fin k -> nat) (h : FvIn (sveqs s v₁ v₂) Γ)
    : FactorsThrough u (sinterp M (sveqs s v₁ v₂) Γ h)
      <-> forall i h₁ h₂, cat_comp u (ctx_proj M Γ (s i, v₁ i) h₁)
                         = cat_comp u (ctx_proj M Γ (s i, v₂ i) h₂).
  Proof.
    induction k as [|k IH].
    - split; [intros _ [] | intros _; exact (factors_top u)].
    - split.
      + intros g [i | []] h₁ h₂.
        * exact (fst (IH (fun i => s (inl i)) (fun i => v₁ (inl i)) (fun i => v₂ (inl i)) _)
                   (factors_le g (sub_meet_l PB _ _)) i h₁ h₂).
        * exact (fst (factors_sfeq_var u _ _ _ _) (factors_le g (sub_meet_r PB _ _)) h₁ h₂).
      + intro p. refine (factors_meet PB _ _).
        * apply (snd (IH (fun i => s (inl i)) (fun i => v₁ (inl i)) (fun i => v₂ (inl i)) _)).
          intros i. exact (p (inl i)).
        * exact (snd (factors_sfeq_var u (s (inr tt)) (v₁ (inr tt)) (v₂ (inr tt))
                        (fun x hx => h x (inr hx))) (p (inr tt))).
  Qed.

  (** Tuples of variables equalised by [u] pairwise agree after [u]. *)
  Lemma famtup_vars_path {Γ : SortedCtx Sg} {a : C} (u : hom a (ctx_ob M Γ)) {k : nat}
    (s : Fin k -> ss_sort Sg) (v₁ v₂ : Fin k -> nat)
    (p : forall i h₁ h₂, cat_comp u (ctx_proj M Γ (s i, v₁ i) h₁)
                         = cat_comp u (ctx_proj M Γ (s i, v₂ i) h₂))
    (h₁ : forall i, InList (s i, v₁ i) Γ) (h₂ : forall i, InList (s i, v₂ i) Γ)
    : cat_comp u (famtup tz PB (fun i => Xs (s i)) (fun i => ctx_proj M Γ (s i, v₁ i) (h₁ i)))
      = cat_comp u (famtup tz PB (fun i => Xs (s i)) (fun i => ctx_proj M Γ (s i, v₂ i) (h₂ i))).
  Proof.
    refine (famtup_comp tz PB u _ _ @ _ @ (famtup_comp tz PB u _ _)^).
    apply famtup_ext. intro i. exact (p i _ _).
  Qed.

End Factor.

Example factors_sfrel_unfold `{Funext} {C : PreCategory} {R : IsRegular C} {Sg : SortedSig}
  (M : SortedStructure R Sg) {Γ : SortedCtx Sg} {a : C} (u : hom a (ctx_ob M Γ)) (Rl : ss_rel Sg)
  (ts : forall k, sterm Sg (ss_rel_dom Rl k)) (h : FvIn (sfrel Rl ts) Γ)
  : fst (factors_sfrel M u Rl ts h) = pull_factors (reg_pullbacks R) _ := idpath.

(** * 2. The unit of [∃] *)

Section Unit.

  Context `{Funext} {C : PreCategory} {R : IsRegular C} {Sg : SortedSig} (M : SortedStructure R Sg).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).
  Local Notation Xs := (sst_obj M).

  (** [{(y, Γ) | ψ} ≤ {(y, Γ) | ∃y ψ}], through the arrow
      [(y, Γ) -> (y, y, Γ)] doubling [y]. *)
  Lemma sinterp_ex_unit (X : ss_sort Sg) (i : nat) (ψ : sform Sg) (Γ : SortedCtx Sg)
    (h : FvIn ψ ((X, i) :: Γ)) (h' : FvIn (sfex X i ψ) ((X, i) :: Γ))
    : sinterp M ψ ((X, i) :: Γ) h ≤ sinterp M (sfex X i ψ) ((X, i) :: Γ) h'.
  Proof.
    pose (Γ' := (X, i) :: Γ).
    pose (δ := pbpair tz PB (cat_id (ctx_ob M Γ')) (pbpr2 tz PB)
               : hom (ctx_ob M Γ') (ctx_ob M ((X, i) :: Γ'))).
    pose (S := sinterp M ψ ((X, i) :: Γ') (fvin_ex h')).
    assert (ag : Agree M ((X, i) :: Γ') Γ' δ (ffree ψ)).
    { intros x _ hΓ hΔ. destruct (dec_svar (X, i) x) as [p | n].
      - destruct p.
        refine (ap (cat_comp δ) (ctx_proj_head M Γ' (X, i) _) @ _ @ (ctx_proj_head M Γ (X, i) _)^).
        exact (pbpair_pr2 tz PB _ _).
      - rewrite (ctx_proj_tail M Γ' (X, i) x n hΓ hΔ).
        exact (assoc δ _ _ @ ap (fun w => cat_comp w (ctx_proj M Γ' x hΔ)) (pbpair_pr1 tz PB _ _)
               @ id_left _). }
    refine (sub_le_trans (fst (sinterp_rename M ψ ((X, i) :: Γ') Γ' δ ag (fvin_ex h') h)) _).
    refine (sub_le_trans (sub_pull_mono PB δ (sub_exists_unit PB IM (pbpr1 tz PB) S)) _).
    refine (sub_le_trans (snd (sub_pull_comp PB δ (pbpr1 tz PB) _)) _).
    refine (sub_le_trans (sub_pull_path PB (pbpair_pr1 tz PB _ _) _) _).
    exact (fst (sub_pull_id PB _)).
  Qed.

End Unit.

(** * 3. Models and soundness *)

Section Soundness.

  Context `{Funext} {C : PreCategory} {R : IsRegular C} {Sg : SortedSig} (M : SortedStructure R Sg).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).
  Local Notation Xs := (sst_obj M).

  (** Every axiom holds in [M], in every context holding its free
      variables. *)
  Definition SModel (T : STheory Sg) : Type
    := forall φ ψ, T φ ψ -> forall (F : SortedCtx Sg) (hφ : FvIn φ F) (hψ : FvIn ψ F),
         sinterp M φ F hφ ≤ sinterp M ψ F hψ.

  Definition sempty_model : SModel (sempty_theory Sg) := fun _ _ e => Empty_rec e.

  (** Butz's Lemma 4.1. *)
  Theorem sorted_soundness (T : STheory Sg) (mT : SModel T) {F : SortedCtx Sg} {φ ψ : sform Sg}
    (d : sderiv T F φ ψ) (hφ : FvIn φ F) (hψ : FvIn ψ F)
    : sinterp M φ F hφ ≤ sinterp M ψ F hψ.
  Proof.
    revert hφ hψ.
    induction d as [F φ ψ ax _ _ | F p _ | F p q r d1 IH1 d2 IH2 | F y p q d IH
                   | F Y j b φ ψ d IH s1 s2 hb | F p _ | F r p q d IH | F r p q d IH
                   | F r p q d1 IH1 d2 IH2 | F X i ψ p d IH | F X i ψ p ny _ d IH
                   | X i | X i₁ i₂ | X i₁ i₂ i₃ | f v₁ v₂ | Rl v₁ v₂];
      intros hφ hψ.
    - exact (mT _ _ ax F hφ hψ).
    - exact (sinterp_irr M p F hφ hψ).
    - exact (sub_le_trans (IH1 hφ (snd (sderiv_fv T d1))) (IH2 _ hψ)).
    - (* 1.3: weakening, along the inclusion of [F] in [(y, F)]. *)
      pose (s := (fun x h => inr h) : forall x, InList x F -> InList x (y :: F)).
      pose (fv := sderiv_fv T d).
      refine (sub_le_trans (fst (sinterp_incl M p F (y :: F) s (fst fv) hφ)) _).
      refine (sub_le_trans (sub_pull_mono PB (sctx_incl M F (y :: F) s) (IH (fst fv) (snd fv))) _).
      exact (snd (sinterp_incl M q F (y :: F) s (snd fv) hψ)).
    - (* 1.4: substitution, by Lemma 3.4. *)
      pose (fv := sderiv_fv T d).
      refine (sub_le_trans (fst (sinterp_subst_remove M j b φ s1 F hb (fst fv) hφ)) _).
      refine (sub_le_trans (sub_pull_mono PB _ (IH (fst fv) (snd fv))) _).
      exact (snd (sinterp_subst_remove M j b ψ s2 F hb (snd fv) hψ)).
    - exact (sub_le_top _).
    - pose (h := snd (sderiv_fv T d)).
      exact (sub_le_trans (IH hφ h) (sub_le_trans (sub_meet_l PB _ _) (sinterp_irr M p F _ hψ))).
    - pose (h := snd (sderiv_fv T d)).
      exact (sub_le_trans (IH hφ h) (sub_le_trans (sub_meet_r PB _ _) (sinterp_irr M q F _ hψ))).
    - exact (sub_meet_glb PB (IH1 hφ _) (IH2 hφ _)).
    - (* 2.3, first half: the unit, then the inclusion of [F] in [(y, F)]. *)
      pose (s := (fun x h => inr h) : forall x, InList x F -> InList x ((X, i) :: F)).
      pose (fv := sderiv_fv T d).
      pose (hex := (fun x hx => inr (fst fv x hx)) : FvIn (sfex X i ψ) ((X, i) :: F)).
      refine (sub_le_trans (sinterp_ex_unit M X i ψ F hφ hex) _).
      refine (sub_le_trans (fst (sinterp_incl M (sfex X i ψ) F ((X, i) :: F) s (fst fv) hex)) _).
      refine (sub_le_trans (sub_pull_mono PB (sctx_incl M F ((X, i) :: F) s)
                              (IH (fst fv) (snd fv))) _).
      exact (snd (sinterp_incl M p F ((X, i) :: F) s (snd fv) hψ)).
    - (* 2.3, second half: [∃_π ⊣ π^*] and Lemma 3.3. *)
      apply (snd (sub_exists_adj PB IM (pbpr1 tz PB) _ _)).
      pose (hp := (fun x hx => inr (hψ x hx)) : FvIn p ((X, i) :: F)).
      refine (sub_le_trans (IH (fvin_ex hφ) hp) _).
      refine (fst (sinterp_rename M p F ((X, i) :: F) (pbpr1 tz PB) _ hψ hp)).
      intros x hx hΓ hΔ.
      assert (n : (X, i) <> x) by (intro e; destruct e; exact (ny (hψ _ hx))).
      exact (ctx_proj_tail M F (X, i) x n hΔ hΓ)^.
    - (* 3.1 *)
      apply (snd (factors_sfeq_var M _ X i i hψ)). intros h₁ h₂.
      exact (ap (cat_comp _) (ctx_proj_irr M _ (X, i) h₁ h₂)).
    - (* 3.2 *)
      apply (snd (factors_sfeq_var M _ X i₂ i₁ hψ)). intros h₁ h₂.
      exact (fst (factors_sfeq_var M _ X i₁ i₂ hφ) (sub_le_refl _) h₂ h₁)^.
    - (* 3.3 *)
      apply (snd (factors_sfeq_var M _ X i₁ i₃ hψ)). intros h₁ h₃.
      pose (h₂ := inr (inl idpath) : InList ((X, i₂) : SVar Sg) [(X, i₁), (X, i₂), (X, i₃)]).
      exact (fst (factors_sfeq_var M _ X i₁ i₂ _) (sub_meet_l PB _ _) h₁ h₂
             @ fst (factors_sfeq_var M _ X i₂ i₃ _) (sub_meet_r PB _ _) h₂ h₃).
    - (* 3.4 *)
      apply (snd (factors_sfeq M _ _ _ hψ)).
      pose (p := fst (factors_sveqs M (sub_mor (sinterp M (sveqs (ss_func_dom f) v₁ v₂) _ hφ))
                        (ss_func_dom f) v₁ v₂ hφ) (sub_le_refl _)).
      cbn [sinterp_term].
      refine (assoc _ _ _ @ _ @ (assoc _ _ _)^).
      apply (ap (fun w => cat_comp w (sst_func M f))).
      exact (famtup_vars_path M _ (ss_func_dom f) v₁ v₂ p _ _).
    - (* 3.5 *)
      apply (snd (factors_sfrel M _ Rl _ hψ)).
      pose (p := fst (factors_sveqs M (sub_mor (sinterp M _ _ hφ)) (ss_rel_dom Rl) v₁ v₂
                        (fun x hx => hφ x (inl hx))) (sub_meet_l PB _ _)).
      pose (g := fst (factors_sfrel M (sub_mor (sinterp M _ _ hφ)) Rl _ (fun x hx => hφ x (inr hx)))
                   (sub_meet_r PB _ _)).
      refine (factors_path g _).
      exact (famtup_vars_path M _ (ss_rel_dom Rl) v₁ v₂ p _ _).
  Qed.

End Soundness.

Example sempty_model_unfold `{Funext} {C : PreCategory} {R : IsRegular C} {Sg : SortedSig}
  (M : SortedStructure R Sg) (φ ψ : sform Sg) (e : Empty)
  : sempty_model M φ ψ e = Empty_rec e := idpath.

(** By soundness, rule 3.1 holds in every structure. *)
Example sorted_soundness_refl `{Funext} {C : PreCategory} {R : IsRegular C} {Sg : SortedSig}
  (M : SortedStructure R Sg) (X : ss_sort Sg) (i : nat) (h : FvIn sftop [(X, i)])
  (h' : FvIn (sfeq X (stvar X i) (stvar X i)) [(X, i)])
  : sinterp M sftop [(X, i)] h ≤ sinterp M (sfeq X (stvar X i) (stvar X i)) [(X, i)] h'
  := sorted_soundness M _ (sempty_model M) (sd_eq_refl _ X i) h h'.
