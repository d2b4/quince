(** Butz's Lemmas 3.3 and 3.4 for the interpretation of
    [Logic/SortedSemantics]. The renaming lemma ([sinterp_rename]): an
    arrow [ρ : ctx_ob Δ -> ctx_ob Γ] that reads each free variable of
    [φ] in [Γ] as it is read in [Δ] ([Agree]) pulls [{Γ | φ}] back to
    [{Δ | φ}]. Butz's Lemma 3.3, a dummy variable ([sinterp_dummy]), the
    passage to a larger context ([sinterp_incl]) and the independence
    of the proof that the free variables lie in the context
    ([sinterp_irr]) are instances. Butz's Lemma 3.4, substitution
    ([sinterp_subst]): when [ρ] reads [y] as the term [b] and every
    other free variable as itself, and [b] is substitutable for [y],
    [ρ] pulls [{Γ | φ}] back to [{Δ | φ[b/y]}]; [ctx_subst_mor] is such
    a [ρ] from the context with [y] removed, as in the calculus's rule
    1.4 ([sinterp_subst_remove]).

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Lemmas 3.3 (p. 14)
    and 3.4 (p. 15) with their proofs. Differences: Butz compares the
    context [(y, z̄)] with [z̄], by the projection for Lemma 3.3 and by
    [⟨b, id⟩] for Lemma 3.4; here both lemmas are stated for any arrow
    between contexts with the stated readings, and those arrows are
    instances. Contexts may repeat a variable, read at its first
    occurrence ([Logic/SortedSemantics]).

    Contents:
    1. Renaming, and Butz's Lemma 3.3
    2. Substitution: Butz's Lemma 3.4

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List Notations.
From Quince.Categories Require Import Category Terminal.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectImage SubobjectExists
  SubobjectStable RegularCategory FinitePowers ExtensionSquare SortedRegularSyntax
  SortedRegularCalculus SortedSemantics.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Renaming, and Butz's Lemma 3.3 *)

Section Renaming.

  Context `{Funext} {C : PreCategory} {R : IsRegular C} {Sg : SortedSig} (M : SortedStructure R Sg).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).
  Local Notation Xs := (sst_obj M).

  (** [ρ] reads each variable satisfying [P] in [Γ] as it is read in
      [Δ]. *)
  Definition Agree (Γ Δ : SortedCtx Sg) (ρ : hom (ctx_ob M Δ) (ctx_ob M Γ)) (P : SVar Sg -> Type)
    : Type
    := forall x, P x -> forall hΓ hΔ, cat_comp ρ (ctx_proj M Γ x hΓ) = ctx_proj M Δ x hΔ.

  Lemma sinterp_term_rename (Γ Δ : SortedCtx Sg) (ρ : hom (ctx_ob M Δ) (ctx_ob M Γ))
    {X : ss_sort Sg} (t : sterm Sg X) (a : Agree Γ Δ ρ (tfree t)) hΓ hΔ
    : cat_comp ρ (sinterp_term M Γ t hΓ) = sinterp_term M Δ t hΔ.
  Proof.
    induction t as [X i | c | f ts IH]; cbn [sinterp_term].
    - exact (a (X, i) idpath _ _).
    - exact (assoc ρ _ _ @ ap (fun w => cat_comp w (sst_const M c))
                             (term_unique tz (cat_comp ρ (term_mor tz _)) (term_mor tz _))).
    - refine (assoc ρ _ _ @ ap (fun w => cat_comp w (sst_func M f)) _).
      refine (famtup_comp tz PB ρ _ _ @ famtup_ext tz PB _ _ _ _).
      intro k. exact (IH k (fun x hx => a x (k; hx)) _ _).
  Qed.

  (** Extending both contexts by one variable keeps the agreement. *)
  Lemma sagree_ext (Γ Δ : SortedCtx Sg) (ρ : hom (ctx_ob M Δ) (ctx_ob M Γ)) (X : ss_sort Sg) (i : nat)
    (P : SVar Sg -> Type) (a : Agree Γ Δ ρ (fun x => prod (P x) ((X, i) <> x)))
    : Agree ((X, i) :: Γ) ((X, i) :: Δ) (fext tz PB (Xs X) ρ) P.
  Proof.
    intros x hx hΓ hΔ. destruct (dec_svar (X, i) x) as [p | n].
    - destruct p.
      refine (ap (cat_comp _) (ctx_proj_head M Γ (X, i) _) @ _ @ (ctx_proj_head M Δ (X, i) _)^).
      exact (fext_pr2 tz PB _ _).
    - rewrite (ctx_proj_tail M Γ _ x n hΓ (inlist_tail n hΓ)),
        (ctx_proj_tail M Δ _ x n hΔ (inlist_tail n hΔ)).
      refine (assoc (fext tz PB (Xs X) ρ) _ _
              @ ap (fun w => cat_comp w (ctx_proj M Γ x _)) (fext_pr1 tz PB _ _) @ assoc' _ _ _ @ _).
      exact (ap (cat_comp _) (a x (hx, n) _ _)).
  Qed.

  (** [{Δ | φ} = ρ^* {Γ | φ}]. *)
  Theorem sinterp_rename (φ : sform Sg) (Γ Δ : SortedCtx Sg) (ρ : hom (ctx_ob M Δ) (ctx_ob M Γ))
    (a : Agree Γ Δ ρ (ffree φ)) hΓ hΔ
    : (sinterp M φ Δ hΔ ≤ sub_pull PB ρ (sinterp M φ Γ hΓ))
      * (sub_pull PB ρ (sinterp M φ Γ hΓ) ≤ sinterp M φ Δ hΔ).
  Proof.
    revert Γ Δ ρ a hΓ hΔ.
    induction φ as [X s t | Rl ts | | φ IHφ ψ IHψ | X i φ IH]; intros Γ Δ ρ a hΓ hΔ; cbn [sinterp].
    - assert (p : pbpair tz PB (sinterp_term M Δ s (fun x hx => hΔ x (inl hx)))
                    (sinterp_term M Δ t (fun x hx => hΔ x (inr hx)))
                  = cat_comp ρ (pbpair tz PB (sinterp_term M Γ s (fun x hx => hΓ x (inl hx)))
                                  (sinterp_term M Γ t (fun x hx => hΓ x (inr hx))))).
      { refine (_ @ (pbpair_comp tz PB ρ _ _)^).
        exact (ap011 (pbpair tz PB)
                 (sinterp_term_rename _ _ ρ s (fun x hx => a x (inl hx)) _ _)^
                 (sinterp_term_rename _ _ ρ t (fun x hx => a x (inr hx)) _ _)^). }
      exact (sub_le_trans (sub_pull_path PB p _) (fst (sub_pull_comp PB _ _ _)),
             sub_le_trans (snd (sub_pull_comp PB _ _ _)) (sub_pull_path PB p^ _)).
    - assert (p : famtup tz PB _ (fun k => sinterp_term M Δ (ts k) (fun x hx => hΔ x (k; hx)))
                  = cat_comp ρ (famtup tz PB (fun k => Xs (ss_rel_dom Rl k))
                                  (fun k => sinterp_term M Γ (ts k) (fun x hx => hΓ x (k; hx))))).
      { refine (_ @ (famtup_comp tz PB ρ _ _)^). apply famtup_ext. intro k.
        exact (sinterp_term_rename _ _ ρ (ts k) (fun x hx => a x (k; hx)) _ _)^. }
      exact (sub_le_trans (sub_pull_path PB p _) (fst (sub_pull_comp PB _ _ _)),
             sub_le_trans (snd (sub_pull_comp PB _ _ _)) (sub_pull_path PB p^ _)).
    - exact (sub_pull_top PB _, sub_le_top _).
    - pose (e1 := IHφ Γ Δ ρ (fun x hx => a x (inl hx)) (fun x hx => hΓ x (inl hx))
                    (fun x hx => hΔ x (inl hx))).
      pose (e2 := IHψ Γ Δ ρ (fun x hx => a x (inr hx)) (fun x hx => hΓ x (inr hx))
                    (fun x hx => hΔ x (inr hx))).
      exact (sub_le_trans (sub_meet_mono PB (fst e1) (fst e2)) (snd (sub_pull_meet PB _ _ _)),
             sub_le_trans (fst (sub_pull_meet PB _ _ _)) (sub_meet_mono PB (snd e1) (snd e2))).
    - pose (e := IH ((X, i) :: Γ) ((X, i) :: Δ) (fext tz PB (Xs X) ρ) (sagree_ext Γ Δ ρ X i (ffree φ) a)
                   (fvin_ex hΓ) (fvin_ex hΔ)).
      pose (bc := fext_beck_chevalley tz PB IM (Xs X) (reg_stable R) ρ
                    (sinterp M φ ((X, i) :: Γ) (fvin_ex hΓ))).
      exact (sub_le_trans (sub_exists_mono IM _ (fst e)) (snd bc),
             sub_le_trans (fst bc) (sub_exists_mono IM _ (snd e))).
  Qed.

  (** The interpretation does not depend on the proof that the free
      variables lie in the context. *)
  Corollary sinterp_irr (φ : sform Sg) (Γ : SortedCtx Sg) (h h' : FvIn φ Γ)
    : sinterp M φ Γ h ≤ sinterp M φ Γ h'.
  Proof.
    refine (sub_le_trans (fst (sinterp_rename φ Γ Γ (cat_id _) _ h h)) _).
    - intros x _ hΓ hΔ. exact (id_left _ @ ctx_proj_irr M _ _ _ _).
    - refine (sub_le_trans _ (snd (sinterp_rename φ Γ Γ (cat_id _) _ h h'))).
      + exact (sub_le_refl _).
      + intros x _ hΓ hΔ. exact (id_left _ @ ctx_proj_irr M _ _ _ _).
  Qed.

  (** Butz's Lemma 3.3: [{(y, Γ) | φ} = π^* {Γ | φ}] for [y] not free
      in [φ]. *)
  Corollary sinterp_dummy (φ : sform Sg) (Γ : SortedCtx Sg) (y : SVar Sg) (ny : ~ ffree φ y)
    (hΓ : FvIn φ Γ) (hy : FvIn φ (y :: Γ))
    : (sinterp M φ (y :: Γ) hy ≤ sub_pull PB (pbpr1 tz PB) (sinterp M φ Γ hΓ))
      * (sub_pull PB (pbpr1 tz PB) (sinterp M φ Γ hΓ) ≤ sinterp M φ (y :: Γ) hy).
  Proof.
    refine (sinterp_rename φ Γ (y :: Γ) (pbpr1 tz PB) _ hΓ hy). intros x hx hx' hx''.
    assert (n : y <> x) by (intro e; destruct e; exact (ny hx)).
    exact (ctx_proj_tail M Γ y x n _ hx')^.
  Qed.

  (** A larger context: [{Δ | φ} = ι^* {Γ | φ}] for [Γ ⊆ Δ]. *)
  Corollary sinterp_incl (φ : sform Sg) (Γ Δ : SortedCtx Sg) (s : forall x, InList x Γ -> InList x Δ)
    (hΓ : FvIn φ Γ) (hΔ : FvIn φ Δ)
    : (sinterp M φ Δ hΔ ≤ sub_pull PB (sctx_incl M Γ Δ s) (sinterp M φ Γ hΓ))
      * (sub_pull PB (sctx_incl M Γ Δ s) (sinterp M φ Γ hΓ) ≤ sinterp M φ Δ hΔ).
  Proof.
    refine (sinterp_rename φ Γ Δ (sctx_incl M Γ Δ s) _ hΓ hΔ).
    intros x _ hx hx'. exact (sctx_incl_proj M Γ Δ s x hx hx').
  Qed.

End Renaming.

(** * 2. Substitution: Butz's Lemma 3.4 *)

Section Substitution.

  Context `{Funext} {C : PreCategory} {R : IsRegular C} {Sg : SortedSig} (M : SortedStructure R Sg).

  Local Notation tz := (reg_isterminal R).
  Local Notation PB := (reg_pullbacks R).
  Local Notation IM := (reg_images R).
  Local Notation Xs := (sst_obj M).

  Lemma sinterp_term_subst {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y) (Γ Δ : SortedCtx Sg)
    (ρ : hom (ctx_ob M Δ) (ctx_ob M Γ)) (hb : forall x, tfree b x -> InList x Δ)
    {X : ss_sort Sg} (t : sterm Sg X)
    (a : Agree M Γ Δ ρ (fun x => prod (tfree t x) ((Y, j) <> x)))
    (ab : tfree t (Y, j) -> forall hΓ, cat_comp ρ (ctx_proj M Γ (Y, j) hΓ) = sinterp_term M Δ b hb)
    hΓ hΔ
    : sinterp_term M Δ (stsubst j b t) hΔ = cat_comp ρ (sinterp_term M Γ t hΓ).
  Proof.
    induction t as [X i | c | f ts IH].
    - revert hΔ. cbn [stsubst]. unfold svar_subst. destruct (dec_paths X Y) as [p | np].
      + destruct p. destruct (dec_paths i j) as [q | nq].
        * destruct q. intro hΔ. cbn. exact (sinterp_term_irr M _ _ _ _ @ (ab idpath _)^).
        * intro hΔ. cbn. refine (a (X, i) (idpath, _) _ _)^.
          intro e. exact (nq (ap snd e)^).
      + intro hΔ. cbn. refine (a (X, i) (idpath, _) _ _)^.
        intro e. exact (np (ap fst e)^).
    - cbn [stsubst sinterp_term].
      exact (ap (fun w => cat_comp w (sst_const M c))
               (term_unique tz (term_mor tz _) (cat_comp ρ (term_mor tz _))) @ assoc' ρ _ _).
    - cbn [stsubst sinterp_term]. refine (_ @ assoc' ρ _ _).
      apply (ap (fun w => cat_comp w (sst_func M f))).
      refine (_ @ (famtup_comp tz PB ρ _ _)^). apply famtup_ext. intro k.
      exact (IH k (fun x hx => a x ((k; fst hx), snd hx)) (fun hy => ab (k; hy)) _ _).
  Qed.

  (** Butz's Lemma 3.4: [{Δ | φ[b/y]} = ρ^* {Γ | φ}] when [ρ] reads
      [y] as [b] and the other free variables of [φ] as themselves. *)
  Theorem sinterp_subst {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y) (φ : sform Sg)
    (sb : Substitutable j b φ) (Γ Δ : SortedCtx Sg) (ρ : hom (ctx_ob M Δ) (ctx_ob M Γ))
    (hb : forall x, tfree b x -> InList x Δ)
    (a : Agree M Γ Δ ρ (fun x => prod (ffree φ x) ((Y, j) <> x)))
    (ab : ffree φ (Y, j) -> forall hΓ, cat_comp ρ (ctx_proj M Γ (Y, j) hΓ) = sinterp_term M Δ b hb)
    hΓ hΔ
    : (sinterp M (sfsubst j b φ) Δ hΔ ≤ sub_pull PB ρ (sinterp M φ Γ hΓ))
      * (sub_pull PB ρ (sinterp M φ Γ hΓ) ≤ sinterp M (sfsubst j b φ) Δ hΔ).
  Proof.
    revert sb Γ Δ ρ hb a ab hΓ hΔ.
    induction φ as [X s t | Rl ts | | φ IHφ ψ IHψ | X i φ IH];
      intros sb Γ Δ ρ hb a ab hΓ hΔ.
    - cbn. assert (p : pbpair tz PB (sinterp_term M Δ (stsubst j b s) (fun x hx => hΔ x (inl hx)))
                    (sinterp_term M Δ (stsubst j b t) (fun x hx => hΔ x (inr hx)))
                  = cat_comp ρ (pbpair tz PB (sinterp_term M Γ s (fun x hx => hΓ x (inl hx)))
                                  (sinterp_term M Γ t (fun x hx => hΓ x (inr hx))))).
      { refine (_ @ (pbpair_comp tz PB ρ _ _)^).
        exact (ap011 (pbpair tz PB)
                 (sinterp_term_subst j b _ _ ρ hb s (fun x hx => a x (inl (fst hx), snd hx))
                    (fun hy => ab (inl hy)) _ _)
                 (sinterp_term_subst j b _ _ ρ hb t (fun x hx => a x (inr (fst hx), snd hx))
                    (fun hy => ab (inr hy)) _ _)). }
      exact (sub_le_trans (sub_pull_path PB p _) (fst (sub_pull_comp PB _ _ _)),
             sub_le_trans (snd (sub_pull_comp PB _ _ _)) (sub_pull_path PB p^ _)).
    - cbn. assert (p : famtup tz PB _ (fun k => sinterp_term M Δ (stsubst j b (ts k))
                                                 (fun x hx => hΔ x (k; hx)))
                  = cat_comp ρ (famtup tz PB (fun k => Xs (ss_rel_dom Rl k))
                                  (fun k => sinterp_term M Γ (ts k) (fun x hx => hΓ x (k; hx))))).
      { refine (_ @ (famtup_comp tz PB ρ _ _)^). apply famtup_ext. intro k.
        exact (sinterp_term_subst j b _ _ ρ hb (ts k) (fun x hx => a x ((k; fst hx), snd hx))
                 (fun hy => ab (k; hy)) _ _). }
      exact (sub_le_trans (sub_pull_path PB p _) (fst (sub_pull_comp PB _ _ _)),
             sub_le_trans (snd (sub_pull_comp PB _ _ _)) (sub_pull_path PB p^ _)).
    - exact (sub_pull_top PB _, sub_le_top _).
    - destruct sb as [sφ sψ]. cbn.
      pose (e1 := IHφ sφ Γ Δ ρ hb (fun x hx => a x (inl (fst hx), snd hx)) (fun hy => ab (inl hy))
                    (fun x hx => hΓ x (inl hx)) (fun x hx => hΔ x (inl hx))).
      pose (e2 := IHψ sψ Γ Δ ρ hb (fun x hx => a x (inr (fst hx), snd hx)) (fun hy => ab (inr hy))
                    (fun x hx => hΓ x (inr hx)) (fun x hx => hΔ x (inr hx))).
      exact (sub_le_trans (sub_meet_mono PB (fst e1) (fst e2)) (snd (sub_pull_meet PB _ _ _)),
             sub_le_trans (fst (sub_pull_meet PB _ _ _)) (sub_meet_mono PB (snd e1) (snd e2))).
    - revert hΔ. cbn [sfsubst]. destruct (dec_svar (X, i) (Y, j)) as [e | ne]; intro hΔ.
      + (* [y] is bound: nothing is substituted. *)
        apply sinterp_rename. intros x hx hx' hx''. apply a. refine (hx, _).
        intro e'. exact (snd hx (e @ e')).
      + destruct sb as [e | [nb sφ]]; [destruct (ne e) |].
        pose (hb' := (fun x hx => inr (hb x hx)) : forall x, tfree b x -> InList x ((X, i) :: Δ)).
        assert (a' : Agree M ((X, i) :: Γ) ((X, i) :: Δ) (fext tz PB (Xs X) ρ)
                       (fun x => prod (ffree φ x) ((Y, j) <> x))).
        { refine (sagree_ext M Γ Δ ρ X i (fun x => prod (ffree φ x) ((Y, j) <> x)) _).
          intros x [[hx n'] n] hx' hx''. exact (a x ((hx, n), n') hx' hx''). }
        assert (ab' : ffree φ (Y, j) -> forall hΓ',
                   cat_comp (fext tz PB (Xs X) ρ) (ctx_proj M ((X, i) :: Γ) (Y, j) hΓ')
                   = sinterp_term M ((X, i) :: Δ) b hb').
        { intros hy hΓ'.
          rewrite (ctx_proj_tail M Γ (X, i) (Y, j) ne hΓ' (inlist_tail ne hΓ')).
          refine (assoc (fext tz PB (Xs X) ρ) _ _
                  @ ap (fun w => cat_comp w (ctx_proj M Γ (Y, j) _)) (fext_pr1 tz PB _ _)
                  @ assoc' _ _ _ @ _).
          refine (ap (cat_comp _) (ab (hy, ne) _) @ _).
          refine (sinterp_term_rename M Δ ((X, i) :: Δ) (pbpr1 tz PB) b _ _ _).
          intros x hx hx' hx''.
          assert (n : (X, i) <> x) by (intro e; destruct e; exact (nb hy hx)).
          exact (ctx_proj_tail M Δ _ x n _ hx')^. }
        pose (e := IH sφ ((X, i) :: Γ) ((X, i) :: Δ) (fext tz PB (Xs X) ρ) hb' a' ab'
                      (fvin_ex hΓ) (fvin_ex hΔ)).
        pose (bc := fext_beck_chevalley tz PB IM (Xs X) (reg_stable R) ρ
                      (sinterp M φ ((X, i) :: Γ) (fvin_ex hΓ))).
        cbn. exact (sub_le_trans (sub_exists_mono IM _ (fst e)) (snd bc),
                    sub_le_trans (fst bc) (sub_exists_mono IM _ (snd e))).
  Qed.

  (** The arrow from the context [F] with [y] removed to [F], reading
      [y] as [b]. *)
  Definition ctx_subst_mor {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y) (F : SortedCtx Sg)
    (hb : forall x, tfree b x -> InList x (ctx_remove (Y, j) F))
    : hom (ctx_ob M (ctx_remove (Y, j) F)) (ctx_ob M F)
    := ctx_tuple M F (fun x h => match dec_svar (Y, j) x with
                                | inl p => transport (fun v => hom _ (Xs (fst v))) p
                                             (sinterp_term M _ b hb)
                                | inr n => ctx_proj M _ x (inlist_ctx_remove (Y, j) x F h n)
                                end).

  Lemma ctx_subst_mor_proj {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y) (F : SortedCtx Sg)
    (hb : forall x, tfree b x -> InList x (ctx_remove (Y, j) F)) (x : SVar Sg) (h : InList x F)
    : cat_comp (ctx_subst_mor j b F hb) (ctx_proj M F x h)
      = match dec_svar (Y, j) x with
        | inl p => transport (fun v => hom _ (Xs (fst v))) p (sinterp_term M _ b hb)
        | inr n => ctx_proj M _ x (inlist_ctx_remove (Y, j) x F h n)
        end.
  Proof.
    apply ctx_tuple_proj. intros x' h1 h2. destruct (dec_svar (Y, j) x').
    - reflexivity.
    - exact (ctx_proj_irr M _ _ _ _).
  Qed.

  (** Rule 1.4's form of Lemma 3.4. *)
  Corollary sinterp_subst_remove {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y) (φ : sform Sg)
    (sb : Substitutable j b φ) (F : SortedCtx Sg)
    (hb : forall x, tfree b x -> InList x (ctx_remove (Y, j) F)) hF hΔ
    : (sinterp M (sfsubst j b φ) (ctx_remove (Y, j) F) hΔ
         ≤ sub_pull PB (ctx_subst_mor j b F hb) (sinterp M φ F hF))
      * (sub_pull PB (ctx_subst_mor j b F hb) (sinterp M φ F hF)
         ≤ sinterp M (sfsubst j b φ) (ctx_remove (Y, j) F) hΔ).
  Proof.
    apply (sinterp_subst j b φ sb F _ _ hb).
    - intros x [_ n] h h'. refine (ctx_subst_mor_proj j b F hb x h @ _).
      destruct (dec_svar (Y, j) x) as [p | n'].
      + destruct (n p).
      + exact (ctx_proj_irr M _ _ _ _).
    - intros _ h. refine (ctx_subst_mor_proj j b F hb _ h @ _).
      destruct (dec_svar (Y, j) (Y, j)) as [p | n].
      + assert (e : p = idpath) by apply (@path_ishprop _ (@hset_decpaths _ dec_svar _ _)).
        rewrite e. reflexivity.
      + destruct (n idpath).
  Qed.

End Substitution.

Example agree_unfold `{Funext} {C : PreCategory} {R : IsRegular C} {Sg : SortedSig}
  (M : SortedStructure R Sg) (Γ Δ : SortedCtx Sg) (ρ : hom (ctx_ob M Δ) (ctx_ob M Γ))
  (P : SVar Sg -> Type)
  : Agree M Γ Δ ρ P
    = forall x, P x -> forall hΓ hΔ, cat_comp ρ (ctx_proj M Γ x hΓ) = ctx_proj M Δ x hΔ := idpath.

Example ctx_subst_mor_nil `{Funext} {C : PreCategory} {R : IsRegular C} {Sg : SortedSig}
  (M : SortedStructure R Sg) {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y)
  (hb : forall x, tfree b x -> InList x nil)
  : ctx_subst_mor M j b nil hb = term_mor (reg_isterminal R) (reg_terminal R) := idpath.
