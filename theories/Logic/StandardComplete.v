(** Completeness of cut-free intuitionistic G3 for standard Kripke
    models from stability of provability, in the fragment of [⊥], atoms,
    [→], [∧] and [∀]. In the standard universal model of
    [Logic/StandardModel], forcing [φ] under [σ] gives
    [¬¬]-derivability of [φ[σ]] (reify), and [φ] is forced when adding
    [φ[σ]] to a later consistent context derives nothing new up to
    [¬¬] (reflect). The [→] and [∀] cases of reify move to the context
    with the hypothesis or the new variable added; it is consistent,
    since a derivation of [⊥] there would derive the goal whose
    derivability is being refuted. Forcing is then equivalent to
    [¬¬]-derivability, a sequent valid in every standard model is
    [¬¬]-derivable, and it is derivable where derivability is stable.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Lemma 52, Corollary 53 and Fact 54
    (pp. 19-20), there with LJT's focused sequents; here in G3, as in
    [Logic/KripkeComplete]. The paper splits on the consistency of the
    extended context under the negated goal; here consistency follows
    from the negated goal without a split.

    Contents:
    1. Reify and reflect
    2. Forcing is double-negated derivability
    3. Completeness

    Layer: Logic.
    Dependencies: Logic Syntax, ContextIncl, Fragments,
    NaturalDeduction, SequentG3, G3Structural, CutAdmissible,
    KripkeModel, KripkeSound, UniversalModel, KripkeComplete,
    StandardModel; TypeTheory Binding, Substitution; Hierarchy
    Operations, Notations, Orders, FinSets, List, ListLength; HoTT
    Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax ContextIncl Fragments NaturalDeduction SequentG3
  G3Structural CutAdmissible KripkeModel KripkeSound UniversalModel KripkeComplete StandardModel.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section StandardComplete.

  Context `{Funext} {Sg : FolSig}.

  (** * 1. Reify and reflect *)

  Definition CReifyReflect {m : nat} (φ : form Sg m) : Type
    := forall (w : cworld Sg) (σ : Fin m -> term Sg w.1.1),
         (kforce cmodel φ w σ -> ~ ~ merely (g3i w.1.2 (fsubst φ σ)))
         * (CUsable φ w σ -> kforce cmodel φ w σ).

  Lemma creify_reflect_atom {m : nat} (P : fol_pred Sg)
    (ts : Fin (fol_pred_arity P) -> term Sg m)
    : CReifyReflect (fatom P ts).
  Proof.
    intros w σ.
    pose (e := ap (fatom P) (path_forall _ _ (fun i => keval_cmodel (w := w) (ts i) σ))).
    split.
    - intros a k. apply a. intro d. exact (k (Trunc_functor (-1) (transport (g3i w.1.2) e) d)).
    - intros u k. apply (cusable_self u _ (g3_ax _ _ (inlist_here _ _))). intro d.
      exact (k (Trunc_functor (-1) (transport (g3i w.1.2) e^) d)).
  Qed.

  Lemma creify_reflect_imp {m : nat} {φ ψ : form Sg m} (IHφ : CReifyReflect φ)
    (IHψ : CReifyReflect ψ) : CReifyReflect (fimp φ ψ).
  Proof.
    intros w σ. split.
    - intros f k.
      assert (c : Consistent (w.1.1; fsubst φ σ :: w.1.2)).
      { intro d. exact (k (tr (g3_impR (g3i_cut d (g3_botL (inlist_here _ _)))))). }
      pose (v := ((w.1.1; fsubst φ σ :: w.1.2); c) : cworld Sg).
      assert (h : w ≤ v).
      { exists (leq_refl w.1.1).
        exact (tr (ctx_incl_trans (ctx_incl_lift_refl _ w.1.2) (ctx_incl_tl _ _))). }
      pose (e := fun x => tlift_refl h.1 (σ x)).
      refine (fst (IHψ v _) (f v h (snd (IHφ v _) (usable_cusable (usable_in (tr _))))) _).
      + exact (transport (fun χ => InList χ v.1.2) (fsubst_ext φ _ _ e)^ (inlist_here _ _)).
      + intro d. apply k.
        refine (Trunc_functor (-1) (fun d => g3_impR (transport (g3i v.1.2) _ d)) d).
        exact (fsubst_ext ψ _ _ e).
    - intros u v h a. apply (snd (IHψ v _)). intros z g χ d k.
      apply (fst (IHφ z _) (kforce_mono cmodel φ v z g _ a)). intro b. strip_truncations.
      refine (cusable_mono u v h z g χ _ k).
      refine (g3_impL (inlist_here _ _) (g3i_weaken b _ (ctx_incl_tl _ _)) _).
      exact (g3i_weaken d _ (ctx_incl_cons _ (ctx_incl_tl _ _))).
  Qed.

  Lemma creify_reflect_and {m : nat} {φ ψ : form Sg m} (IHφ : CReifyReflect φ)
    (IHψ : CReifyReflect ψ) : CReifyReflect (fand φ ψ).
  Proof.
    intros w σ. split.
    - intros [a b] k. apply (fst (IHφ w σ) a). intro d1. apply (fst (IHψ w σ) b). intro d2.
      strip_truncations. exact (k (tr (g3_andR d1 d2))).
    - intro u. exact (snd (IHφ w σ) (cusable_and_l u), snd (IHψ w σ) (cusable_and_r u)).
  Qed.

  Lemma creify_reflect_all {m : nat} {φ : form Sg (S m)} (IH : CReifyReflect φ)
    : CReifyReflect (fall φ).
  Proof.
    intros w σ. split.
    - intros f k.
      assert (c : Consistent (S w.1.1; ctx_shift w.1.2)).
      { intro d. exact (k (tr (g3_allR (g3i_cut d (g3_botL (inlist_here _ _)))))). }
      pose (v := ((S w.1.1; ctx_shift w.1.2); c) : cworld Sg).
      pose (h := exist (fun p : leq w.1.1 v.1.1 => merely (ctx_incl (ctx_lift p w.1.2) v.1.2))
                   (leq_succ_r (leq_refl w.1.1)) (tr (ctx_incl_refl _)) : w ≤ v).
      refine (fst (IH v _) (f v h (tvar var0)) _).
      intro d. apply k.
      refine (Trunc_functor (-1) (fun d => g3_allR (transport (g3i v.1.2) _ d)) d).
      apply fsubst_ext. intros [y | []].
      + exact (rename_as_subst (σ y) fin_incl)^.
      + reflexivity.
    - intros u v h d. apply (snd (IH v _)). intros z g χ e.
      apply (cusable_mono u v h z g χ).
      refine (g3_allL (tlift g.1 d) (inlist_here _ _) _).
      refine (g3i_weaken (transport (fun ψ => g3i (ψ :: z.1.2) χ) _ e) _ _).
      + refine (_ @ (finst_lift_sub φ _ _)^).
        apply fsubst_ext. intros [y | []]; reflexivity.
      + exact (ctx_incl_cons _ (ctx_incl_tl _ _)).
  Qed.

  Theorem cmodel_reify_reflect {m : nat} (φ : form Sg m) (hφ : neg_fragment φ)
    : CReifyReflect φ.
  Proof.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH].
    - intros w σ. split.
      + intro e. exact (Empty_rec e).
      + intro u. exact (cusable_self u fbot (g3_botL (inlist_here _ _))
                          (fun d => Trunc_rec w.2 d)).
    - exact (creify_reflect_atom P ts).
    - exact (creify_reflect_imp (IHφ (fst hφ)) (IHψ (snd hφ))).
    - exact (creify_reflect_and (IHφ (fst hφ)) (IHψ (snd hφ))).
    - exact (Empty_rec hφ).
    - exact (creify_reflect_all (IH hφ)).
    - exact (Empty_rec hφ).
  Qed.

  (** * 2. Forcing is double-negated derivability *)

  Corollary cmodel_force_iff {m : nat} (φ : form Sg m) (hφ : neg_fragment φ) (w : cworld Sg)
    (σ : Fin m -> term Sg w.1.1)
    : kforce cmodel φ w σ <-> ~ ~ merely (g3i w.1.2 (fsubst φ σ)).
  Proof.
    split.
    - exact (fst (cmodel_reify_reflect φ hφ w σ)).
    - intro a. apply (snd (cmodel_reify_reflect φ hφ w σ)). intros v h χ d k.
      apply a. intro b. strip_truncations.
      pose proof (g3i_uworld h b) as b'. strip_truncations.
      apply k, tr. refine (g3i_cut (transport (g3i v.1.2) _ b') d).
      exact (fsubst_fsubst φ σ _).
  Qed.

  (** * 3. Completeness *)

  (** Forced in every standard model wherever the context is. *)
  Definition SValid {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) : Type
    := forall (W : Type) (leW : Le W) (K : KripkeInterp Sg W),
         IsKripkeModel Sg W K -> IsStandard K ->
         forall (w : W) (ρ : Fin n -> kdom K w), kforce_ctx K Γ w ρ -> kforce K φ w ρ.

  Example svalid_ax {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) : SValid (φ :: Γ) φ
    := fun W leW K hK hS w ρ c => c φ (inlist_here _ _).

  Lemma nd_svalid {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (d : nd intu Γ φ)
    : SValid Γ φ.
  Proof.
    intros W leW K hK hS. exact (kripke_sound K (standard_exploding K hS) d).
  Qed.

  (** Valid in every standard model gives [¬¬]-derivable, constructively. *)
  Theorem kripke_complete_standard_dneg {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
    (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ) (hv : SValid Γ φ)
    : ~ ~ merely (g3i Γ φ).
  Proof.
    intro k.
    assert (c : Consistent (n; Γ)).
    { intro d. exact (k (tr (g3i_cut d (g3_botL (inlist_here _ _))))). }
    pose (w := ((n; Γ); c) : cworld Sg).
    assert (cf : kforce_ctx cmodel Γ w tvar).
    { intros ψ i. apply (snd (cmodel_reify_reflect ψ (hΓ ψ i) w tvar)), usable_cusable, usable_in.
      exact (tr (transport (fun χ => InList χ Γ) (fsubst_var ψ)^ i)). }
    apply (fst (cmodel_reify_reflect φ hφ w tvar)
             (hv _ _ cmodel _ cmodel_standard w tvar cf)).
    intro d. exact (k (transport (fun χ => merely (g3i Γ χ)) (fsubst_var φ) d)).
  Qed.

  (** Fact 54 (1): completeness where G3 derivability is stable. *)
  Theorem kripke_complete_standard {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
    (stable : ~ ~ merely (g3i Γ φ) -> merely (g3i Γ φ))
    (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ) (hv : SValid Γ φ)
    : merely (g3i Γ φ).
  Proof.
    exact (stable (kripke_complete_standard_dneg Γ φ hΓ hφ hv)).
  Qed.

  (** Fact 54 (2): completeness of natural deduction where it is stable. *)
  Theorem kripke_complete_standard_nd {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
    (stable : ~ ~ merely (nd intu Γ φ) -> merely (nd intu Γ φ))
    (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ) (hv : SValid Γ φ)
    : merely (nd intu Γ φ).
  Proof.
    apply stable. intro k. apply (kripke_complete_standard_dneg Γ φ hΓ hφ hv). intro d.
    exact (k (Trunc_functor (-1) g3i_nd d)).
  Qed.

End StandardComplete.
