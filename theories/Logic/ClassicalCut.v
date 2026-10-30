(** Cut is admissible in the classical sequent calculus G3 of
    [Logic/ClassicalG3]: [Γ ⇒ A, Δ] and [A, Γ ⇒ Δ] give [Γ ⇒ Δ]. The
    method is that of [Logic/CutAdmissible]: induction on the cut
    formula's shape, then on the derivation with the cut formula on the
    right, then on the one with it on the left, with inclusions of
    lists in the statements in place of derivation heights. Since the
    cut formula persists on the right, a right rule with it principal
    first has the cut removed from its own premises by the middle
    induction; those premises ([crdata]) are what the inner induction
    carries to the principal left rule.

    Original, adapting the cut of [Logic/CutAdmissible] (after
    Pfenning, "Lecture notes on cut elimination", 15-317 Constructive
    Logic, Lecture 10 (Carnegie Mellon, 5 October 2017), Theorem 1,
    p. L10.2) to the multiple succedents of Lecture 9, section 5
    (p. L9.10). Those notes state no cut for the classical calculus;
    the statement and proof are this file's.

    Contents:
    1. The premises of a right rule
    2. Cut

    Layer: Logic.
    Dependencies: Logic Syntax, ContextIncl, NaturalDeduction,
    G3Structural, CutAdmissible, ClassicalG3; TypeTheory Binding,
    Substitution; Hierarchy FinSets, List, ListLength; HoTT Basics,
    Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax ContextIncl NaturalDeduction G3Structural CutAdmissible
  ClassicalG3.

Local Open Scope list_scope.

(** * 1. The premises of a right rule *)

Section RightData.

  Context {Sg : FolSig}.

  (** What a derivation of [Γ ⇒ A, Δ] ending in a right rule on [A] has
      above it, with [A] cut away from its premises; [⊥] and atoms have
      no right rule. *)
  Definition crdata {n : nat} (Γ Δ : list (form Sg n)) (A : form Sg n) : Type
    := match A in form _ k return list (form Sg k) -> list (form Sg k) -> Type with
       | @fbot _ _ => fun _ _ => Empty
       | @fatom _ _ _ _ => fun _ _ => Empty
       | @fimp _ _ φ ψ => fun Γ Δ => g3c (φ :: Γ) (ψ :: Δ)
       | @fand _ _ φ ψ => fun Γ Δ => g3c Γ (φ :: Δ) * g3c Γ (ψ :: Δ)
       | @forr _ _ φ ψ => fun Γ Δ => g3c Γ (φ :: Δ) + g3c Γ (ψ :: Δ)
       | @fall _ _ φ => fun Γ Δ => g3c (ctx_shift Γ) (φ :: ctx_shift Δ)
       | @fex _ k φ => fun Γ Δ => {t : term Sg k & g3c Γ (finst φ t :: Δ)}
       end Γ Δ.

  Lemma crdata_weaken {n : nat} (A : form Sg n) {Γ Δ Γ' Δ' : list (form Sg n)}
    (h : ctx_incl Γ Γ') (h' : ctx_incl Δ Δ') (r : crdata Γ Δ A) : crdata Γ' Δ' A.
  Proof.
    revert Γ Δ Γ' Δ' h h' r.
    destruct A as [n | n P ts | n φ ψ | n φ ψ | n φ ψ | n φ | n φ]; cbn;
      intros Γ Δ Γ' Δ' h h' r.
    - destruct r.
    - destruct r.
    - exact (g3c_weaken r _ _ (ctx_incl_cons φ h) (ctx_incl_cons ψ h')).
    - exact (g3c_weaken (fst r) _ _ h (ctx_incl_cons φ h'),
             g3c_weaken (snd r) _ _ h (ctx_incl_cons ψ h')).
    - destruct r as [r | r].
      + exact (inl (g3c_weaken r _ _ h (ctx_incl_cons φ h'))).
      + exact (inr (g3c_weaken r _ _ h (ctx_incl_cons ψ h'))).
    - exact (g3c_weaken r _ _ (ctx_incl_shift h) (ctx_incl_cons φ (ctx_incl_shift h'))).
    - exact (r.1; g3c_weaken r.2 _ _ h (ctx_incl_cons _ h')).
  Defined. (* data: the weakened premises are the result *)

  Context `{Funext}.

  Lemma crdata_subst {n : nat} (A : form Sg n) {Γ Δ : list (form Sg n)} {n' : nat}
    (σ : Fin n -> term Sg n') (r : crdata Γ Δ A)
    : crdata (ctx_subst Γ σ) (ctx_subst Δ σ) (fsubst A σ).
  Proof.
    revert Γ Δ n' σ r.
    destruct A as [n | n P ts | n φ ψ | n φ ψ | n φ ψ | n φ | n φ]; cbn; intros Γ Δ n' σ r.
    - destruct r.
    - destruct r.
    - exact (g3c_subst r σ).
    - exact (g3c_subst (fst r) σ, g3c_subst (snd r) σ).
    - destruct r as [r | r].
      + exact (inl (g3c_subst r σ)).
      + exact (inr (g3c_subst r σ)).
    - refine (transport (fun Θ => g3c Θ _) (ctx_shift_fsubst Γ σ) _).
      exact (transport (fun Θ => g3c _ (_ :: Θ)) (ctx_shift_fsubst Δ σ) (g3c_subst r _)).
    - exact (subst r.1 σ; transport (fun ψ => g3c _ (ψ :: _)) (fsubst_finst φ r.1 σ)
                            (g3c_subst r.2 σ)).
  Defined. (* data: the substituted premises are the result *)

End RightData.

Example crdata_fand {Sg : FolSig} {n : nat} (Γ Δ : list (form Sg n)) (φ ψ : form Sg n)
  : crdata Γ Δ (fand φ ψ) = (g3c Γ (φ :: Δ) * g3c Γ (ψ :: Δ))%type
  := idpath.

(** * 2. Cut *)

Section Cut.

  Context `{Funext} {Sg : FolSig}.

  (** Cut at [A]: [Γ ⇒ A, Δ] and [A, Γ ⇒ Δ] give [Γ ⇒ Δ]. *)
  Definition CutAtC {n : nat} (A : form Sg n) : Type
    := forall Γ Δ, g3c Γ (A :: Δ) -> g3c (A :: Γ) Δ -> g3c Γ Δ.

  (** The induction hypothesis on the cut formula. *)
  Let CutBelowC (s : FormShape) : Type
    := forall t, shape_sub t s -> forall n (φ : form Sg n), form_shape φ = t -> CutAtC φ.

  (** The inner induction, on the derivation with the cut formula on the
      left, where the other one ended in a right rule with premises
      [r]. *)
  Lemma cut_right_c (s : FormShape) (IHs : CutBelowC s)
    {n : nat} {Γe Δe : list (form Sg n)} (e : g3c Γe Δe)
    : forall Γ Δ A, form_shape A = s -> ctx_incl Γe (A :: Γ) -> ctx_incl Δe Δ
      -> crdata Γ Δ A -> g3c Γ Δ.
  Proof.
    induction e as [n Γe Δe P ts i j | n Γe Δe i
                   | n Γe Δe φ ψ k e1 IH1 e2 IH2 | n Γe Δe φ ψ i e IH
                   | n Γe Δe φ ψ k e IH | n Γe Δe φ ψ k e IH | n Γe Δe φ ψ i e1 IH1 e2 IH2
                   | n Γe Δe φ ψ k e IH | n Γe Δe φ ψ i e1 IH1 e2 IH2
                   | n Γe Δe φ k e IH | n Γe Δe φ t i e IH
                   | n Γe Δe φ t k e IH | n Γe Δe φ i e IH];
      intros Γ Δ A hs hΓ hΔ r.
    - destruct (hΓ _ i) as [p | i'].
      + destruct p^. destruct r.
      + exact (g3c_ax P ts i' (hΔ _ j)).
    - destruct (hΓ _ i) as [p | i'].
      + destruct p^. destruct r.
      + exact (g3c_botL i').
    - refine (g3c_andR (hΔ _ k) _ _).
      + exact (IH1 Γ _ A hs hΓ (ctx_incl_cons φ hΔ)
                 (crdata_weaken A (ctx_incl_refl Γ) (ctx_incl_tl φ Δ) r)).
      + exact (IH2 Γ _ A hs hΓ (ctx_incl_cons ψ hΔ)
                 (crdata_weaken A (ctx_incl_refl Γ) (ctx_incl_tl ψ Δ) r)).
    - pose (e' := IH (φ :: ψ :: Γ) Δ A hs (ctx_incl_under φ (ctx_incl_under ψ hΓ)) hΔ
                    (crdata_weaken A (ctx_incl_trans (ctx_incl_tl ψ Γ) (ctx_incl_tl φ _))
                       (ctx_incl_refl Δ) r)).
      destruct (hΓ _ i) as [p | i'].
      + destruct p^. destruct hs. destruct r as [r1 r2].
        refine (IHs _ (inl idpath) _ φ idpath _ _ r1 _).
        refine (IHs _ (inr idpath) _ ψ idpath _ _
                  (g3c_weaken r2 _ _ (ctx_incl_tl φ Γ) (ctx_incl_refl _)) _).
        exact (g3c_weaken e' _ _ (ctx_incl_swap φ ψ Γ) (ctx_incl_refl Δ)).
      + exact (g3c_andL i' e').
    - exact (g3c_orR1 (hΔ _ k) (IH Γ _ A hs hΓ (ctx_incl_cons φ hΔ)
                                 (crdata_weaken A (ctx_incl_refl Γ) (ctx_incl_tl φ Δ) r))).
    - exact (g3c_orR2 (hΔ _ k) (IH Γ _ A hs hΓ (ctx_incl_cons ψ hΔ)
                                 (crdata_weaken A (ctx_incl_refl Γ) (ctx_incl_tl ψ Δ) r))).
    - pose (e1' := IH1 (φ :: Γ) Δ A hs (ctx_incl_under φ hΓ) hΔ
                     (crdata_weaken A (ctx_incl_tl φ Γ) (ctx_incl_refl Δ) r)).
      pose (e2' := IH2 (ψ :: Γ) Δ A hs (ctx_incl_under ψ hΓ) hΔ
                     (crdata_weaken A (ctx_incl_tl ψ Γ) (ctx_incl_refl Δ) r)).
      destruct (hΓ _ i) as [p | i'].
      + destruct p^. destruct hs. destruct r as [r | r].
        * exact (IHs _ (inl idpath) _ φ idpath _ _ r e1').
        * exact (IHs _ (inr idpath) _ ψ idpath _ _ r e2').
      + exact (g3c_orL i' e1' e2').
    - exact (g3c_impR (hΔ _ k) (IH (φ :: Γ) (ψ :: Δ) A hs (ctx_incl_under φ hΓ)
                                 (ctx_incl_cons ψ hΔ)
                                 (crdata_weaken A (ctx_incl_tl φ Γ) (ctx_incl_tl ψ Δ) r))).
    - pose (e1' := IH1 Γ (φ :: Δ) A hs hΓ (ctx_incl_cons φ hΔ)
                     (crdata_weaken A (ctx_incl_refl Γ) (ctx_incl_tl φ Δ) r)).
      pose (e2' := IH2 (ψ :: Γ) Δ A hs (ctx_incl_under ψ hΓ) hΔ
                     (crdata_weaken A (ctx_incl_tl ψ Γ) (ctx_incl_refl Δ) r)).
      destruct (hΓ _ i) as [p | i'].
      + destruct p^. destruct hs.
        refine (IHs _ (inr idpath) _ ψ idpath _ _ _ e2').
        refine (IHs _ (inl idpath) _ φ idpath _ _ _ r).
        exact (g3c_weaken e1' _ _ (ctx_incl_refl Γ) (ctx_incl_cons φ (ctx_incl_tl ψ Δ))).
      + exact (g3c_impL i' e1' e2').
    - refine (g3c_allR (hΔ _ k) _).
      exact (IH (ctx_shift Γ) (φ :: ctx_shift Δ) (fshift A) (shape_fsubst A _ @ hs)
               (ctx_incl_shift hΓ) (ctx_incl_cons φ (ctx_incl_shift hΔ))
               (crdata_weaken (fshift A) (ctx_incl_refl _) (ctx_incl_tl φ _)
                  (crdata_subst A _ r))).
    - pose (e' := IH (finst φ t :: Γ) Δ A hs (ctx_incl_under _ hΓ) hΔ
                    (crdata_weaken A (ctx_incl_tl _ Γ) (ctx_incl_refl Δ) r)).
      destruct (hΓ _ i) as [p | i'].
      + destruct p^. destruct hs.
        exact (IHs _ idpath _ (finst φ t) (shape_fsubst φ _) _ _ (g3c_inst_r t r) e').
      + exact (g3c_allL t i' e').
    - exact (g3c_exR t (hΔ _ k) (IH Γ _ A hs hΓ (ctx_incl_cons _ hΔ)
                                  (crdata_weaken A (ctx_incl_refl Γ) (ctx_incl_tl _ Δ) r))).
    - pose (e' := IH (φ :: ctx_shift Γ) (ctx_shift Δ) (fshift A) (shape_fsubst A _ @ hs)
                    (ctx_incl_under φ (ctx_incl_shift hΓ)) (ctx_incl_shift hΔ)
                    (crdata_weaken (fshift A) (ctx_incl_tl φ _) (ctx_incl_refl _)
                       (crdata_subst A _ r))).
      destruct (hΓ _ i) as [p | i'].
      + destruct p^. destruct hs. destruct r as [t r].
        exact (IHs _ idpath _ (finst φ t) (shape_fsubst φ _) _ _ r (g3c_inst_l t e')).
      + exact (g3c_exL i' e').
  Defined. (* data: the derivation of [Γ ⇒ Δ] is the result *)

  (** The middle induction, on the derivation with the cut formula on
      the right. *)
  Lemma cut_left_c (s : FormShape) (IHs : CutBelowC s)
    {n : nat} {Γd Δd : list (form Sg n)} (d : g3c Γd Δd)
    : forall A Γ Δ, form_shape A = s -> ctx_incl Γd Γ -> ctx_incl Δd (A :: Δ)
      -> g3c (A :: Γ) Δ -> g3c Γ Δ.
  Proof.
    induction d as [n Γd Δd P ts i j | n Γd Δd i
                   | n Γd Δd φ ψ k d1 IH1 d2 IH2 | n Γd Δd φ ψ i d IH
                   | n Γd Δd φ ψ k d IH | n Γd Δd φ ψ k d IH | n Γd Δd φ ψ i d1 IH1 d2 IH2
                   | n Γd Δd φ ψ k d IH | n Γd Δd φ ψ i d1 IH1 d2 IH2
                   | n Γd Δd φ k d IH | n Γd Δd φ t i d IH
                   | n Γd Δd φ t k d IH | n Γd Δd φ i d IH];
      intros A Γ Δ hs hΓ hΔ e.
    - destruct (hΔ _ j) as [p | j'].
      + destruct p^.
        exact (g3c_weaken e _ _ (ctx_incl_absorb (hΓ _ i)) (ctx_incl_refl Δ)).
      + exact (g3c_ax P ts (hΓ _ i) j').
    - exact (g3c_botL (hΓ _ i)).
    - pose (d1' := IH1 A Γ (φ :: Δ) hs hΓ (ctx_incl_under φ hΔ)
                     (g3c_weaken e _ _ (ctx_incl_refl _) (ctx_incl_tl φ Δ))).
      pose (d2' := IH2 A Γ (ψ :: Δ) hs hΓ (ctx_incl_under ψ hΔ)
                     (g3c_weaken e _ _ (ctx_incl_refl _) (ctx_incl_tl ψ Δ))).
      destruct (hΔ _ k) as [p | k'].
      + destruct p^.
        exact (cut_right_c s IHs e Γ Δ _ hs (ctx_incl_refl _) (ctx_incl_refl Δ) (d1', d2')).
      + exact (g3c_andR k' d1' d2').
    - refine (g3c_andL (hΓ _ i) (IH A _ Δ hs (ctx_incl_cons φ (ctx_incl_cons ψ hΓ)) hΔ _)).
      refine (g3c_weaken e _ _ _ (ctx_incl_refl Δ)).
      exact (ctx_incl_cons A (ctx_incl_trans (ctx_incl_tl ψ Γ) (ctx_incl_tl φ _))).
    - pose (d' := IH A Γ (φ :: Δ) hs hΓ (ctx_incl_under φ hΔ)
                    (g3c_weaken e _ _ (ctx_incl_refl _) (ctx_incl_tl φ Δ))).
      destruct (hΔ _ k) as [p | k'].
      + destruct p^.
        exact (cut_right_c s IHs e Γ Δ _ hs (ctx_incl_refl _) (ctx_incl_refl Δ) (inl d')).
      + exact (g3c_orR1 k' d').
    - pose (d' := IH A Γ (ψ :: Δ) hs hΓ (ctx_incl_under ψ hΔ)
                    (g3c_weaken e _ _ (ctx_incl_refl _) (ctx_incl_tl ψ Δ))).
      destruct (hΔ _ k) as [p | k'].
      + destruct p^.
        exact (cut_right_c s IHs e Γ Δ _ hs (ctx_incl_refl _) (ctx_incl_refl Δ) (inr d')).
      + exact (g3c_orR2 k' d').
    - refine (g3c_orL (hΓ _ i) _ _).
      + exact (IH1 A _ Δ hs (ctx_incl_cons φ hΓ) hΔ
                 (g3c_weaken e _ _ (ctx_incl_cons A (ctx_incl_tl φ Γ)) (ctx_incl_refl Δ))).
      + exact (IH2 A _ Δ hs (ctx_incl_cons ψ hΓ) hΔ
                 (g3c_weaken e _ _ (ctx_incl_cons A (ctx_incl_tl ψ Γ)) (ctx_incl_refl Δ))).
    - pose (d' := IH A (φ :: Γ) (ψ :: Δ) hs (ctx_incl_cons φ hΓ) (ctx_incl_under ψ hΔ)
                    (g3c_weaken e _ _ (ctx_incl_cons A (ctx_incl_tl φ Γ)) (ctx_incl_tl ψ Δ))).
      destruct (hΔ _ k) as [p | k'].
      + destruct p^.
        exact (cut_right_c s IHs e Γ Δ _ hs (ctx_incl_refl _) (ctx_incl_refl Δ) d').
      + exact (g3c_impR k' d').
    - refine (g3c_impL (hΓ _ i) _ _).
      + exact (IH1 A Γ (φ :: Δ) hs hΓ (ctx_incl_under φ hΔ)
                 (g3c_weaken e _ _ (ctx_incl_refl _) (ctx_incl_tl φ Δ))).
      + exact (IH2 A _ Δ hs (ctx_incl_cons ψ hΓ) hΔ
                 (g3c_weaken e _ _ (ctx_incl_cons A (ctx_incl_tl ψ Γ)) (ctx_incl_refl Δ))).
    - pose (d' := IH (fshift A) (ctx_shift Γ) (φ :: ctx_shift Δ) (shape_fsubst A _ @ hs)
                    (ctx_incl_shift hΓ) (ctx_incl_under φ (ctx_incl_shift hΔ))
                    (g3c_weaken (g3c_shift e) _ _ (ctx_incl_refl _) (ctx_incl_tl φ _))).
      destruct (hΔ _ k) as [p | k'].
      + destruct p^.
        exact (cut_right_c s IHs e Γ Δ _ hs (ctx_incl_refl _) (ctx_incl_refl Δ) d').
      + exact (g3c_allR k' d').
    - refine (g3c_allL t (hΓ _ i) _).
      exact (IH A _ Δ hs (ctx_incl_cons _ hΓ) hΔ
               (g3c_weaken e _ _ (ctx_incl_cons A (ctx_incl_tl _ Γ)) (ctx_incl_refl Δ))).
    - pose (d' := IH A Γ (finst φ t :: Δ) hs hΓ (ctx_incl_under _ hΔ)
                    (g3c_weaken e _ _ (ctx_incl_refl _) (ctx_incl_tl _ Δ))).
      destruct (hΔ _ k) as [p | k'].
      + destruct p^.
        exact (cut_right_c s IHs e Γ Δ (fex φ) hs (ctx_incl_refl _) (ctx_incl_refl Δ) (t; d')).
      + exact (g3c_exR t k' d').
    - refine (g3c_exL (hΓ _ i) _).
      exact (IH (fshift A) (φ :: ctx_shift Γ) (ctx_shift Δ) (shape_fsubst A _ @ hs)
               (ctx_incl_cons φ (ctx_incl_shift hΓ)) (ctx_incl_shift hΔ)
               (g3c_weaken (g3c_shift e) _ _ (ctx_incl_cons _ (ctx_incl_tl φ _))
                  (ctx_incl_refl _))).
  Defined. (* data: the derivation of [Γ ⇒ Δ] is the result *)

  Theorem g3c_cut_shape (s : FormShape)
    : forall n (A : form Sg n), form_shape A = s -> CutAtC A.
  Proof.
    induction s as [| | a IHa b IHb | a IHa b IHb | a IHa b IHb | a IHa | a IHa];
      intros n A hs Γ Δ d e;
      refine (cut_left_c _ _ d A Γ Δ hs (ctx_incl_refl Γ) (ctx_incl_refl _) e);
      intros t ht; cbn in ht.
    1, 2: destruct ht.
    1, 2, 3: destruct ht as [p | p]; destruct p; assumption.
    1, 2: destruct ht; assumption.
  Defined. (* data: the derivation of [Γ ⇒ Δ] is the result *)

  (** Cut is admissible in classical G3. *)
  Theorem g3c_cut {n : nat} {Γ Δ : list (form Sg n)} {φ : form Sg n}
    (d : g3c Γ (φ :: Δ)) (e : g3c (φ :: Γ) Δ) : g3c Γ Δ.
  Proof.
    exact (g3c_cut_shape _ n φ idpath Γ Δ d e).
  Defined. (* data: the derivation of [Γ ⇒ Δ] is the result *)

End Cut.
