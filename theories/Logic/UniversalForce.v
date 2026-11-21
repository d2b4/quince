(** Forcing in the universal Kripke model is derivability, and the
    [⊥]-free fragment is complete for standard models. In the universal
    model of [Logic/UniversalModel], [φ] is forced at [(n; Γ)] under
    [σ] exactly when [Γ ⇒ φ[σ]] merely has a cut-free G3 derivation
    ([umodel_force_iff]): reify is one direction, and a derivation of
    [φ[σ]] makes it usable, by moving it to the later world and cutting
    it, so reflect gives the other. The model is exploding
    ([umodel_exploding]).

    The universal model forces [⊥] at the inconsistent contexts, so it
    is not standard. Reading [⊥] as empty instead ([kinterp_bot],
    [umodel_std]) gives a standard model that forces the same formulas
    without [⊥] ([kforce_bot]). So a sequent of such formulas valid in
    every standard model is forced in the universal model at
    [(n; Γ)], hence merely derivable ([kripke_complete_min]).

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Corollary 48 and Fact 49 (2) (p. 19).
    The differences: G3 for the paper's LJT, as in
    [Logic/KripkeComplete]; derivability is merely, as the universal
    model's atoms are; Corollary 48 is stated for the negative fragment
    ([⊥], atoms, [→], [∧], [∀]), and Fact 49 (2), there for the [→, ∀]
    fragment, for [min_fragment], which also has [∧]; the paper's
    "[⊥] remains uninterpreted" is read as the change of [⊥] to empty.
    Its proof of Corollary 48 uses the soundness of LJT; here the
    syntactic cut of [Logic/CutAdmissible].

    Contents:
    1. Forcing is derivability
    2. Changing the interpretation of [⊥]
    3. Completeness of the minimal fragment for standard models

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations FinSets List.
From Quince.TypeTheory Require Import Binding.
From Quince.Logic Require Import Syntax Fragments SequentG3 CutAdmissible
  KripkeModel KripkeSound UniversalModel KripkeComplete StandardComplete.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section UniversalForce.

  Context `{Funext} {Sg : FolSig}.

  (** * 1. Forcing is derivability *)

  (** Corollary 48: [Γ ⊩σ φ] iff [Γ ⇒ φ[σ]]. *)
  Corollary umodel_force_iff {m : nat} (φ : form Sg m) (hφ : neg_fragment φ) (w : uworld Sg)
    (σ : Fin m -> term Sg w.1)
    : kforce umodel φ w σ <-> merely (g3i w.2 (fsubst φ σ)).
  Proof.
    split.
    - exact (fst (umodel_reify_reflect φ hφ w σ)).
    - intro a. apply (snd (umodel_reify_reflect φ hφ w σ)). intros v h χ d.
      strip_truncations. pose proof (g3i_uworld h a) as b. strip_truncations.
      apply tr. refine (g3i_cut (transport (g3i v.2) _ b) d).
      exact (fsubst_fsubst φ σ _).
  Qed.

  (** * 2. Changing the interpretation of [⊥] *)

  Section Bot.

    Context {W : Type} `{Le W} (K : KripkeInterp Sg W) (B : W -> HProp).

    (** [K] with [⊥] read as [B]. *)
    Definition kinterp_bot : KripkeInterp Sg W
      := {| kdom := kdom K; kdom_map := fun w v h => kdom_map K h; kfunc := kfunc K;
            kpred := kpred K; kbot := B |}.

    Example kinterp_bot_kbot (w : W) : kbot kinterp_bot w = B w := idpath.

    Lemma keval_bot {w : W} {m : nat} (t : term Sg m) (ρ : Fin m -> kdom K w)
      : keval kinterp_bot t ρ = keval K t ρ.
    Proof.
      induction t as [m x | m f ts IH]; cbn.
      - reflexivity.
      - exact (ap (kfunc K w f) (path_forall _ _ (fun i => IH i ρ))).
    Qed.

    (** A formula without [⊥] is forced alike under either reading. *)
    Lemma kforce_bot {m : nat} (φ : form Sg m) (hφ : min_fragment φ)
      : forall (w : W) (ρ : Fin m -> kdom K w),
        (kforce kinterp_bot φ w ρ -> kforce K φ w ρ)
        * (kforce K φ w ρ -> kforce kinterp_bot φ w ρ).
    Proof.
      induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                     | m φ IH | m φ IH]; intros w ρ; cbn in *.
      - exact (Empty_rec hφ).
      - pose (e := path_forall _ _ (fun i => keval_bot (ts i) ρ)).
        split; intro a.
        + exact (transport (fun xs => kpred K w P xs) e a).
        + exact (transport (fun xs => kpred K w P xs) e^ a).
      - split; intros f v h a.
        + exact (fst (IHψ (snd hφ) v _) (f v h (snd (IHφ (fst hφ) v _) a))).
        + exact (snd (IHψ (snd hφ) v _) (f v h (fst (IHφ (fst hφ) v _) a))).
      - split; intros [a b].
        + exact (fst (IHφ (fst hφ) w ρ) a, fst (IHψ (snd hφ) w ρ) b).
        + exact (snd (IHφ (fst hφ) w ρ) a, snd (IHψ (snd hφ) w ρ) b).
      - exact (Empty_rec hφ).
      - split; intros f v h d.
        + exact (fst (IH hφ v _) (f v h d)).
        + exact (snd (IH hφ v _) (f v h d)).
      - exact (Empty_rec hφ).
    Qed.

  End Bot.

  (** A Kripke model stays one when [⊥] is read as a monotone [B]. *)
  Definition iskripkemodel_kinterp_bot {W : Type} `{Le W} (K : KripkeInterp Sg W)
    (hK : IsKripkeModel Sg W K) (B : W -> HProp) (hB : forall w v : W, w ≤ v -> B w -> B v)
    : IsKripkeModel Sg W (kinterp_bot K B)
    := Build_IsKripkeModel Sg W _ (kinterp_bot K B) (@kripke_preorder Sg W _ K hK)
         (@kdom_map_id Sg W _ K hK) (@kdom_map_comp Sg W _ K hK)
         (@kfunc_natural Sg W _ K hK) (@kpred_mono Sg W _ K hK) hB.

  (** * 3. Completeness of the minimal fragment for standard models *)

  (** The universal model with [⊥] never forced. *)
  Definition umodel_std : KripkeInterp Sg (uworld Sg)
    := kinterp_bot umodel (fun _ => Build_HProp Empty).

  Example umodel_std_kpred (w : uworld Sg) (P : fol_pred Sg) xs
    : kpred umodel_std w P xs = kpred umodel w P xs
    := idpath.

  Global Instance iskripkemodel_umodel_std : IsKripkeModel Sg (uworld Sg) umodel_std
    := iskripkemodel_kinterp_bot umodel _ (fun _ => Build_HProp Empty) (fun w v h e => e).

  Lemma umodel_std_standard : IsStandard umodel_std.
  Proof. exact (fun w e => e). Qed.

  (** Fact 49 (2): without [⊥], validity in every standard model gives a derivation. *)
  Theorem kripke_complete_min {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
    (hΓ : forall ψ, InList ψ Γ -> min_fragment ψ) (hφ : min_fragment φ) (hv : SValid Γ φ)
    : merely (g3i Γ φ).
  Proof.
    pose (w := (n; Γ) : uworld Sg).
    assert (c : kforce_ctx umodel_std Γ w tvar).
    { intros ψ i. apply (snd (kforce_bot umodel _ ψ (hΓ ψ i) w tvar)).
      apply (snd (umodel_reify_reflect ψ (min_neg_fragment ψ (hΓ ψ i)) w tvar)), usable_in.
      exact (tr (transport (fun χ => InList χ Γ) (fsubst_var ψ)^ i)). }
    pose (f := hv _ _ umodel_std _ umodel_std_standard w tvar c).
    pose (g := fst (umodel_reify_reflect φ (min_neg_fragment φ hφ) w tvar)
                 (fst (kforce_bot umodel _ φ hφ w tvar) f)).
    exact (transport (fun χ => merely (g3i Γ χ)) (fsubst_var φ) g).
  Qed.

End UniversalForce.
