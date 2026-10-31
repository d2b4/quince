(** Soundness of intuitionistic natural deduction for Kripke models. A
    model is exploding if [⊥] forces every formula at every world, and
    standard if [⊥] is forced at no world; a standard model is
    exploding. Every intuitionistic derivation of [φ] from [Γ] gives,
    in every exploding model, that [φ] is forced wherever [Γ] is, under
    the same assignment; so does a classical derivation, in a model
    that forces every instance of Peirce's law ([kripke_sound_mode]).

    The two-world model on [false ≤ true], with one element at each
    world and an atom forced only at [true], is standard and forces
    neither an atom nor its negation at [false], so excluded middle at
    an atom has no intuitionistic derivation.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Definition 43 and Fact 44 (p. 17),
    there for the [→, ∀, ⊥] fragment with one domain; here for the whole
    language, over [Logic/KripkeModel]'s expanding domains. The
    countermodel is the usual one, not the paper's.

    Contents:
    1. Exploding and standard models
    2. Forcing of contexts
    3. Soundness
    4. Excluded middle is not derivable

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, KripkeModel;
    TypeTheory Binding, Substitution; Hierarchy Operations, Notations,
    Orders, FinSets, FinSnoc, List, ListLength; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders FinSets FinSnoc List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction KripkeModel.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Exploding and standard models *)

Section Soundness.

  Context {Sg : FolSig} {W : Type} `{Le W} (K : KripkeInterp Sg W).

  Definition IsExploding : Type
    := forall (m : nat) (φ : form Sg m) (w : W) (ρ : Fin m -> kdom K w),
         kbot K w -> kforce K φ w ρ.

  Definition IsStandard : Type := forall w : W, kbot K w -> Empty.

  Lemma standard_exploding (hK : IsStandard) : IsExploding.
  Proof.
    intros m φ w ρ b. exact (Empty_rec (hK w b)).
  Qed.

  (** * 2. Forcing of contexts *)

  Lemma kforce_ctx_cons {m : nat} {φ : form Sg m} {Γ : list (form Sg m)} {w : W}
    {ρ : Fin m -> kdom K w} (a : kforce K φ w ρ) (c : kforce_ctx K Γ w ρ)
    : kforce_ctx K (φ :: Γ) w ρ.
  Proof.
    intros ψ [p | i].
    - exact (transport (fun χ => kforce K χ w ρ) p a).
    - exact (c ψ i).
  Qed.

  Context `{Funext} `{!IsKripkeModel Sg W K}.

  Lemma kforce_ctx_mono {m : nat} {Γ : list (form Sg m)} {w v : W} (h : w ≤ v)
    {ρ : Fin m -> kdom K w} (c : kforce_ctx K Γ w ρ)
    : kforce_ctx K Γ v (fun x => kdom_map K h (ρ x)).
  Proof.
    intros ψ i. exact (kforce_mono K ψ w v h ρ (c ψ i)).
  Qed.

  (** The weakened context is forced when the new variable takes any
      value. *)
  Lemma kforce_ctx_shift {m : nat} {Γ : list (form Sg m)} {w : W} {ρ : Fin m -> kdom K w}
    (d : kdom K w) (c : kforce_ctx K Γ w ρ)
    : kforce_ctx K (ctx_shift Γ) w (fin_snoc ρ d).
  Proof.
    intros ψ i. destruct (inlist_map' fshift Γ ψ i) as [φ [p j]].
    destruct p.
    exact (snd (kforce_fsubst K φ (fun x => tvar (fin_incl x)) w (fin_snoc ρ d)) (c φ j)).
  Qed.

  (** Forcing at [w] along the reflexive step. *)
  Lemma kforce_refl {m : nat} (φ : form Sg m) (w : W) (ρ : Fin m -> kdom K w)
    : kforce K φ w ρ -> kforce K φ w (fun x => kdom_map K (reflexivity w) (ρ x)).
  Proof.
    exact (kforce_ext K φ w _ _ (fun x => (kdom_map_id w _ (ρ x))^)).
  Qed.

  (** * 3. Soundness *)

  (** Natural deduction in either mode, where Peirce's law is forced
      if the mode is classical. *)
  Theorem kripke_sound_mode {md : ndmode} (hK : IsExploding)
    (hP : md = clas -> forall (n : nat) (φ ψ : form Sg n) (w : W) (ρ : Fin n -> kdom K w),
            kforce K (fimp (fimp (fimp φ ψ) φ) φ) w ρ)
    {m : nat} {Γ : list (form Sg m)} {φ : form Sg m}
    (d : nd md Γ φ) : forall w ρ, kforce_ctx K Γ w ρ -> kforce K φ w ρ.
  Proof.
    induction d as [n Γ φ i | n Γ φ ψ d IH | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ d IH
                   | n Γ φ ψ d1 IH1 d2 IH2 | n Γ φ ψ d IH | n Γ φ ψ d IH
                   | n Γ φ ψ d IH | n Γ φ ψ d IH | n Γ φ ψ χ d1 IH1 d2 IH2 d3 IH3
                   | n Γ φ d IH | n Γ φ t d IH | n Γ φ t d IH | n Γ φ ψ d1 IH1 d2 IH2
                   | n Γ φ ψ p]; intros w ρ c; cbn.
    - exact (c φ i).
    - intros v h a. exact (IH v _ (kforce_ctx_cons a (kforce_ctx_mono h c))).
    - refine (kforce_ext K ψ w _ _ (fun x => kdom_map_id w _ (ρ x)) _).
      exact (IH1 w ρ c w (reflexivity w) (kforce_refl φ w ρ (IH2 w ρ c))).
    - exact (hK _ φ w ρ (IH w ρ c)).
    - exact (IH1 w ρ c, IH2 w ρ c).
    - exact (fst (IH w ρ c)).
    - exact (snd (IH w ρ c)).
    - exact (tr (inl (IH w ρ c))).
    - exact (tr (inr (IH w ρ c))).
    - refine (Trunc_rec _ (IH1 w ρ c)). intros [a | b].
      + exact (IH2 w ρ (kforce_ctx_cons a c)).
      + exact (IH3 w ρ (kforce_ctx_cons b c)).
    - intros v h a. exact (IH v _ (kforce_ctx_shift a (kforce_ctx_mono h c))).
    - refine (snd (kforce_fsubst K φ _ w ρ) _).
      refine (kforce_ext K φ w _ _ _ (IH w ρ c w (reflexivity w) (keval K t ρ))).
      intros [y | []].
      + exact (kdom_map_id w _ (ρ y)).
      + reflexivity.
    - refine (tr (inr (tr (keval K t ρ; _)))).
      refine (kforce_ext K φ w _ _ _ (fst (kforce_fsubst K φ _ w ρ) (IH w ρ c))).
      intros [y | []]; reflexivity.
    - refine (Trunc_rec _ (IH1 w ρ c)). intros [b | e].
      { exact (hK _ ψ w ρ b). }
      refine (Trunc_rec _ e). intros [a e'].
      exact (fst (kforce_fsubst K ψ _ w _)
               (IH2 w _ (kforce_ctx_cons e' (kforce_ctx_shift a c)))).
    - exact (hP p _ φ ψ w ρ).
  Qed.

  Theorem kripke_sound (hK : IsExploding) {m : nat} {Γ : list (form Sg m)} {φ : form Sg m}
    (d : nd intu Γ φ) : forall w ρ, kforce_ctx K Γ w ρ -> kforce K φ w ρ.
  Proof.
    refine (kripke_sound_mode hK _ d). intro p.
    contradiction (transport (fun m => match m with intu => Unit | clas => Empty end) p tt).
  Qed.

End Soundness.

(** * 4. Excluded middle is not derivable *)

Section TwoWorlds.

  Context {Sg : FolSig}.

  #[local] Instance le_two_worlds : Le Bool := fun a b => implb a b = true.

  #[local] Instance ispreorder_two_worlds : IsPreOrder Bool.
  Proof.
    constructor.
    - exact _.
    - intros []; reflexivity.
    - intros [] [] []; cbn; trivial.
  Qed.

  (** One element at each world; every atom forced at [true] only. *)
  Definition two_worlds : KripkeInterp Sg Bool
    := {| kdom := fun _ => Unit ;
          kdom_map := fun _ _ _ a => a ;
          kfunc := fun _ _ _ => tt ;
          kpred := fun w _ _ => Build_HProp (w = true) ;
          kbot := fun _ => Build_HProp Empty |}.

  Example kforce_two_worlds_atom (P : fol_pred Sg) (ts : Fin (fol_pred_arity P) -> term Sg 0)
    : kforce two_worlds (fatom P ts) true (fun x => Empty_rec x)
    := idpath.

  #[local] Instance iskripkemodel_two_worlds : IsKripkeModel Sg Bool two_worlds.
  Proof.
    simple refine (Build_IsKripkeModel _ _ _ _ ispreorder_two_worlds _ _ _ _ _);
      try (intros; reflexivity).
    - intros [] [] h P xs; cbn; trivial.
    - intros w v h e. exact e.
  Qed.

  Example two_worlds_standard : IsStandard two_worlds := fun w e => e.

  (** Excluded middle at an atom: [false] forces neither disjunct. *)
  Theorem nd_no_lem_kripke `{Funext} {n : nat} (P : fol_pred Sg)
    (ts : Fin (fol_pred_arity P) -> term Sg n)
    : nd intu nil (forr (fatom P ts) (fneg (fatom P ts))) -> Empty.
  Proof.
    intro d.
    pose (s := kripke_sound two_worlds (standard_exploding _ two_worlds_standard) d
                 false (fun _ => tt) (kforce_ctx_nil two_worlds _ _)).
    refine (Trunc_rec _ s). intros [a | f].
    - exact (false_ne_true a).
    - exact (f true idpath idpath).
  Qed.

End TwoWorlds.
