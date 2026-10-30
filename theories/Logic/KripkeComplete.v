(** Completeness of cut-free intuitionistic G3 for exploding Kripke
    models, in the fragment of [⊥], atoms, [→], [∧] and [∀]. In the
    universal model, forcing [φ] at [(n; Γ)] under a substitution [σ]
    gives a derivation of [φ[σ]] from [Γ] (reify), and [φ] is forced
    when [φ[σ]] is usable in every later world, that is, when adding it
    to the context of a later world derives nothing new (reflect). The
    two go by one induction on [φ]; neither uses cut.

    A sequent valid in every exploding model is then derivable: each
    hypothesis is usable, so the identity substitution forces the
    context at [(n; Γ)], hence the conclusion, which reify turns into a
    derivation. With soundness this normalises natural deductions into
    G3 and gives cut admissibility, both without the syntactic cut of
    [Logic/CutAdmissible]; they are merely, as the universal model's
    atoms are.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Lemma 47, Fact 49 and Lemma 50 (pp.
    18-19), there for the [→, ∀, ⊥] fragment with LJT's focused sequents
    [Γ; φ ⇒ ψ]. Here part 2 of Lemma 47 reads "[Γ'; φ[σ] ⇒ ψ] implies
    [Γ' ⇒ ψ]" as "[φ[σ] :: Γ' ⇒ ψ] merely implies [Γ' ⇒ ψ]" in G3, whose
    left rules keep their principal formula.

    Contents:
    1. The fragment
    2. Usable formulas
    3. Reify and reflect
    4. Completeness
    5. Normalisation and cut

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, SequentG3,
    CutAdmissible, KripkeModel, KripkeSound, UniversalModel; TypeTheory
    Binding, Substitution; Hierarchy Operations, Notations, Orders,
    FinSets, List, ListLength; HoTT Basics, Types, Truncations.Core,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction SequentG3 CutAdmissible KripkeModel
  KripkeSound UniversalModel.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The fragment *)

(** Formulas built from [⊥] and atoms by [→], [∧] and [∀]. *)
Fixpoint neg_fragment {Sg : FolSig} {n : nat} (φ : form Sg n) : Type
  := match φ with
     | @fbot _ _ => Unit
     | @fatom _ _ _ _ => Unit
     | @fimp _ _ φ ψ => (neg_fragment φ * neg_fragment ψ)%type
     | @fand _ _ φ ψ => (neg_fragment φ * neg_fragment ψ)%type
     | @forr _ _ _ _ => Empty
     | @fall _ _ φ => neg_fragment φ
     | @fex _ _ _ => Empty
     end.

Example neg_fragment_rel_total : neg_fragment rel_total = Empty := idpath.

Section Completeness.

  Context `{Funext} {Sg : FolSig}.

  (** * 2. Usable formulas *)

  (** A substitution into the scope of [w], carried to a later world. *)
  Definition ulift {w v : uworld Sg} (h : w ≤ v) {m : nat} (σ : Fin m -> term Sg w.1)
    : Fin m -> term Sg v.1
    := fun x => tlift h.1 (σ x).

  (** [φ[σ]] adds nothing to the context of any later world. *)
  Definition Usable {m : nat} (φ : form Sg m) (w : uworld Sg) (σ : Fin m -> term Sg w.1)
    : Type
    := forall (v : uworld Sg) (h : w ≤ v) (χ : form Sg v.1),
         g3i (fsubst φ (ulift h σ) :: v.2) χ -> merely (g3i v.2 χ).

  Example usable_fbot (w : uworld Sg) (σ : Fin 0 -> term Sg w.1)
    : Usable fbot w σ
      = forall (v : uworld Sg) (h : w ≤ v) (χ : form Sg v.1),
          g3i (fbot :: v.2) χ -> merely (g3i v.2 χ)
    := idpath.

  Lemma usable_self {m : nat} {φ : form Sg m} {w : uworld Sg} {σ : Fin m -> term Sg w.1}
    (u : Usable φ w σ) (χ : form Sg w.1) (d : g3i (fsubst φ σ :: w.2) χ)
    : merely (g3i w.2 χ).
  Proof.
    apply (u w (reflexivity w) χ).
    refine (transport (fun ψ => g3i (ψ :: w.2) χ) _ d).
    exact (fsubst_ext φ _ _ (fun x => (tlift_refl _ (σ x))^)).
  Qed.

  Lemma usable_mono {m : nat} {φ : form Sg m} {w : uworld Sg} {σ : Fin m -> term Sg w.1}
    (u : Usable φ w σ) (v : uworld Sg) (h : w ≤ v) : Usable φ v (ulift h σ).
  Proof.
    intros z g χ d. apply (u z (transitivity h g) χ).
    refine (transport (fun ψ => g3i (ψ :: z.2) χ) _ d).
    exact (fsubst_ext φ _ _ (fun x => tlift_tlift h.1 g.1 _ (σ x))).
  Qed.

  (** A member of the context is usable. *)
  Lemma usable_in {m : nat} {φ : form Sg m} {w : uworld Sg} {σ : Fin m -> term Sg w.1}
    (i : merely (InList (fsubst φ σ) w.2)) : Usable φ w σ.
  Proof.
    intros v [p hp] χ d. change (g3i (fsubst φ (fun x => tlift p (σ x)) :: v.2) χ) in d.
    strip_truncations.
    pose (j := hp _ (inlist_map _ w.2 _ i)).
    refine (tr (g3i_weaken d _ (ctx_incl_absorb (transport (fun ψ => InList ψ v.2) _ j)))).
    exact (fsubst_fsubst φ σ _).
  Qed.

  Lemma usable_and_l {m : nat} {φ ψ : form Sg m} {w : uworld Sg} {σ : Fin m -> term Sg w.1}
    (u : Usable (fand φ ψ) w σ) : Usable φ w σ.
  Proof.
    intros v h χ d. apply (u v h χ).
    refine (g3_andL (inlist_here _ _) (g3i_weaken d _ _)).
    exact (ctx_incl_cons _ (ctx_incl_trans (ctx_incl_tl _ _) (ctx_incl_tl _ _))).
  Qed.

  Lemma usable_and_r {m : nat} {φ ψ : form Sg m} {w : uworld Sg} {σ : Fin m -> term Sg w.1}
    (u : Usable (fand φ ψ) w σ) : Usable ψ w σ.
  Proof.
    intros v h χ d. apply (u v h χ).
    refine (g3_andL (inlist_here _ _) (g3i_weaken d _ _)).
    exact (ctx_incl_trans (ctx_incl_cons _ (ctx_incl_tl _ _)) (ctx_incl_tl _ _)).
  Qed.

  (** * 3. Reify and reflect *)

  Definition ReifyReflect {m : nat} (φ : form Sg m) : Type
    := forall (w : uworld Sg) (σ : Fin m -> term Sg w.1),
         (kforce umodel φ w σ -> merely (g3i w.2 (fsubst φ σ)))
         * (Usable φ w σ -> kforce umodel φ w σ).

  Lemma reify_reflect_atom {m : nat} (P : fol_pred Sg) (ts : Fin (fol_pred_arity P) -> term Sg m)
    : ReifyReflect (fatom P ts).
  Proof.
    intros w σ.
    pose (e := ap (fatom P) (path_forall _ _ (fun i => keval_umodel (w := w) (ts i) σ))).
    split.
    - exact (Trunc_functor (-1) (transport (g3i w.2) e)).
    - intro u. refine (Trunc_functor (-1) (transport (g3i w.2) e^) _).
      exact (usable_self u _ (g3_ax _ _ (inlist_here _ _))).
  Qed.

  Lemma reify_reflect_imp {m : nat} {φ ψ : form Sg m} (IHφ : ReifyReflect φ)
    (IHψ : ReifyReflect ψ) : ReifyReflect (fimp φ ψ).
  Proof.
    intros w σ. split.
    - intro f.
      pose (v := (w.1; fsubst φ σ :: w.2) : uworld Sg).
      assert (h : w ≤ v).
      { exists (leq_refl w.1).
        exact (tr (ctx_incl_trans (ctx_incl_lift_refl _ w.2) (ctx_incl_tl _ _))). }
      pose (e := fun x => tlift_refl h.1 (σ x)).
      refine (Trunc_functor (-1) (fun d => g3_impR (transport (g3i v.2) _ d))
                (fst (IHψ v (ulift h σ)) (f v h (snd (IHφ v _) (usable_in (tr _)))))).
      + exact (fsubst_ext ψ _ _ e).
      + exact (transport (fun χ => InList χ v.2) (fsubst_ext φ _ _ e)^ (inlist_here _ _)).
    - intros u v h a. apply (snd (IHψ v (ulift h σ))). intros z g χ d.
      pose proof (fst (IHφ z _) (kforce_mono umodel φ v z g _ a)) as b. strip_truncations.
      apply (usable_mono u v h z g χ).
      refine (g3_impL (inlist_here _ _) (g3i_weaken b _ (ctx_incl_tl _ _)) _).
      exact (g3i_weaken d _ (ctx_incl_cons _ (ctx_incl_tl _ _))).
  Qed.

  Lemma reify_reflect_and {m : nat} {φ ψ : form Sg m} (IHφ : ReifyReflect φ)
    (IHψ : ReifyReflect ψ) : ReifyReflect (fand φ ψ).
  Proof.
    intros w σ. split.
    - intros [a b].
      pose proof (fst (IHφ w σ) a) as d1. pose proof (fst (IHψ w σ) b) as d2.
      strip_truncations.
      exact (tr (g3_andR d1 d2)).
    - intro u. exact (snd (IHφ w σ) (usable_and_l u), snd (IHψ w σ) (usable_and_r u)).
  Qed.

  (** Instantiating [φ] lifted under the binder at [t]. *)
  Lemma finst_lift_sub {l m : nat} (φ : form Sg (S l)) (τ : Fin l -> term Sg m)
    (t : term Sg m)
    : finst (fsubst φ (lift_sub 1 τ)) t = fsubst φ (kenv_cons τ t).
  Proof.
    refine (fsubst_fsubst _ _ _ @ fsubst_ext φ _ _ _).
    intros [y | []].
    - exact (subst_rename _ _ _ @ subst_var _).
    - reflexivity.
  Qed.

  Lemma reify_reflect_all {m : nat} {φ : form Sg (S m)} (IH : ReifyReflect φ)
    : ReifyReflect (fall φ).
  Proof.
    intros w σ. split.
    - intro f.
      pose (v := (S w.1; ctx_shift w.2) : uworld Sg).
      pose (h := exist (fun p : leq w.1 v.1 => merely (ctx_incl (ctx_lift p w.2) v.2))
                   (leq_succ_r (leq_refl w.1)) (tr (fun ψ i => i)) : w ≤ v).
      refine (Trunc_functor (-1) (fun d => g3_allR (transport (g3i v.2) _ d))
                (fst (IH v _) (f v h (tvar var0)))).
      apply fsubst_ext. intros [y | []].
      + exact (rename_as_subst (σ y) fin_incl)^.
      + reflexivity.
    - intros u v h d. apply (snd (IH v _)). intros z g χ e.
      apply (usable_mono u v h z g χ).
      refine (g3_allL (tlift g.1 d) (inlist_here _ _) _).
      refine (g3i_weaken (transport (fun ψ => g3i (ψ :: z.2) χ) _ e) _ _).
      + refine (_ @ (finst_lift_sub φ _ _)^).
        apply fsubst_ext. intros [y | []]; reflexivity.
      + exact (ctx_incl_cons _ (ctx_incl_tl _ _)).
  Qed.

  Theorem umodel_reify_reflect {m : nat} (φ : form Sg m) (hφ : neg_fragment φ)
    : ReifyReflect φ.
  Proof.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH].
    - intros w σ. split.
      + exact idmap.
      + intro u. exact (u w (reflexivity w) fbot (g3_botL (inlist_here _ _))).
    - exact (reify_reflect_atom P ts).
    - exact (reify_reflect_imp (IHφ (fst hφ)) (IHψ (snd hφ))).
    - exact (reify_reflect_and (IHφ (fst hφ)) (IHψ (snd hφ))).
    - exact (Empty_rec hφ).
    - exact (reify_reflect_all (IH hφ)).
    - exact (Empty_rec hφ).
  Qed.

  (** * 4. Completeness *)

  (** Forced in every exploding model wherever the context is. *)
  Definition KValid {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) : Type
    := forall (W : Type) (leW : Le W) (K : KripkeInterp Sg W),
         IsKripkeModel Sg W K -> IsExploding K ->
         forall (w : W) (ρ : Fin n -> kdom K w), kforce_ctx K Γ w ρ -> kforce K φ w ρ.

  Example kvalid_ax {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) : KValid (φ :: Γ) φ
    := fun W leW K hK hE w ρ c => c φ (inlist_here _ _).

  Lemma nd_kvalid {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (d : nd intu Γ φ)
    : KValid Γ φ.
  Proof.
    intros W leW K hK hE. exact (kripke_sound K hE d).
  Qed.

  Theorem kripke_complete_exploding {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
    (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ) (hv : KValid Γ φ)
    : merely (g3i Γ φ).
  Proof.
    pose (w := (n; Γ) : uworld Sg).
    assert (c : kforce_ctx umodel Γ w tvar).
    { intros ψ i. apply (snd (umodel_reify_reflect ψ (hΓ ψ i) w tvar)), usable_in.
      exact (tr (transport (fun χ => InList χ Γ) (fsubst_var ψ)^ i)). }
    pose (f := fst (umodel_reify_reflect φ hφ w tvar) (hv _ _ umodel _ umodel_exploding w tvar c)).
    exact (transport (fun χ => merely (g3i Γ χ)) (fsubst_var φ) f).
  Qed.

  (** * 5. Normalisation and cut *)

  (** Natural deductions merely have cut-free G3 derivations. *)
  Corollary nd_g3i_semantic {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
    (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ) (d : nd intu Γ φ)
    : merely (g3i Γ φ).
  Proof.
    exact (kripke_complete_exploding Γ φ hΓ hφ (nd_kvalid d)).
  Qed.

  Corollary g3i_cut_semantic {n : nat} {Γ : list (form Sg n)} {φ χ : form Sg n}
    (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hχ : neg_fragment χ)
    (d : g3i Γ φ) (e : g3i (φ :: Γ) χ)
    : merely (g3i Γ χ).
  Proof.
    exact (nd_g3i_semantic hΓ hχ (nd_impE (nd_impI (g3i_nd e)) (g3i_nd d))).
  Qed.

End Completeness.
