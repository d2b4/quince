(** The interpretation of first-order formulas in a Heyting category,
    and the substitution lemma. A structure is one on the underlying
    regular category ([RegStructure] of [coh_regular (hey_coherent K)]);
    terms are read as in [Logic/RegularSemantics], and a first-order
    formula is a subobject of [X^n] ([fointerp]): the coherent
    connectives as in [Logic/CoherentSemantics], [→] the implication
    [sub_imp] of [Logic/HeytingCategory], and [∀] the right adjoint
    [sub_forall] along the projection [X^(n+1) → X^n].

    Substituting [σ : Fin m -> term n] pulls back along the tuple [⟦σ⟧]
    of its terms ([fointerp_fosubst]), both ways in the preorder of
    subobjects. The new cases are [→], where pullback commutes with
    implication ([sub_pull_imp], [sub_imp_pull]), and [∀], by
    Beck-Chevalley for [∀] along [⟦σ⟧ × 1]
    ([fext_forall_beck_chevalley]), as the [∃] case uses it for [∃].
    Weakening and instantiation are instances ([fointerp_foshift],
    [fointerp_foform_inst]), and a coherent formula means the same read
    as a first-order one ([fointerp_foform_of_cform]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Theorem 4.5.5 and its proof, pp. 267-268: the
    subobject fibration of a Heyting category has fibred implication
    [m ⊃ n = Π_m m^*(n)] and products [Π_u] along every map, satisfying
    Beck-Chevalley, which interpret [⊃] and [∀]; and
    [Logic/CoherentSemantics] for the other connectives and the shape
    of the substitution lemma.

    Contents:
    1. Formulas
    2. The substitution lemma
    3. Examples

    Layer: Logic.
    Dependencies: CoherentSemantics, HeytingCategory, HSetHeyting,
    FirstOrderSyntax, CoherentSyntax, RegularSemantics,
    CoherentCategory, HSetCoherent, FinitePowers, ExtensionSquare,
    RegularCategory, Syntax, Subobject, SubobjectPullback,
    SubobjectImage, SubobjectExists, SubobjectStable; TypeTheory
    Binding, Substitution; Categories Category, Terminal; Hierarchy
    FinSets, Notations, Orders; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Notations Orders.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category Terminal.
From Quince.Logic Require Import Syntax CoherentSyntax FirstOrderSyntax Subobject
  SubobjectPullback SubobjectImage SubobjectExists SubobjectStable RegularCategory
  CoherentCategory HSetCoherent HeytingCategory HSetHeyting FinitePowers ExtensionSquare
  RegularSemantics CoherentSemantics.

Local Open Scope hierarchy_scope.

(** * 1. Formulas *)

Section Interpretation.

  Context {C : PreCategory} {K : IsHeytingCategory C} {Sg : FolSig}
    (M : RegStructure (coh_regular (hey_coherent K)) Sg).

  Local Notation KC := (hey_coherent K).
  Local Notation tz := (reg_isterminal (coh_regular KC)).
  Local Notation PB := (reg_pullbacks (coh_regular KC)).
  Local Notation IM := (reg_images (coh_regular KC)).
  Local Notation F := (hey_foralls K).
  Local Notation X := (rs_carrier M).
  Local Notation pw := (fpow tz PB X).

  Fixpoint fointerp {n : nat} (φ : foform Sg n) : Subobject (pw n)
    := match φ in foform _ n return Subobject (pw n) with
       | @fotop _ n => sub_top (pw n)
       | @fobot _ n => coh_bot KC (pw n)
       | @foeq _ _ s t => sub_pull PB (pbpair tz PB (rinterp_term M s) (rinterp_term M t))
                            (sub_diag tz PB X)
       | @foatom _ _ P ts => sub_pull PB (ftuple tz PB X (fun i => rinterp_term M (ts i)))
                               (rs_pred M P)
       | @foand _ _ φ ψ => sub_meet PB (fointerp φ) (fointerp ψ)
       | @foor _ _ φ ψ => sub_join (coh_joins KC) (fointerp φ) (fointerp ψ)
       | @foimp _ _ φ ψ => sub_imp F (fointerp φ) (fointerp ψ)
       | @foex _ _ φ => sub_exists IM (pbpr1 tz PB) (fointerp φ)
       | @foall _ _ φ => sub_forall F (pbpr1 tz PB) (fointerp φ)
       end.

  (** A coherent formula means the same read as a first-order one. *)
  Theorem fointerp_foform_of_cform {n : nat} (φ : cform Sg n)
    : fointerp (foform_of_cform φ) = cinterp M φ.
  Proof.
    induction φ as [n | n | n s t | n P ts | n φ IHφ ψ IHψ | n φ IHφ ψ IHψ | n φ IH].
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact (ap011 (sub_meet PB) IHφ IHψ).
    - exact (ap011 (sub_join (coh_joins KC)) IHφ IHψ).
    - exact (ap (sub_exists IM (pbpr1 tz PB)) IH).
  Qed.

End Interpretation.

(** * 2. The substitution lemma *)

Section SubstitutionLemma.

  Context `{Funext} {C : PreCategory} {K : IsHeytingCategory C} {Sg : FolSig}
    (M : RegStructure (coh_regular (hey_coherent K)) Sg).

  Local Notation KC := (hey_coherent K).
  Local Notation tz := (reg_isterminal (coh_regular KC)).
  Local Notation PB := (reg_pullbacks (coh_regular KC)).
  Local Notation IM := (reg_images (coh_regular KC)).
  Local Notation st := (reg_stable (coh_regular KC)).
  Local Notation J := (coh_joins KC).
  Local Notation F := (hey_foralls K).
  Local Notation X := (rs_carrier M).

  (** [⟦φ[σ]⟧ = ⟦σ⟧^*⟦φ⟧]. *)
  Theorem fointerp_fosubst {m : nat} (φ : foform Sg m) {n : nat} (σ : Fin m -> term Sg n)
    : (fointerp M (fosubst φ σ) ≤ sub_pull PB (rinterp_sub M σ) (fointerp M φ))
      * (sub_pull PB (rinterp_sub M σ) (fointerp M φ) ≤ fointerp M (fosubst φ σ)).
  Proof.
    revert n σ.
    induction φ as [m | m | m s t | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                    | m φ IHφ ψ IHψ | m φ IH | m φ IH];
      intros n σ.
    - exact (sub_pull_top PB _, sub_le_top _).
    - exact (sub_bot_le (coh_isinitial KC) (coh_strict KC) _,
             sub_pull_bot (coh_isinitial KC) (coh_strict KC) PB _).
    - assert (p : pbpair tz PB (rinterp_term M (subst s σ)) (rinterp_term M (subst t σ))
                  = cat_comp (rinterp_sub M σ) (pbpair tz PB (rinterp_term M s) (rinterp_term M t))).
      { exact (ap011 (pbpair tz PB) (interp_term_subst M s σ) (interp_term_subst M t σ)
                 @ (pbpair_comp tz PB _ _ _)^). }
      exact (sub_le_trans (sub_pull_path PB p _) (fst (sub_pull_comp PB _ _ _)),
             sub_le_trans (snd (sub_pull_comp PB _ _ _)) (sub_pull_path PB p^ _)).
    - assert (p : ftuple tz PB X (fun i => rinterp_term M (subst (ts i) σ))
                  = cat_comp (rinterp_sub M σ) (ftuple tz PB X (fun i => rinterp_term M (ts i)))).
      { exact (ftuple_ext tz PB X _ _ (fun i => interp_term_subst M (ts i) σ)
                 @ (ftuple_comp tz PB X _ _)^). }
      exact (sub_le_trans (sub_pull_path PB p _) (fst (sub_pull_comp PB _ _ _)),
             sub_le_trans (snd (sub_pull_comp PB _ _ _)) (sub_pull_path PB p^ _)).
    - exact (sub_le_trans (sub_meet_mono PB (fst (IHφ n σ)) (fst (IHψ n σ)))
                          (snd (sub_pull_meet PB _ _ _)),
             sub_le_trans (fst (sub_pull_meet PB _ _ _))
                          (sub_meet_mono PB (snd (IHφ n σ)) (snd (IHψ n σ)))).
    - exact (sub_le_trans (sub_join_mono KC (fst (IHφ n σ)) (fst (IHψ n σ)))
                          (sub_pull_join KC _ _ _),
             sub_le_trans (sub_join_stable J _ _ _)
                          (sub_join_mono KC (snd (IHφ n σ)) (snd (IHψ n σ)))).
    - exact (sub_le_trans (sub_imp_mono F (snd (IHφ n σ)) (fst (IHψ n σ)))
                          (sub_imp_pull F IM st _ _ _),
             sub_le_trans (sub_pull_imp F _ _ _)
                          (sub_imp_mono F (fst (IHφ n σ)) (snd (IHψ n σ)))).
    - pose (p := ftuple_lift M σ).
      pose (bc := fext_beck_chevalley tz PB IM X st (rinterp_sub M σ) (fointerp M φ)).
      split.
      + refine (sub_le_trans (sub_exists_mono IM _ (fst (IH _ (lift_sub 1 σ)))) _).
        exact (sub_le_trans (sub_exists_mono IM _ (sub_pull_path PB p _)) (snd bc)).
      + refine (sub_le_trans (fst bc) _).
        refine (sub_exists_mono IM _ _).
        exact (sub_le_trans (sub_pull_path PB p^ _) (snd (IH _ (lift_sub 1 σ)))).
    - pose (p := ftuple_lift M σ).
      pose (bc := fext_forall_beck_chevalley tz PB IM F X st (rinterp_sub M σ) (fointerp M φ)).
      split.
      + refine (sub_le_trans (sub_forall_mono F _ (fst (IH _ (lift_sub 1 σ)))) _).
        exact (sub_le_trans (sub_forall_mono F _ (sub_pull_path PB p _)) (snd bc)).
      + refine (sub_le_trans (fst bc) _).
        refine (sub_forall_mono F _ _).
        exact (sub_le_trans (sub_pull_path PB p^ _) (snd (IH _ (lift_sub 1 σ)))).
  Qed.

  (** A dummy variable pulls back along the projection. *)
  Corollary fointerp_foshift {n : nat} (φ : foform Sg n)
    : (fointerp M (foshift φ) ≤ sub_pull PB (pbpr1 tz PB) (fointerp M φ))
      * (sub_pull PB (pbpr1 tz PB) (fointerp M φ) ≤ fointerp M (foshift φ)).
  Proof.
    pose (p := ftuple_fproj_incl tz PB X (n := n)).
    destruct (fointerp_fosubst φ (fun x => tvar (fin_incl x))) as [a b].
    exact (sub_le_trans a (sub_pull_path PB p _), sub_le_trans (sub_pull_path PB p^ _) b).
  Qed.

  (** Instantiating the last variable by [b] pulls back along
      [⟨1, ⟦b⟧⟩]. *)
  Corollary fointerp_foform_inst {n : nat} (φ : foform Sg (S n)) (b : term Sg n)
    : (fointerp M (foform_inst φ b)
       ≤ sub_pull PB (pbpair tz PB (cat_id _) (rinterp_term M b)) (fointerp M φ))
      * (sub_pull PB (pbpair tz PB (cat_id _) (rinterp_term M b)) (fointerp M φ)
         ≤ fointerp M (foform_inst φ b)).
  Proof.
    pose (p := ap (fun w => pbpair tz PB w (rinterp_term M b)) (ftuple_fproj tz PB X (n := n))
               : rinterp_sub M (inst_sub b) = _).
    destruct (fointerp_fosubst φ (inst_sub b)) as [a c].
    exact (sub_le_trans a (sub_pull_path PB p _), sub_le_trans (sub_pull_path PB p^ _) c).
  Qed.

End SubstitutionLemma.

(** * 3. Examples *)

Example fointerp_foimp {C : PreCategory} {K : IsHeytingCategory C} {Sg : FolSig}
  (M : RegStructure (coh_regular (hey_coherent K)) Sg) {n : nat} (φ ψ : foform Sg n)
  : fointerp M (foimp φ ψ) = sub_imp (hey_foralls K) (fointerp M φ) (fointerp M ψ)
  := idpath.

Example fointerp_foall {C : PreCategory} {K : IsHeytingCategory C} {Sg : FolSig}
  (M : RegStructure (coh_regular (hey_coherent K)) Sg) {n : nat} (φ : foform Sg (S n))
  : fointerp M (foall φ)
    = sub_forall (hey_foralls K) (pbpr1 (reg_isterminal (coh_regular (hey_coherent K)))
                                   (reg_pullbacks (coh_regular (hey_coherent K))))
        (fointerp M φ)
  := idpath.

(** [φ → φ] is interpreted as the top subobject. *)
Lemma fointerp_foimp_self {C : PreCategory} {K : IsHeytingCategory C} {Sg : FolSig}
  (M : RegStructure (coh_regular (hey_coherent K)) Sg) {n : nat} (φ : foform Sg n)
  : sub_top _ ≤ fointerp M (foimp φ φ).
Proof. apply sub_imp_intro. apply sub_meet_l. Qed.

(** And so is [∀y. φ → φ]. *)
Lemma fointerp_foall_imp_self {C : PreCategory} {K : IsHeytingCategory C} {Sg : FolSig}
  (M : RegStructure (coh_regular (hey_coherent K)) Sg) {n : nat} (φ : foform Sg (S n))
  : sub_top _ ≤ fointerp M (foall (foimp φ φ)).
Proof.
  apply (sub_forall_univ (hey_foralls K)).
  exact (sub_le_trans (sub_le_top _) (fointerp_foimp_self M φ)).
Qed.

(** In sets, [∀y. R(x, y) → R(x, y)] holds everywhere in [A^1]. *)
Example hset_fointerp_foall `{Funext} (A : HSet)
  : sub_top _
    ≤ fointerp (K := hset_heyting) (hset_eq_structure A)
        (foall (foimp (foatom (Sg := rel_sig) tt
                         (fun i => match i with inl _ => tvar var1 | inr _ => tvar var0 end))
                      (foatom (Sg := rel_sig) tt
                         (fun i => match i with inl _ => tvar var1 | inr _ => tvar var0 end)))
         : foform rel_sig 1)
  := fointerp_foall_imp_self (K := hset_heyting) (hset_eq_structure A) _.
