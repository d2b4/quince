(** The evaluation map of a Π-type, and the endomorphisms of [Π(A, B)]
    that preserve it. In a category with families with Π-types, for [A]
    over [Γ] and [B] over [Γ.A], the contexts [Γ.A.Π(A,B)[p]] and
    [Γ.Π(A,B).A[p]] are isomorphic by the swap [σ = ⟨p⁺, q[p]⟩], whose
    inverse is [⟨p⁺, q[p]⟩] the other way. The evaluation map
    [ev_{A,B} : Π(A,B)[p] -> B], a morphism of types over [Γ.A], is
    [σ] followed by the generic application [⟨p⁺, λ⁻¹(q)⟩ : Γ.Π.A[p] ->
    Γ.A.B]. An endomorphism [f] of [Π(A,B)] over [Γ] with
    [T(p)(f) · ev = ev] is the identity: conjugating by [σ] gives
    [f⁺ · ⟨p⁺, λ⁻¹(q)⟩ = ⟨p⁺, λ⁻¹(q)⟩], so [λ⁻¹(q[f]) = λ⁻¹(q)], and
    [λ] is an equivalence.

    Original, following Castellan, Clairambault and Dybjer,
    "Undecidability of equality in the free locally cartesian closed
    category (extended version)", Logical Methods in Computer Science
    13(4), 2017, arXiv 1504.03995v3: the evaluation map
    [ev_{A,B} = ⟨p, app(q, q[p])⟩ : Π(A,B)[p] -> B] of section 4.4.2
    (page 27), and Lemma 4.23 (page 28), "the only automorphism [f] of
    [Π(A,B)] (in [TΓ]) such that [T(p)(f)] ... satisfies
    [ev_{A,B} ∘ T(p)(f) = ev_{A,B}] is the identity", which the paper
    states without proof. Differences: [ev] is defined here through the
    swap, as [σ · ⟨p⁺, λ⁻¹(q)⟩], whose term is [λ⁻¹(q)[σ]] ([pi_ev_tm]);
    the paper's [app(q, q[p])] is [λ⁻¹(q)[⟨id, q[p]⟩]], and the
    agreement of the two is not proved here. The lemma is proved for
    every endomorphism, not only automorphisms, and composites are in
    diagrammatic order.

    Contents:
    1. The swap [Γ.A.Π[p] ≅ Γ.Π.A[p]]
    2. The evaluation map
    3. Lemma 4.23

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import NaturalModelCwF CwF CwFWeaken CwFTypeCat CwFTySubst CwFTransport CwFPi.

Section Generic.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation tymor Δ e := (iso_mor (idtoiso (C := ty_precategory M Δ) e)).

  (** The morphism of types of a path [X = Y] has the variable of [Δ.X] as its term. *)
  Lemma tymor_ext_tm {Δ : C} {X Y : Ty Δ} (e : X = Y)
    : cwf_ext_tm M (tymor Δ e).1 = cwf_total_el M Δ X.
  Proof. destruct e. exact (cwf_ext_tm_subst M _ @ total_tm_fmor_id M _ _). Qed.

  (** Terms of Π-types are equal, with their types, when their bodies are, along a path [A₂ = A₁]. *)
  Lemma pi_total_unlam (P : PiStr M) {Δ : C} {A1 A2 : Ty Δ} (e : A2 = A1)
    {B1 : Ty (cwf_ext M Δ A1)} {B2 : Ty (cwf_ext M Δ A2)}
    (c1 : cwf_tm M (Δ; pi_ty P A1 B1)) (c2 : cwf_tm M (Δ; pi_ty P A2 B2))
    (r : total_tm_fmor M (tymor Δ e).1 (B1; pi_unlam M P c1) = (B2; pi_unlam M P c2))
    : ((pi_ty P A1 B1; c1) : total_tm_ob M Δ) = (pi_ty P A2 B2; c2).
  Proof.
    destruct e. rewrite (total_tm_fmor_id M) in r.
    assert (eB : B1 = B2) by exact r..1. destruct eB.
    assert (k : pi_unlam M P c1 = pi_unlam M P c2).
    { refine (_ @ r..2).
      exact (ap (fun z => transport (fun B => cwf_tm M (cwf_ext M Δ A2; B)) z (pi_unlam M P c1))
               (path_ishprop idpath r..1)). }
    apply (equiv_inj (pi_unlam M P)) in k. destruct k. reflexivity.
  Qed.

End Generic.

Section Eval.

  Context `{Funext} {C : PreCategory} (M : CwF C) (P : PiStr M) {Γ : C} (A : cwf_ty M Γ)
    (B : cwf_ty M (cwf_ext M Γ A)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation Π := (pi_ty P A B).
  Local Notation pA := (cwf_p M Γ A).
  Local Notation pP := (cwf_p M Γ (pi_ty P A B)).
  (** [Γ.A.Π[p]] and [Γ.Π.A[p]], with their projections. *)
  Local Notation ΓAP := (cwf_ext M (cwf_ext M Γ A) (ty_subst Ty pA Π)).
  Local Notation ΓPA := (cwf_ext M (cwf_ext M Γ Π) (ty_subst Ty pP A)).
  Local Notation p1 := (cwf_p M (cwf_ext M Γ A) (ty_subst Ty pA Π)).
  Local Notation p2 := (cwf_p M (cwf_ext M Γ Π) (ty_subst Ty pP A)).

  (** * 1. The swap [Γ.A.Π[p] ≅ Γ.Π.A[p]] *)

  (** [A[p][p] = A[p][p⁺]] over [Γ.A.Π[p]]. *)
  Definition swap_path
    : ty_subst Ty p1 (ty_subst Ty pA A) = ty_subst Ty (cwf_weaken M pA Π) (ty_subst Ty pP A)
    := (ty_subst_comp Ty p1 pA A)^ @ ap (fun w => ty_subst Ty w A) (cwf_p_weaken M pA Π)^
       @ ty_subst_comp Ty (cwf_weaken M pA Π) pP A.

  (** [Π[p][p] = Π[p][p⁺]] over [Γ.Π.A[p]]. *)
  Definition swap_back_path
    : ty_subst Ty p2 (ty_subst Ty pP Π) = ty_subst Ty (cwf_weaken M pP A) (ty_subst Ty pA Π)
    := (ty_subst_comp Ty p2 pP Π)^ @ ap (fun w => ty_subst Ty w Π) (cwf_p_weaken M pP A)^
       @ ty_subst_comp Ty (cwf_weaken M pP A) pA Π.

  (** [⟨p⁺, q[p]⟩ : Γ.A.Π[p] -> Γ.Π.A[p]]. *)
  Definition pi_swap : hom ΓAP ΓPA
    := cwf_pair M (cwf_weaken M pA Π)
         (transport (fun X => Tm (ΓAP; X)) swap_path (tm_subst Ty Tm p1 (cwf_q M Γ A))).

  (** [⟨p⁺, q[p]⟩ : Γ.Π.A[p] -> Γ.A.Π[p]]. *)
  Definition pi_swap_back : hom ΓPA ΓAP
    := cwf_pair M (cwf_weaken M pP A)
         (transport (fun X => Tm (ΓPA; X)) swap_back_path (tm_subst Ty Tm p2 (cwf_q M Γ Π))).

  Example pi_swap_def
    : pi_swap
      = cwf_pair M (cwf_weaken M pA Π)
          (transport (fun X => Tm (ΓAP; X)) swap_path (tm_subst Ty Tm p1 (cwf_q M Γ A)))
    := idpath.

  Example pi_swap_back_def
    : pi_swap_back
      = cwf_pair M (cwf_weaken M pP A)
          (transport (fun X => Tm (ΓPA; X)) swap_back_path (tm_subst Ty Tm p2 (cwf_q M Γ Π)))
    := idpath.

  (** [σ · p⁺ = p] and [σ⁻¹ · p⁺ = p]. *)
  Lemma pi_swap_weaken : cat_comp pi_swap (cwf_weaken M pP A) = p1.
  Proof.
    apply path_cwf_ext.
    - rewrite assoc', (cwf_p_weaken M), assoc, (cwf_p_pair M). exact (cwf_p_weaken M _ _).
    - rewrite (cwf_ext_tm_weaken_comp M), (cwf_ext_tm_pair M), (total_transport_fwd M).
      exact (cwf_ext_tm_subst M _)^.
  Qed.

  Lemma pi_swap_back_weaken : cat_comp pi_swap_back (cwf_weaken M pA Π) = p2.
  Proof.
    apply path_cwf_ext.
    - rewrite assoc', (cwf_p_weaken M), assoc, (cwf_p_pair M). exact (cwf_p_weaken M _ _).
    - rewrite (cwf_ext_tm_weaken_comp M), (cwf_ext_tm_pair M), (total_transport_fwd M).
      exact (cwf_ext_tm_subst M _)^.
  Qed.

  (** [σ] is an isomorphism, with inverse [σ⁻¹ = ⟨p⁺, q[p]⟩]. *)
  Lemma pi_swap_back_swap : cat_comp pi_swap_back pi_swap = cat_id ΓPA.
  Proof.
    apply path_cwf_ext.
    - rewrite assoc', (cwf_p_pair M), pi_swap_back_weaken. exact (id_left _)^.
    - rewrite (cwf_ext_tm_comp M), (cwf_ext_tm_pair M), (total_transport_fwd M).
      change (total_tm_fmor M pi_swap_back (total_tm_fmor M p1 (cwf_total_el M Γ A)) = cwf_ext_tm M (cat_id ΓPA)).
      refine ((total_tm_fmor_comp M p1 pi_swap_back _)^ @ _).
      rewrite <- (cwf_ext_tm_subst M (cat_comp pi_swap_back p1)).
      unfold pi_swap_back at 1. rewrite (cwf_p_pair M), (cwf_ext_tm_weaken M).
      refine (_ @ (cwf_ext_tm_subst M _)^). exact (total_tm_fmor_id M _ _)^.
  Qed.

  Lemma pi_swap_swap_back : cat_comp pi_swap pi_swap_back = cat_id ΓAP.
  Proof.
    apply path_cwf_ext.
    - rewrite assoc', (cwf_p_pair M), pi_swap_weaken. exact (id_left _)^.
    - rewrite (cwf_ext_tm_comp M), (cwf_ext_tm_pair M), (total_transport_fwd M).
      change (total_tm_fmor M pi_swap (total_tm_fmor M p2 (cwf_total_el M Γ Π)) = cwf_ext_tm M (cat_id ΓAP)).
      refine ((total_tm_fmor_comp M p2 pi_swap _)^ @ _).
      rewrite <- (cwf_ext_tm_subst M (cat_comp pi_swap p2)).
      unfold pi_swap at 1. rewrite (cwf_p_pair M), (cwf_ext_tm_weaken M).
      refine (_ @ (cwf_ext_tm_subst M _)^). exact (total_tm_fmor_id M _ _)^.
  Qed.

  (** * 2. The evaluation map *)

  (** The variable [q] of [Γ.Π], a term of [Π(A[p], B[p⁺])]. *)
  Definition pi_var : Tm (cwf_ext M Γ Π; pi_ty P (ty_subst Ty pP A) (ty_subst Ty (cwf_weaken M pP A) B))
    := transport (fun X => Tm (cwf_ext M Γ Π; X)) (pi_ty_subst M P Γ _ pP A B) (cwf_q M Γ Π).

  Example pi_var_def
    : pi_var = transport (fun X => Tm (cwf_ext M Γ Π; X)) (pi_ty_subst M P Γ _ pP A B) (cwf_q M Γ Π)
    := idpath.

  (** The generic application [⟨p⁺, λ⁻¹(q)⟩ : Γ.Π.A[p] -> Γ.A.B]. *)
  Definition pi_gen_app : hom ΓPA (cwf_ext M (cwf_ext M Γ A) B)
    := cwf_pair M (cwf_weaken M pP A) (pi_unlam M P pi_var).

  Example pi_gen_app_def
    : pi_gen_app = cwf_pair M (cwf_weaken M pP A) (pi_unlam M P pi_var)
    := idpath.

  (** [ev = σ · ⟨p⁺, λ⁻¹(q)⟩ : Γ.A.Π[p] -> Γ.A.B], over [Γ.A]. *)
  Definition pi_ev : ty_hom M (cwf_ext M Γ A) (ty_subst Ty pA Π) B
    := (cat_comp pi_swap pi_gen_app;
        assoc' _ _ _ @ ap (cat_comp pi_swap) (cwf_p_pair M _ _) @ pi_swap_weaken).

  Example pi_ev_mor : pi_ev.1 = cat_comp pi_swap pi_gen_app := idpath.

  (** The term of [ev] is [λ⁻¹(q)[σ]]. *)
  Lemma pi_ev_tm
    : cwf_ext_tm M pi_ev.1
      = total_tm_fmor M pi_swap (ty_subst Ty (cwf_weaken M pP A) B; pi_unlam M P pi_var).
  Proof. exact (cwf_ext_tm_comp M _ _ @ ap (total_tm_fmor M pi_swap) (cwf_ext_tm_pair M _ _)). Qed.

  (** * 3. Lemma 4.23 *)

  Section Endo.

    Context (f : ty_hom M Γ Π Π).

    Local Notation tymor Δ e := (iso_mor (idtoiso (C := ty_precategory M Δ) e)).

    (** [A[p] = A[p][f]], as [f] preserves [p]. *)
    Definition endo_path : ty_subst Ty pP A = ty_subst Ty f.1 (ty_subst Ty pP A)
      := ap (fun w => ty_subst Ty w A) f.2^ @ ty_subst_comp Ty f.1 pP A.

    Example endo_path_def
      : endo_path = ap (fun w => ty_subst Ty w A) f.2^ @ ty_subst_comp Ty f.1 pP A
      := idpath.

    (** [σ⁻¹ · f[p] · σ = f⁺], along [endo_path]. *)
    Lemma pi_swap_natural
      : cat_comp (cat_comp pi_swap_back (ty_subst_hom M pA f).1) pi_swap
        = cat_comp (tymor _ endo_path).1 (cwf_weaken M f.1 (ty_subst Ty pP A)).
    Proof.
      apply path_cwf_ext.
      - rewrite assoc', (cwf_p_pair M), assoc', (ty_subst_hom_weaken M), assoc, pi_swap_back_weaken.
        rewrite assoc', (cwf_p_weaken M), assoc, (tymor _ endo_path).2. reflexivity.
      - rewrite (cwf_ext_tm_weaken_comp M), tymor_ext_tm.
        rewrite (cwf_ext_tm_comp M), (cwf_ext_tm_pair M), (total_transport_fwd M).
        change (total_tm_fmor M (cat_comp pi_swap_back (ty_subst_hom M pA f).1)
                  (total_tm_fmor M p1 (cwf_total_el M Γ A))
                = cwf_total_el M (cwf_ext M Γ Π) (ty_subst Ty pP A)).
        rewrite <- (total_tm_fmor_comp M), assoc', (ty_subst_hom M pA f).2.
        unfold pi_swap_back at 1.
        rewrite (cwf_p_pair M), <- (cwf_ext_tm_subst M), (cwf_ext_tm_weaken M). reflexivity.
    Qed.

    (** Lemma 4.23: if [ev ∘ T(p)(f) = ev], then [f] is the identity. *)
    Theorem pi_ev_endo_id
      : ty_comp M (cwf_ext M Γ A) (ty_subst_hom M pA f) pi_ev = pi_ev -> f = ty_id M Γ Π.
    Proof.
      intro hf.
      (* Conjugating by the swap, [f⁺ · ⟨p⁺, λ⁻¹(q)⟩ = ⟨p⁺, λ⁻¹(q)⟩]. *)
      assert (hK : cat_comp (cat_comp (tymor _ endo_path).1 (cwf_weaken M f.1 (ty_subst Ty pP A)))
                     pi_gen_app
                   = pi_gen_app).
      { rewrite <- pi_swap_natural.
        assert (hf1 : cat_comp (ty_subst_hom M pA f).1 (cat_comp pi_swap pi_gen_app)
                      = cat_comp pi_swap pi_gen_app) by exact (ap pr1 hf).
        rewrite !assoc', hf1, assoc, pi_swap_back_swap. exact (id_left _). }
      apply path_ext_over. apply path_cwf_ext.
      { exact (f.2 @ (id_left _)^). }
      (* The variable [q[f]] of [Γ.Π] is [q], as [λ⁻¹(q[f]) = λ⁻¹(q)[f⁺] = λ⁻¹(q)]. *)
      rewrite !(cwf_ext_tm_subst M), (total_tm_fmor_id M).
      assert (ev0 : ((pi_ty P (ty_subst Ty pP A) (ty_subst Ty (cwf_weaken M pP A) B); pi_var)
                      : total_tm_ob M (cwf_ext M Γ Π))
                    = cwf_total_el M Γ Π)
        by exact (total_transport_fwd M (pi_ty_subst M P Γ _ pP A B) (cwf_q M Γ Π)).
      rewrite <- ev0.
      change (total_tm_fmor M f.1
                (pi_ty P (ty_subst Ty pP A) (ty_subst Ty (cwf_weaken M pP A) B); pi_var))
        with ((ty_subst Ty f.1 (pi_ty P (ty_subst Ty pP A) (ty_subst Ty (cwf_weaken M pP A) B));
               tm_subst Ty Tm f.1 pi_var) : total_tm_ob M (cwf_ext M Γ Π)).
      rewrite <- (total_transport_fwd M (pi_ty_subst M P _ _ f.1 _ _) (tm_subst Ty Tm f.1 pi_var)).
      apply (pi_total_unlam M P endo_path).
      change (transport (fun B'' : Ty (cwf_ext M Γ Π) => Tm (cwf_ext M Γ Π; B''))
                (pi_ty_subst M P (cwf_ext M Γ Π) (cwf_ext M Γ Π) f.1 (ty_subst Ty pP A)
                   (ty_subst Ty (cwf_weaken M pP A) B))
                (tm_subst Ty Tm f.1 pi_var))
        with (pi_tm_subst M P f.1 pi_var).
      rewrite (pi_unlam_subst M P).
      change (total_tm_fmor M (tymor (cwf_ext M Γ Π) endo_path).1
                (total_tm_fmor M (cwf_weaken M f.1 (ty_subst Ty pP A))
                   (ty_subst Ty (cwf_weaken M pP A) B; pi_unlam M P pi_var))
              = (ty_subst Ty (cwf_weaken M pP A) B; pi_unlam M P pi_var)).
      rewrite <- (total_tm_fmor_comp M).
      rewrite <- (cwf_ext_tm_pair M (cwf_weaken M pP A) (pi_unlam M P pi_var)).
      rewrite <- (cwf_ext_tm_comp M). exact (ap (cwf_ext_tm M) hK).
    Qed.

  End Endo.

End Eval.
