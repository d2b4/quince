(** The presheaf model of dependent type theory. Over a universe
    [(U, El)] of sets and a precategory [K], the presheaves on [K] form
    a category with families: types and terms are those of
    [PresheafTypes] and [PresheafTerms], the empty context is the
    terminal presheaf, and the comprehension [Γ.A] of a type [A] in [Γ]
    is the presheaf of pairs [(ρ, x)] with [ρ] in [Γ I] and [x] in
    [El (A (I, ρ))], acted on componentwise. Its projection [p] forgets
    [x], its variable [q] is [x], and substitution extension [⟨σ, M⟩]
    sends [δ] to [(σ δ, M δ)].

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, section 4.1 (page 45): the
    presheaf [Γ.σ], the projection [p(σ)], the variable [v_σ] and
    [⟨f, M⟩_σ]; "the verifications are straightforward expansions of
    the definitions" there, carried out here.

    Contents:
    1. Comprehension
    2. The projection and the variable
    3. Substitution extension
    4. The category with families

    Layer: TypeTheory.
    Dependencies: CwF, PresheafTypes, PresheafTerms; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements;
    Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafTerms.

Section PresheafModel.

  Context `{Funext} (U : HSet) (El : U -> HSet) (K : PreCategory).

  Local Notation PSh := (presheaf_precategory K).
  Local Notation Ty := (psh_ty U El K).
  Local Notation Tm := (psh_tm U El K).
  Local Notation Psh := (Functor (opposite K) hset_precategory).

  (** * 1. Comprehension *)

  (** The action of [A] along [u], landing at any element equal to [Γ u ρ]. *)
  Lemma cpsh_mor_along {Γ : Psh} (A : CodePsh U El (elements Γ)) {I J : opposite K}
    (u : hom I J) (ρ : Γ I) {ρ' : Γ J} (e : fmor Γ u ρ = ρ') (x : El (cpsh_ob A (I; ρ)))
    : transport (fun r => El (cpsh_ob A (J; r))) e
        (cpsh_mor A ((u; idpath) : hom (I; ρ) (J; fmor Γ u ρ)) x)
      = cpsh_mor A ((u; e) : hom (I; ρ) (J; ρ')) x.
  Proof. destruct e. reflexivity. Qed.

  Definition psh_ext_ob (Γ : Psh) (A : CodePsh U El (elements Γ)) (I : opposite K) : HSet
    := Build_HSet {ρ : Γ I & El (cpsh_ob A (I; ρ))}.

  Definition psh_ext_mor (Γ : Psh) (A : CodePsh U El (elements Γ)) {I J : opposite K}
    (u : hom I J) : psh_ext_ob Γ A I -> psh_ext_ob Γ A J
    := fun z => (fmor Γ u z.1; cpsh_mor A ((u; idpath) : hom (I; z.1) (J; fmor Γ u z.1)) z.2).

  Definition psh_ext (Γ : Psh) (A : CodePsh U El (elements Γ)) : Psh.
  Proof.
    srefine (Build_Functor (opposite K) hset_precategory (psh_ext_ob Γ A)
               (fun I J u => psh_ext_mor Γ A u) _ _).
    - intro I. apply path_forall; intros [ρ x].
      snapply path_sigma; [exact (ap10 (fmor_id Γ I) ρ) |].
      refine (cpsh_mor_along A _ ρ _ x @ _).
      refine (_ @ cpsh_id A (I; ρ) x). apply (ap (fun g => cpsh_mor A g x)).
      apply path_elem_mor. reflexivity.
    - intros I J L u v. apply path_forall; intros [ρ x].
      snapply path_sigma; [exact (ap10 (fmor_comp Γ u v) ρ) |].
      refine (cpsh_mor_along A _ ρ _ x @ _).
      refine (_ @ cpsh_comp A _ _ x). apply (ap (fun g => cpsh_mor A g x)).
      apply path_elem_mor. reflexivity.
  Defined. (* data: the comprehension is computed with *)

  Example psh_ext_fmor (Γ : Psh) (A : CodePsh U El (elements Γ)) {I J : opposite K}
    (u : hom I J) (ρ : Γ I) (x : El (cpsh_ob A (I; ρ)))
    : (@fmor _ _ (psh_ext Γ A) I J u (ρ; x)).1 = fmor Γ u ρ := idpath.

  (** * 2. The projection and the variable *)

  Definition psh_p (Γ : Psh) (A : CodePsh U El (elements Γ)) : NatTrans (psh_ext Γ A) Γ
    := Build_NatTrans _ _ (psh_ext Γ A) Γ (fun I z => z.1) (fun I J u => idpath).

  Definition psh_q (Γ : Psh) (A : CodePsh U El (elements Γ))
    : PshTm U El K (psh_ext Γ A) (psh_ty_mor U El K (psh_p Γ A) A).
  Proof.
    exists (fun a : elements (psh_ext Γ A) => a.2.2).
    intros a [J [ρ' x']] [u e]. refine (_ @ e..2).
    refine (_ @ (cpsh_mor_along A u a.2.1 e..1 a.2.2)^).
    apply (ap (fun g => cpsh_mor A g a.2.2)). apply path_elem_mor. reflexivity.
  Defined. (* data: the variable is computed with *)

  Example psh_q_value (Γ : Psh) (A : CodePsh U El (elements Γ)) (I : K) (ρ : Γ I)
    (x : El (cpsh_ob A (I; ρ)))
    : (psh_q Γ A).1 (I; (ρ; x)) = x := idpath.

  (** * 3. Substitution extension *)

  (** [⟨σ, M⟩ : Δ -> Γ.A]. *)
  Definition psh_pair {Γ Δ : Psh} (A : CodePsh U El (elements Γ)) (σ : NatTrans Δ Γ)
    (M : PshTm U El K Δ (psh_ty_mor U El K σ A))
    : NatTrans Δ (psh_ext Γ A).
  Proof.
    snapply (Build_NatTrans _ _ Δ (psh_ext Γ A) (fun I δ => (σ I δ; M.1 (I; δ)))).
    intros I J u. apply path_forall; intro δ. symmetry.
    snapply path_sigma; [exact (ap10 (nt_natural σ u) δ)^ |].
    refine (cpsh_mor_along A u (σ I δ) _ (M.1 (I; δ)) @ _).
    refine (_ @ M.2 (I; δ) (J; fmor Δ u δ) (u; idpath)).
    apply (ap (fun g => cpsh_mor A g (M.1 (I; δ)))). apply path_elem_mor. reflexivity.
  Defined. (* data: substitution extension is pairing *)

  Example psh_pair_component {Γ Δ : Psh} (A : CodePsh U El (elements Γ)) (σ : NatTrans Δ Γ)
    (M : PshTm U El K Δ (psh_ty_mor U El K σ A)) (I : K) (δ : Δ I)
    : psh_pair A σ M I δ = (σ I δ; M.1 (I; δ)) := idpath.

  (** * 4. The category with families *)

  Lemma isequiv_psh_ext_map (Γ : PSh) (A : Ty Γ) (Δ : PSh)
    : IsEquiv (cwf_ext_map Ty Tm (A := A) (psh_p Γ A) (psh_q Γ A) Δ).
  Proof.
    snapply (isequiv_adjointify _ (fun sM => psh_pair A sM.1 sM.2)).
    - intros [σ M].
      snapply path_sigma.
      + apply path_nattrans. intro I. reflexivity.
      + apply path_pshtm. intro a.
        match goal with
        | |- (transport _ ?p ?N).1 a = _ =>
            refine (pshtm_transport_value U El K (fun s => ty_subst Ty s A) p N a idpath @ _)
        end.
        unfold cwf_ext_map; cbn.
        match goal with
        | |- transport _ _ ((transport _ ?p ?N).1 a) = _ =>
            exact (pshtm_transport_value U El K idmap p N a idpath)
        end.
    - intro u. apply path_nattrans. intro I. apply path_forall; intro δ. cbn.
      match goal with
      | |- (_; (transport _ ?p ?N).1 ?b) = _ =>
          exact (ap (fun v => ((u I δ).1; v)) (pshtm_transport_value U El K idmap p N b idpath))
      end.
  Defined. (* computes: substitution extension is psh_pair *)

  Definition psh_cwf : CwF PSh
    := Build_CwF _ PSh Ty Tm (terminal_presheaf K) (isterminal_presheaf K) psh_ext psh_p psh_q
         isequiv_psh_ext_map.

  Example psh_cwf_ext (Γ : PSh) (A : Ty Γ) (I : K)
    : cwf_ext psh_cwf Γ A I = psh_ext_ob Γ A I := idpath.

  (** Substitution extension is pairing. *)
  Example psh_cwf_pair {Γ Δ : PSh} (A : Ty Γ) (σ : NatTrans Δ Γ) (M : Tm (Δ; ty_subst Ty σ A))
    (I : K) (δ : Δ I)
    : cwf_pair psh_cwf σ M I δ = (σ I δ; M.1 (I; δ)) := idpath.

  Example psh_cwf_q {Γ : PSh} (A : Ty Γ) (I : K) (ρ : Γ I) (x : El (cpsh_ob A (I; ρ)))
    : (cwf_q psh_cwf Γ A).1 (I; (ρ; x)) = x := idpath.

End PresheafModel.
