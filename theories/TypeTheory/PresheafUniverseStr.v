(** The Hofmann–Streicher universe as a universe of the presheaf model.
    Over a universe [(U, El)] of sets, presheaves on [K] form a category
    with families ([PresheafCwF]); its types have codes in [U]. The
    lifted presheaf of a smaller universe [(U0, El0)] becomes a type of
    that model, and its generic family a decoding, once [U] has codes
    for the sets the two are built from: a code [uu c] for the small
    presheaves on the slice over [c], and a code [l0 a] for each small
    code [a]. These are hypotheses, as the presheaf model's codes are.
    The universe type in [Γ] is [uu] at every element, acted on by the
    lifted presheaf. Its terms in [Γ] are the maps [Γ → U] of presheaves,
    so they classify the small families over [Γ], and the decoding of a
    code is the generic family along its map, lifted to codes in [U].
    The decoding commutes with substitution by the naturality of the
    classification.

    Original over PresheafUniverseClassify and CwFUniverse, following
    Hofmann and Streicher, "Lifting Grothendieck universes" (unpublished
    note, spring 1997), p. 2: the universe [U] with [El] over it, and
    small families over [F] classified by the maps [F → U]. The note
    gives no universe structure in a category with families; this one
    is the Tarski universe of CwFUniverse.

    Contents:
    1. Small families as families of codes in [U]
    2. The universe type
    3. Codes in [Γ] are maps into the lifted presheaf
    4. The universe structure

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverse, PresheafTypes, PresheafTerms,
    PresheafCwF, PresheafUniverse, PresheafUniverseClassify; Categories
    Category, Functor, NaturalTransformation, FunctorCategory, Presheaf,
    Elements, Yoneda; Hierarchy Operations, Notations; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  Presheaf Elements Yoneda.
From Quince.TypeTheory Require Import CwF CwFUniverse PresheafTypes PresheafTerms PresheafCwF
  PresheafUniverse PresheafUniverseClassify.

Section LiftedUniverse.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet) (U : HSet) (El : U -> HSet).

  (** * 1. Small families as families of codes in [U] *)

  Context (l0 : U0 -> U) (e_l0 : forall a : U0, El (l0 a) <~> El0 a).

  (** A presheaf of small codes, with each code [a] replaced by [l0 a]. *)
  Definition codepsh_lift {D : PreCategory} (A : CodePsh U0 El0 D) : CodePsh U El D.
  Proof.
    srefine (Build_CodePsh U El D (fun a => l0 (cpsh_ob A a))
               (fun a b f x => (e_l0 _)^-1 (cpsh_mor A f (e_l0 _ x))) _ _).
    - intros a x. exact (ap (e_l0 _)^-1 (cpsh_id A a _) @ eissect (e_l0 _) x).
    - intros a b c f g x.
      refine (ap (e_l0 _)^-1 (cpsh_comp A f g _) @ _).
      exact (ap (fun y => (e_l0 _)^-1 (cpsh_mor A g y)) (eisretr (e_l0 _) _)^).
  Defined. (* data: the decoding computes by it *)

  Example codepsh_lift_ob {D : PreCategory} (A : CodePsh U0 El0 D) (a : D)
    : cpsh_ob (codepsh_lift A) a = l0 (cpsh_ob A a) := idpath.

  Lemma codepsh_lift_pre {D' D : PreCategory} (F : Functor D' D) (A : CodePsh U0 El0 D)
    : codepsh_lift (codepsh_pre U0 El0 F A) = codepsh_pre U El F (codepsh_lift A).
  Proof.
    unshelve refine (path_codepsh U El (codepsh_lift (codepsh_pre U0 El0 F A))
      (codepsh_pre U El F (codepsh_lift A)) idpath _). intros a b f x. reflexivity.
  Qed.

  (** * 2. The universe type *)

  Context (K : PreCategory) (uu : K -> U) (e_uu : forall c : K, El (uu c) <~> hs_ob U0 El0 K c).

  Local Notation Psh := (Functor (opposite K) hset_precategory).
  Local Notation hs_presheaf := (hs_presheaf U0 El0 K).
  Local Notation hs_mor := (hs_mor U0 El0 K).

  (** The lifted presheaf, carried to the codes [uu]. *)
  Definition hs_code_mor {c d : opposite K} (f : hom c d) (x : El (uu c)) : El (uu d)
    := (e_uu d)^-1 (hs_mor f (e_uu c x)).

  Definition hs_codes : CodePsh U El (opposite K).
  Proof.
    snapply (Build_CodePsh U El (opposite K) uu (fun c d f => hs_code_mor f)).
    - intros c x. unfold hs_code_mor.
      exact (ap (e_uu c)^-1 (ap10 (hs_mor_id U0 El0 K c) (e_uu c x)) @ eissect _ x).
    - intros a b c f g x. unfold hs_code_mor.
      refine (ap (e_uu c)^-1 (ap10 (hs_mor_comp U0 El0 K a b c f g) (e_uu a x)) @ _).
      exact (ap (fun y => (e_uu c)^-1 (hs_mor g y)) (eisretr (e_uu b) _)^).
  Defined. (* data: the universe type computes by it *)

  (** The universe type in [Γ]: [uu c] at every [(c; ρ)]. *)
  Definition hs_univ_ty (Γ : Psh) : CodePsh U El (elements Γ)
    := codepsh_pre U El (elements_forget Γ) hs_codes.

  Example hs_univ_ty_ob (Γ : Psh) (c : K) (ρ : Γ c) : cpsh_ob (hs_univ_ty Γ) (c; ρ) = uu c
    := idpath.

  Lemma hs_univ_ty_subst {Γ Δ : Psh} (s : NatTrans Δ Γ)
    : psh_ty_mor U El K s (hs_univ_ty Γ) = hs_univ_ty Δ.
  Proof.
    unshelve refine (path_codepsh U El (psh_ty_mor U El K s (hs_univ_ty Γ)) (hs_univ_ty Δ)
      idpath _). intros a b f x. reflexivity.
  Qed.

  (** * 3. Codes in [Γ] are maps into the lifted presheaf *)

  Definition hs_tm_nat {Γ : Psh} (M : PshTm U El K Γ (hs_univ_ty Γ)) : NatTrans Γ hs_presheaf.
  Proof.
    snapply (Build_NatTrans _ _ Γ hs_presheaf (fun c ρ => e_uu c (M.1 (c; ρ)))).
    intros c d u. apply path_forall; intro ρ.
    exact (ap (e_uu d) (M.2 (c; ρ) (d; fmor Γ u ρ) (u; idpath))^ @ eisretr _ _).
  Defined. (* data: the decoding computes by it *)

  Example hs_tm_nat_value {Γ : Psh} (M : PshTm U El K Γ (hs_univ_ty Γ)) (c : K) (ρ : Γ c)
    : hs_tm_nat M c ρ = e_uu c (M.1 (c; ρ)) := idpath.

  Definition hs_nat_tm {Γ : Psh} (τ : NatTrans Γ hs_presheaf) : PshTm U El K Γ (hs_univ_ty Γ).
  Proof.
    exists (fun a => (e_uu a.1)^-1 (τ a.1 a.2)).
    intros a b f. cbn. unfold hs_code_mor. apply ap.
    refine (ap (hs_mor f.1) (eisretr _ _) @ _).
    exact ((ap10 (nt_natural τ f.1) a.2)^ @ ap (τ b.1) f.2).
  Defined. (* data: the inverse of hs_tm_nat *)

  Theorem hs_tm_equiv (Γ : Psh) : PshTm U El K Γ (hs_univ_ty Γ) <~> NatTrans Γ hs_presheaf.
  Proof.
    refine (equiv_adjointify hs_tm_nat hs_nat_tm _ _).
    - intro τ. apply path_nattrans; intro c. apply path_forall; intro ρ. exact (eisretr _ _).
    - intro M. apply path_pshtm; intro a. exact (eissect _ _).
  Defined. (* data: an equivalence, applied as hs_tm_nat *)

  (** Codes in [Γ] are the small families over [Γ]. *)
  Definition hs_univ_codes (Γ : Psh)
    : PshTm U El K Γ (hs_univ_ty Γ) <~> CodePsh U0 El0 (elements Γ)
    := (hs_classify U0 El0 K Γ)^-1 oE hs_tm_equiv Γ.

  Example hs_univ_codes_apply (Γ : Psh) (M : PshTm U El K Γ (hs_univ_ty Γ))
    : hs_univ_codes Γ M = hs_unchar U0 El0 K Γ (hs_tm_nat M) := idpath.

  (** * 4. The universe structure *)

  (** [El a]: the small family [a] names, with codes in [U]. *)
  Definition hs_univ_el {Γ : Psh} (M : PshTm U El K Γ (hs_univ_ty Γ)) : CodePsh U El (elements Γ)
    := codepsh_lift (hs_unchar U0 El0 K Γ (hs_tm_nat M)).

  Example hs_univ_el_ob {Γ : Psh} (M : PshTm U El K Γ (hs_univ_ty Γ)) (c : opposite K)
    (ρ : Γ c)
    : cpsh_ob (hs_univ_el M) (c; ρ) = l0 (cpsh_ob (e_uu c (M.1 (c; ρ))) (c; cat_id c))
    := idpath.

  (** The generic family along [σ] followed by [τ]. *)
  Lemma hs_unchar_subst {Γ Δ : Psh} (s : NatTrans Δ Γ) (τ : NatTrans Γ hs_presheaf)
    : codepsh_pre U0 El0 (elements_on_nattrans s) (hs_unchar U0 El0 K Γ τ)
      = hs_unchar U0 El0 K Δ (nattrans_comp s τ).
  Proof.
    refine ((hs_unchar_char U0 El0 K Δ _)^ @ ap (hs_unchar U0 El0 K Δ) _).
    exact (hs_char_subst U0 El0 K s _ @ ap (nattrans_comp s) (eisretr (hs_classify U0 El0 K Γ) τ)).
  Qed.

  Lemma hs_tm_nat_subst {Γ Δ : Psh} (s : NatTrans Δ Γ) (M : PshTm U El K Γ (hs_univ_ty Γ))
    (e : psh_ty_mor U El K s (hs_univ_ty Γ) = hs_univ_ty Δ)
    : hs_tm_nat (transport (PshTm U El K Δ) e (pshtm_pre U El K s M))
      = nattrans_comp s (hs_tm_nat M).
  Proof.
    apply path_nattrans; intro c. apply path_forall; intro ρ. cbn. apply ap.
    exact (pshtm_transport_value U El K idmap e (pshtm_pre U El K s M) (c; ρ) idpath).
  Qed.

  Lemma hs_univ_el_subst {Γ Δ : Psh} (s : NatTrans Δ Γ) (M : PshTm U El K Γ (hs_univ_ty Γ))
    (e : psh_ty_mor U El K s (hs_univ_ty Γ) = hs_univ_ty Δ)
    : psh_ty_mor U El K s (hs_univ_el M)
      = hs_univ_el (transport (PshTm U El K Δ) e (pshtm_pre U El K s M)).
  Proof.
    unfold hs_univ_el.
    refine ((codepsh_lift_pre _ _)^ @ ap codepsh_lift _).
    exact (hs_unchar_subst s _ @ ap (hs_unchar U0 El0 K Δ) (hs_tm_nat_subst s M e)^).
  Qed.

  (** The Hofmann–Streicher universe of the presheaf model. *)
  Definition hs_univ : UnivStr (psh_cwf U El K)
    := @Build_UnivStr _ _ (psh_cwf U El K) hs_univ_ty (fun Γ Δ s => hs_univ_ty_subst s)
         (fun Γ M => hs_univ_el M) (fun Γ Δ s M => hs_univ_el_subst s M _).

  Example hs_univ_el_compute {Γ : Psh} (M : PshTm U El K Γ (hs_univ_ty Γ))
    : univ_el hs_univ M = codepsh_lift (hs_unchar U0 El0 K Γ (hs_tm_nat M)) := idpath.

End LiftedUniverse.
