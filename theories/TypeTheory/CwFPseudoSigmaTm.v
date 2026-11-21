(** Pseudo cwf-morphisms on sections, and the projections and pairs of
    terms under [s_{A,B}]. For a pseudo cwf-morphism [(F, σ)] from [M]
    to [N], [F⟨u, b⟩ · ρ = ⟨Fu, θ⁻¹(σb)⟩] follows from the composition
    law of [θ], and [F⟨id, a⟩ · ρ = ⟨id, σa⟩] from the composition and
    unit laws. With both cwfs carrying Σ-structures, the isomorphism
    [s_{A,B} : σ(Σ(A, B)) ≅ Σ(σA, σB[ρ⁻¹])] of [CwFPseudoSigma] carries
    the term [σc] to a term [c'] with [fst c' = σ(fst c)] and [snd c']
    equal to [θ⁻¹(σ(snd c))], as terms with their types, and carries
    [σ⟨a, b⟩] to [⟨σa, b'⟩] for each [b'] equal to [θ⁻¹(σb)] in the
    same sense. Original, following Castellan, Clairambault and Dybjer,
    "Categories with families: unityped, simply typed, dependently
    typed", arXiv 1904.00827v2, Proposition 8 (page 37), which states
    that under [s_{A,B}] "projections and pairs are preserved, modulo
    some transports (notably following [s_{A,B}], ...)", and refers the
    details to Clairambault and Dybjer's Proposition 3.5. The
    transports are stated here as equalities of terms with their types
    ([total_tm_ob]); that reading is this file's own.
    Contents:
    1. Moving terms along morphisms of types, with their types
    2. A pseudo cwf-morphism on sections
    3. Σ-pairs as substitutions
    4. Projections and pairs of terms under [s_{A,B}]
    Layer: TypeTheory.
    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso FullyFaithful.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTransport CwFTypeCat
  CwFTySubst CwFSigma CwFSigmaTotal CwFSigmaExt CwFPseudoMor CwFPseudoPreserves
  CwFPseudoSigma.

(** * 1. Moving terms along morphisms of types, with their types *)

Section Along.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).

  (** [f(a)] is the term [q[⟨id, a⟩ · f]]. *)
  Lemma tm_along_total {Γ : C} {A B : Ty Γ} (f : ty_hom M Γ A B) (a : Tm (Γ; A))
    : cwf_ext_tm M (cat_comp (cwf_inst M a) f.1) = ((B; tm_along M Γ f a) : TT Γ).
  Proof.
    unfold tm_along. cbn.
    refine (_ @ (total_transport_fwd M _ _)^).
    rewrite (transport_compose (fun X => Tm (Γ; X)) (fun t => ty_subst Ty t B)).
    refine (_ @ (total_transport_fwd M _ _)^).
    refine (_ @ (total_transport_fwd M _ _)^).
    exact (cwf_ext_tm_subst M _).
  Qed.

  (** [⟨id, f(a)⟩ = ⟨id, a⟩ · f]. *)
  Lemma tm_along_inst {Γ : C} {A B : Ty Γ} (f : ty_hom M Γ A B) (a : Tm (Γ; A))
    : cwf_inst M (tm_along M Γ f a) = cat_comp (cwf_inst M a) f.1.
  Proof.
    apply path_cwf_ext.
    - refine (cwf_p_inst M _ @ _ @ assoc _ _ _).
      exact ((cwf_p_inst M a)^ @ ap (cat_comp _) f.2^).
    - exact (cwf_ext_tm_inst M _ @ (tm_along_total f a)^).
  Qed.

  (** [f(a)[u] = f[u](a[u])], with the types. *)
  Lemma tm_along_subst_total {Γ Δ : C} (u : hom Δ Γ) {A B : Ty Γ} (f : ty_hom M Γ A B)
    (a : Tm (Γ; A))
    : total_tm_fmor M u ((B; tm_along M Γ f a) : TT Γ)
      = (ty_subst Ty u B; tm_along M Δ (ty_subst_hom M u f) (tm_subst Ty Tm u a)).
  Proof.
    refine (ap (total_tm_fmor M u) (tm_along_total f a)^ @ (cwf_ext_tm_comp M u _)^ @ _).
    refine (_ @ cwf_ext_tm_weaken_comp M u B _ @ tm_along_total _ _).
    apply ap.
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (cwf_inst_subst M u a) @ _).
    refine (assoc' _ _ _ @ _ @ assoc _ _ _).
    exact (ap (cat_comp _) (ty_subst_hom_weaken M u f)^).
  Qed.

  (** Along the morphism of a path of types, a term moves to itself. *)
  Lemma tm_along_idtoiso_total {Γ : C} {X Y : Ty Γ} (e : X = Y) (y : Tm (Γ; X))
    : ((Y; tm_along M Γ (iso_mor (idtoiso (C := ty_precategory M Γ) e)) y) : TT Γ) = (X; y).
  Proof. destruct e. exact (ap (fun t => (X; t)) (tm_along_id M Γ X y)). Qed.

  Example tm_along_idtoiso_idpath {Γ : C} (X : Ty Γ) (y : Tm (Γ; X))
    : tm_along M Γ (iso_mor (idtoiso (C := ty_precategory M Γ) (idpath X))) y
      = tm_along M Γ (ty_id M Γ X) y
    := idpath.

End Along.

(** * 2. A pseudo cwf-morphism on sections *)

Section Sections.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N)
    `{!IsPseudoCwFMor P}.

  Local Notation F := (pm_fun P).
  Local Notation TTN Γ := (total_tm_ob N (pm_fun P Γ)).

  (** [θ_{A,w}] for [w = id] moves a term to itself. *)
  Lemma pm_theta_unit_total {Γ : C} (A : cwf_ty M Γ) {w : hom Γ Γ} (e : cat_id Γ = w)
    (y : cwf_tm N (F Γ; ty_subst (cwf_ty N) (fmor F w) (pm_ty P A)))
    : ((pm_ty P (ty_subst (cwf_ty M) w A); tm_along N (F Γ) (iso_mor (pm_theta P w A)) y)
        : TTN Γ)
      = (ty_subst (cwf_ty N) (fmor F w) (pm_ty P A); y).
  Proof.
    destruct e. rewrite (pm_theta_unit P Γ A). exact (tm_along_idtoiso_total N _ y).
  Qed.

  (** Terms of [σB[Fv]] and [σB[Fu]], for [v = u], are equal when their images under [θ] are. *)
  Lemma pm_theta_move_total {Γ Δ : C} (B : cwf_ty M Δ) {v u : hom Γ Δ} (e : v = u)
    (y : cwf_tm N (F Γ; ty_subst (cwf_ty N) (fmor F v) (pm_ty P B)))
    (y' : cwf_tm N (F Γ; ty_subst (cwf_ty N) (fmor F u) (pm_ty P B)))
    (f : ((pm_ty P (ty_subst (cwf_ty M) v B); tm_along N (F Γ) (iso_mor (pm_theta P v B)) y)
           : TTN Γ)
         = (pm_ty P (ty_subst (cwf_ty M) u B); tm_along N (F Γ) (iso_mor (pm_theta P u B)) y'))
    : ((ty_subst (cwf_ty N) (fmor F v) (pm_ty P B); y) : TTN Γ)
      = (ty_subst (cwf_ty N) (fmor F u) (pm_ty P B); y').
  Proof.
    destruct e. apply (ap (fun t => (_; t))).
    exact (@equiv_inj _ _ (ty_iso_tm N _ (pm_theta P v B)) _ _ _
             (total_path_transport N idpath _ _ f)).
  Qed.

  (** The term of [Fu · ρ], [θ⁻¹(σq)[Fu]], carried by [θ_{A,u·p}] is [σ(q[u])]: the
      composition law of [θ] at [u] and [p]. *)
  Lemma pm_q_subst_total {Γ Δ : C} (A : cwf_ty M Γ) (u : hom Δ (cwf_ext M Γ A))
    : ((pm_ty P (ty_subst (cwf_ty M) (cat_comp u (cwf_p M Γ A)) A);
        tm_along N (F Δ) (iso_mor (pm_theta P (cat_comp u (cwf_p M Γ A)) A))
          (tm_along N (F Δ)
             (iso_mor (idtoiso (C := ty_precategory N (F Δ))
                         (pm_theta_comp_src P u (cwf_p M Γ A) A)))
             (tm_subst (cwf_ty N) (cwf_tm N) (fmor F u)
                ((ty_iso_tm N _ (pm_theta P (cwf_p M Γ A) A))^-1 (pm_tm P (cwf_q M Γ A))))))
        : TTN Δ)
      = (pm_ty P (ty_subst (cwf_ty M) u (ty_subst (cwf_ty M) (cwf_p M Γ A) A));
         pm_tm P (tm_subst (cwf_ty M) (cwf_tm M) u (cwf_q M Γ A))).
  Proof.
    rewrite <- (tm_along_comp N). rewrite (pm_theta_comp P). rewrite !(tm_along_comp N).
    refine (tm_along_idtoiso_total N _ _ @ _).
    apply ap. refine (_ @ pm_tm_subst P u _ (cwf_q M Γ A)).
    apply ap. refine ((total_path_transport N idpath _ _ _)^).
    refine (_ @ tm_along_subst_total N (fmor F u) _ _).
    exact (ap (fun t => total_tm_fmor N (fmor F u) (_; t))
             (eisretr (ty_iso_tm N _ (pm_theta P (cwf_p M Γ A) A)) _)^).
  Qed.

  (** [F⟨u, b⟩ · ρ = ⟨Fu, θ⁻¹(σb)⟩]. *)
  Theorem pm_pair_rho {Γ Δ : C} {B : cwf_ty M Δ} (u : hom Γ Δ)
    (b : cwf_tm M (Γ; ty_subst (cwf_ty M) u B))
    : cat_comp (fmor F (cwf_pair M u b)) (iso_mor (pm_rho P Δ B))
      = cwf_pair N (fmor F u) ((ty_iso_tm N _ (pm_theta P u B))^-1 (pm_tm P b)).
  Proof.
    apply (path_cwf_ext N).
    - refine (assoc' _ _ _ @ ap (cat_comp _) (pm_rho_p P Δ B) @ (fmor_comp F _ _)^ @ _).
      exact (ap (fmor F) (cwf_p_pair M u b) @ (cwf_p_pair N _ _)^).
    - refine (cwf_ext_tm_comp N _ _ @ ap (total_tm_fmor N _) (cwf_ext_tm_pair N _ _) @ _).
      refine ((tm_along_idtoiso_total N _ _)^ @ _).
      refine (_ @ (cwf_ext_tm_pair N _ _)^).
      apply (pm_theta_move_total B (cwf_p_pair M u b)).
      refine (pm_q_subst_total B (cwf_pair M u b) @ _).
      refine (ap (fun z : total_tm_ob M Γ => ((pm_ty P z.1; pm_tm P z.2) : TTN Γ))
                ((cwf_ext_tm_subst M _)^ @ cwf_ext_tm_pair M u b) @ _).
      exact (ap (fun t => ((_; t) : TTN Γ)) (eisretr (ty_iso_tm N _ (pm_theta P u B)) _)^).
  Qed.

  (** [F⟨id, a⟩ · ρ = ⟨id, σa⟩]. *)
  Theorem pm_inst_rho {Γ : C} {A : cwf_ty M Γ} (a : cwf_tm M (Γ; A))
    : cat_comp (fmor F (cwf_inst M a)) (iso_mor (pm_rho P Γ A)) = cwf_inst N (pm_tm P a).
  Proof.
    apply (path_cwf_ext N).
    - refine (assoc' _ _ _ @ ap (cat_comp _) (pm_rho_p P Γ A) @ (fmor_comp F _ _)^ @ _).
      exact (ap (fmor F) (cwf_p_inst M a) @ fmor_id F Γ @ (cwf_p_inst N _)^).
    - refine (cwf_ext_tm_comp N _ _ @ ap (total_tm_fmor N _) (cwf_ext_tm_pair N _ _) @ _).
      refine ((tm_along_idtoiso_total N _ _)^ @ _).
      refine ((pm_theta_unit_total A (cwf_p_inst M a)^ _)^ @ _).
      refine (pm_q_subst_total A (cwf_inst M a) @ _).
      refine (_ @ (cwf_ext_tm_inst N _)^).
      exact (ap (fun z : total_tm_ob M Γ => ((pm_ty P z.1; pm_tm P z.2) : TTN Γ))
               ((cwf_ext_tm_subst M _)^ @ cwf_ext_tm_inst M a)).
  Qed.

  (** [⟨id, σa⟩ · ρ⁻¹ = F⟨id, a⟩]. *)
  Corollary pm_inst_rho_inv {Γ : C} {A : cwf_ty M Γ} (a : cwf_tm M (Γ; A))
    : cat_comp (cwf_inst N (pm_tm P a)) (pm_rho_inv P Γ A) = fmor F (cwf_inst M a).
  Proof.
    refine (ap (fun w => cat_comp w _) (pm_inst_rho a)^ @ assoc' _ _ _ @ _).
    exact (ap (cat_comp _) (iso_sect (iso_is_iso (pm_rho P Γ A))) @ id_right _).
  Qed.

End Sections.

(** * 3. Σ-pairs as substitutions *)

Section SigmaInst.

  Context `{Funext} {C : PreCategory} (M : CwF C) (S : SigmaStr M).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  Context {Γ : C} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)).

  (** [⟨⟨id, a⟩, b⟩ · ⟨p · p, ⟨q[p], q⟩⟩ = ⟨id, ⟨a, b⟩⟩]. *)
  Lemma sext_pair_to (x : sig_tm_pairs M A B)
    : cat_comp (cwf_pair M (cwf_inst M x.1) x.2) (sext_to M S A B) = cwf_inst M (sig_pair S x).
  Proof.
    apply path_cwf_ext.
    - refine (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_pair M _ _) @ assoc _ _ _ @ _).
      refine (ap (fun w => cat_comp w _) (cwf_p_pair M _ _) @ cwf_p_inst M _ @ _).
      exact (cwf_p_inst M _)^.
    - refine (cwf_ext_tm_comp M _ _ @ ap (total_tm_fmor M _) (sext_to_tm M S A B) @ _).
      refine (sig_total_subst M S _ _ _ @ _).
      refine (_ @ (sig_total_subst M S (cat_id Γ) (A; B) x)^ @ total_tm_fmor_id M Γ _
              @ (cwf_ext_tm_inst M _)^).
      srapply sig_total_path.
      + refine ((sig_idx_at_comp M A B _ _)^ @ ap (sig_idx_at M A B) _).
        exact (assoc _ _ _ @ ap (fun w => cat_comp w _) (cwf_p_pair M _ _) @ cwf_p_inst M _).
      + refine ((cwf_ext_tm_comp M _ _)^ @ ap (cwf_ext_tm M) (cwf_p_pair M _ _) @ _).
        exact (cwf_ext_tm_inst M _ @ (total_tm_fmor_id M Γ _)^).
      + refine (pairs_subst_snd M _ (sext_pairs M A B) @ _).
        refine (ap (total_tm_fmor M _) (sext_q_el M A B)^ @ (cwf_ext_tm_subst M _)^ @ _).
        refine (cwf_ext_tm_pair M _ _ @ (total_tm_fmor_id M Γ _)^ @ _).
        exact (pairs_subst_snd M (cat_id Γ) x)^.
  Qed.

  (** [⟨id, c⟩ · ⟨⟨p, fst q⟩, snd q⟩ = ⟨⟨id, fst c⟩, snd c⟩]. *)
  Lemma sext_inst_from (c : Tm (Γ; sig_ty S A B))
    : cat_comp (cwf_inst M c) (sext_from M S A B)
      = cwf_pair M (cwf_inst M (sig_fst S c)) (sig_snd S c).
  Proof.
    refine (ap (fun c' => cat_comp (cwf_inst M c') _) (sig_pair_eta M S c)^ @ _).
    refine (ap (fun w => cat_comp w _) (sext_pair_to (sig_fst S c; sig_snd S c))^ @ _).
    exact (assoc' _ _ _ @ ap (cat_comp _) (sext_to_from M S A B) @ id_right _).
  Qed.

End SigmaInst.

(** * 4. Projections and pairs of terms under [s_{A,B}] *)

Section PseudoSigmaTm.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N)
    `{!IsPseudoCwFMor P} (S : SigmaStr M) (S' : SigmaStr N).

  Local Notation F := (pm_fun P).

  Context {Γ : C} (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A)).

  Local Notation σA := (pm_ty P A).
  Local Notation σB' := (pm_ty_ext P B).
  Local Notation TTN := (total_tm_ob N (pm_fun P Γ)).

  (** [s_{A,B}] followed by [Σ(A, B)'s] inverse comprehension and weakening along [ρ⁻¹] is
      [ρ⁻¹ · F⟨⟨p, fst q⟩, snd q⟩ · ρ]. *)
  Lemma ps_ext_iso_from
    : cat_comp (cat_comp (iso_mor (ps_ext_iso P S S' A B)) (sext_from N S' σA σB'))
        (cwf_weaken N (pm_rho_inv P Γ A) (pm_ty P B))
      = cat_comp (cat_comp (pm_rho_inv P Γ (sig_ty S A B)) (fmor F (sext_from M S A B)))
          (iso_mor (pm_rho P (cwf_ext M Γ A) B)).
  Proof.
    rewrite ps_ext_iso_mor.
    change (iso_inv (iso_is_iso (functor_on_iso F (sigma_ext_iso M S A B))))
      with (fmor F (sext_from M S A B)).
    rewrite !assoc'. apply ap, ap.
    refine (_ @ id_right _). apply ap.
    rewrite (assoc (sext_to N S' _ _)), (sext_to_from N S'), id_left.
    rewrite <- ps_weaken_iso_inv.
    exact (iso_sect (iso_is_iso (ps_weaken_iso P A B))).
  Qed.

  (** [s_{A,B}(σc)], a term of [Σ(σA, σB[ρ⁻¹])]. *)
  Definition pseudo_sigma_tm (c : cwf_tm M (Γ; sig_ty S A B))
    : cwf_tm N (F Γ; sig_ty S' σA σB')
    := tm_along N (F Γ) (iso_mor (pseudo_sigma_iso P S S' A B)) (pm_tm P c).

  Example pseudo_sigma_tm_along (c : cwf_tm M (Γ; sig_ty S A B))
    : pseudo_sigma_tm c = ty_iso_tm N (F Γ) (pseudo_sigma_iso P S S' A B) (pm_tm P c)
    := idpath.

  (** The image of a pair [(a, b)] in [σB[F⟨id, a⟩]]: [θ⁻¹(σb)], with its type. *)
  Definition pm_snd_total (x : sig_tm_pairs M A B) : TTN
    := (ty_subst (cwf_ty N) (fmor F (cwf_inst M x.1)) (pm_ty P B);
        (ty_iso_tm N _ (pm_theta P (cwf_inst M x.1) B))^-1 (pm_tm P x.2)).

  Example pm_snd_total_ty (x : sig_tm_pairs M A B)
    : (pm_snd_total x).1 = ty_subst (cwf_ty N) (fmor F (cwf_inst M x.1)) (pm_ty P B)
    := idpath.

  (** [⟨⟨id, fst c'⟩, snd c'⟩ · ρ⁻¹⁺ = ⟨F⟨id, fst c⟩, θ⁻¹(σ(snd c))⟩] for [c' = s_{A,B}(σc)]. *)
  Theorem pseudo_sigma_components (c : cwf_tm M (Γ; sig_ty S A B))
    : cat_comp
        (cwf_pair N (cwf_inst N (sig_fst S' (pseudo_sigma_tm c))) (sig_snd S' (pseudo_sigma_tm c)))
        (cwf_weaken N (pm_rho_inv P Γ A) (pm_ty P B))
      = cwf_pair N (fmor F (cwf_inst M (sig_fst S c))) (pm_snd_total (sig_unpair M S c)).2.
  Proof.
    refine (ap (fun w => cat_comp w _) (sext_inst_from N S' _ _ _)^ @ _).
    refine (_ @ pm_pair_rho P _ _).
    refine (_ @ ap (fun w => cat_comp (fmor F w) _) (sext_inst_from M S A B c)).
    refine (_ @ ap (fun w => cat_comp w _) (fmor_comp F _ _)^).
    refine (_ @ ap (fun w => cat_comp (cat_comp w _) _) (pm_inst_rho_inv P c)).
    unfold pseudo_sigma_tm. rewrite (tm_along_inst N).
    refine (ap (fun w => cat_comp w _) (assoc' _ _ _) @ assoc' _ _ _ @ _).
    refine (_ @ (ap (fun w => cat_comp w _) (assoc' _ _ _) @ assoc' _ _ _)^).
    apply ap. exact ps_ext_iso_from.
  Qed.

  (** [fst(s_{A,B}(σc)) = σ(fst c)]. *)
  Theorem pseudo_sigma_tm_fst (c : cwf_tm M (Γ; sig_ty S A B))
    : sig_fst S' (pseudo_sigma_tm c) = pm_tm P (sig_fst S c).
  Proof.
    pose proof (ap (fun w => cat_comp w (cwf_p N _ _)) (pseudo_sigma_components c)) as e.
    cbv beta in e.
    rewrite (assoc' _ _ (cwf_p N _ _)), (cwf_p_weaken N), assoc, !(cwf_p_pair N) in e.
    assert (e' : cwf_inst N (sig_fst S' (pseudo_sigma_tm c))
                 = cwf_inst N (pm_tm P (sig_fst S c))).
    { refine ((id_right _)^ @ ap (cat_comp _) (iso_retr (iso_is_iso (pm_rho P Γ A)))^ @ _).
      exact (assoc _ _ _ @ ap (fun w => cat_comp w _) e @ pm_inst_rho P _). }
    pose proof (ap (cwf_ext_tm N) e') as f. rewrite !(cwf_ext_tm_inst N) in f.
    exact (total_path_transport N idpath _ _ f).
  Qed.

  (** [snd(s_{A,B}(σc)) = θ⁻¹(σ(snd c))], with their types. *)
  Theorem pseudo_sigma_tm_snd (c : cwf_tm M (Γ; sig_ty S A B))
    : ((ty_subst (cwf_ty N) (cwf_inst N (sig_fst S' (pseudo_sigma_tm c))) σB';
        sig_snd S' (pseudo_sigma_tm c)) : TTN)
      = pm_snd_total (sig_unpair M S c).
  Proof.
    refine ((cwf_ext_tm_pair N _ _)^
            @ (cwf_ext_tm_weaken_comp N (pm_rho_inv P Γ A) (pm_ty P B) _)^ @ _).
    exact (ap (cwf_ext_tm N) (pseudo_sigma_components c) @ cwf_ext_tm_pair N _ _).
  Qed.

  (** [s_{A,B}(σ⟨a, b⟩) = ⟨σa, b'⟩] for any [b'] that is [θ⁻¹(σb)] up to the types. *)
  Theorem pseudo_sigma_tm_pair (x : sig_tm_pairs M A B) (x' : sig_tm_pairs N σA σB')
    (e1 : x'.1 = pm_tm P x.1)
    (e2 : ((ty_subst (cwf_ty N) (cwf_inst N x'.1) σB'; x'.2) : TTN) = pm_snd_total x)
    : pseudo_sigma_tm (sig_pair S x) = sig_pair S' x'.
  Proof.
    refine ((sig_pair_eta N S' _)^ @ _).
    refine (total_path_transport N idpath _ _
              (sig_total_path N S' (x1 := (σA; σB')) idpath (_; _) x' _ _)).
    - exact (ap (fun t => ((σA; t) : TTN))
               (pseudo_sigma_tm_fst _ @ ap (pm_tm P) (sig_fst_pair M S x) @ e1^)).
    - refine (pseudo_sigma_tm_snd _ @ _ @ e2^).
      exact (ap pm_snd_total (eissect (sig_pair S) x)).
  Qed.

End PseudoSigmaTm.
