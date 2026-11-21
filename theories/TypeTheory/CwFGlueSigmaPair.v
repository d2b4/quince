(** The glued pairing. For a pseudo cwf-morphism [Q : N -> M] between
    cwfs with Σ-structures, a glued type [z] over [x] and a glued type
    [z₂] over [x.z], a pair [(t, t₂)] of glued terms, [t] of [z] and
    [t₂] of [z₂[⟨id, t⟩]], goes to the glued term of [Σ(z, z₂)] whose
    parts are [⟨a, a₂⟩] in [M] and [⟨b, b₂⟩] in [N], the pairs of the
    parts of [t] and [t₂] ([glue_sig_pair]). Its condition
    [ψ_Σ(⟨a, a₂⟩) = Q(⟨b, b₂⟩)[φ]] holds because a glued term's
    condition follows from any map [x -> x.z] of [Gl(Q)] with parts
    [⟨id, a⟩] and [⟨id, b⟩] ([glue_cond_of_sect]): here the map
    [⟨⟨id, t⟩, t₂⟩] followed by the map [x.z.z₂ -> x.Σ(z, z₂)] with parts
    [⟨p · p, ⟨q[p], q⟩⟩] in [M] and in [N] ([glue_sext_to]), whose square
    is the characterisation of [ψ_Σ] by its [φ⁺]
    ([CwFGlueSigmaTy.glue_sig_plus]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules.

    Contents:
    1. Conditions of glued terms from sections
    2. The comprehension of a glued Σ-type
    3. The glued pairing

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Comma.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTypeCat CwFPseudoMor
  CwFMorphism CwFSigma CwFSigmaExt CwFMorSigma CwFPseudoSigmaTm CwFTransport CwFGlueTy
  CwFGlueLift CwFGlue CwFGlueSigmaTy CwFGlueId.

Section GluePair.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TmM := (cwf_tm M).
  Local Notation TmN := (cwf_tm N).
  Local Notation TyN := (cwf_ty N).
  Local Notation G := (cwf_glue P).
  Local Notation GTm x z := (cwf_tm (cwf_glue P) (x; z)).

  (** * 1. Conditions of glued terms from sections *)

  (** A glued term with its type in [Gl(Q)] whose parts are [a] and [b] gives [ψ(a) = Q(b)[φ]]. *)
  Lemma glue_cond_total {x : glue_ctx P} {z : GlueTy P x} (τ : total_tm_ob G x) (e : τ.1 = z)
    (a : TmM (x.1; z.1)) (b : TmN (x.2.1; z.2.1))
    (ha : cm_total (cwf_glue_pr_m P) τ = ((z.1; a) : total_tm_ob M x.1))
    (hb : cm_total (cwf_glue_pr_n P) τ = ((z.2.1; b) : total_tm_ob N x.2.1))
    : ty_iso_tm M x.1 z.2.2 a = tm_subst TyM TmM x.2.2 (pm_tm P b).
  Proof.
    destruct τ as [w s]. cbn in e. destruct e. cbn in ha, hb.
    destruct (total_path_transport M idpath _ _ ha), (total_path_transport N idpath _ _ hb).
    exact (glue_tm_cond P s).
  Qed.

  (** A map [x -> x.z] of [Gl(Q)] with parts [⟨id, a⟩] and [⟨id, b⟩] gives [ψ(a) = Q(b)[φ]]. *)
  Lemma glue_cond_of_sect {x : glue_ctx P} {z : GlueTy P x} (u : hom x (cwf_ext G x z))
    (a : TmM (x.1; z.1)) (b : TmN (x.2.1; z.2.1))
    (ea : fst u.1 = cwf_inst M a) (eb : snd u.1 = cwf_inst N b)
    : ty_iso_tm M x.1 z.2.2 a = tm_subst TyM TmM x.2.2 (pm_tm P b).
  Proof.
    assert (hu : cat_comp u (cwf_p G x z) = cat_id x).
    { apply path_comma_mor. apply path_prod'.
      - exact (ap (fun v => cat_comp v (cwf_p M x.1 z.1)) ea @ cwf_p_inst M a).
      - exact (ap (fun v => cat_comp v (cwf_p N x.2.1 z.2.1)) eb @ cwf_p_inst N b). }
    refine (glue_cond_total (cwf_ext_tm G u)
              (ap (fun s => ty_subst (cwf_ty G) s z) hu @ ty_subst_id (cwf_ty G) z) a b _ _).
    - exact ((cm_ext_tm (cwf_glue_pr_m P) u)^ @ ap (cwf_ext_tm M) ea @ cwf_ext_tm_inst M a).
    - exact ((cm_ext_tm (cwf_glue_pr_n P) u)^ @ ap (cwf_ext_tm N) eb @ cwf_ext_tm_inst N b).
  Qed.

  (** [⟨id, t⟩] has parts [⟨id, a⟩] and [⟨id, b⟩]. *)
  Lemma glue_inst_m {x : glue_ctx P} {z : GlueTy P x} (t : GTm x z)
    : fst (cwf_inst G t).1 = cwf_inst M (glue_tm_m P t).
  Proof. exact (cm_inst (cwf_glue_pr_m P) t). Qed.

  Lemma glue_inst_n {x : glue_ctx P} {z : GlueTy P x} (t : GTm x z)
    : snd (cwf_inst G t).1 = cwf_inst N (glue_tm_n P t).
  Proof. exact (cm_inst (cwf_glue_pr_n P) t). Qed.

  Context {x : glue_ctx P} {z : GlueTy P x} {z₂ : GlueTy P (cwf_ext G x z)}.
  (** [⟨⟨id, t⟩, t₂⟩] has parts [⟨⟨id, a⟩, a₂⟩] and [⟨⟨id, b⟩, b₂⟩]. *)
  Lemma glue_pair_ext_m (y : sig_tm_pairs G z z₂)
    : fst (cwf_pair G (cwf_inst G y.1) y.2).1
      = cwf_pair M (cwf_inst M (glue_tm_m P y.1)) (cm_pairs (cwf_glue_pr_m P) y).2.
  Proof.
    apply path_cwf_ext.
    - exact (ap (fun w => fst w.1) (cwf_p_pair G _ _) @ glue_inst_m y.1 @ (cwf_p_pair M _ _)^).
    - refine (cm_ext_tm (cwf_glue_pr_m P) (cwf_pair G (cwf_inst G y.1) y.2)
              @ ap (cm_total (cwf_glue_pr_m P)) (cwf_ext_tm_pair G _ _) @ _
              @ (cwf_ext_tm_pair M _ _)^).
      exact (total_transport_fwd M _ _)^.
  Qed.

  Lemma glue_pair_ext_n (y : sig_tm_pairs G z z₂)
    : snd (cwf_pair G (cwf_inst G y.1) y.2).1
      = cwf_pair N (cwf_inst N (glue_tm_n P y.1)) (cm_pairs (cwf_glue_pr_n P) y).2.
  Proof.
    apply path_cwf_ext.
    - exact (ap (fun w => snd w.1) (cwf_p_pair G _ _) @ glue_inst_n y.1 @ (cwf_p_pair N _ _)^).
    - refine (cm_ext_tm (cwf_glue_pr_n P) (cwf_pair G (cwf_inst G y.1) y.2)
              @ ap (cm_total (cwf_glue_pr_n P)) (cwf_ext_tm_pair G _ _) @ _
              @ (cwf_ext_tm_pair N _ _)^).
      exact (total_transport_fwd N _ _)^.
  Qed.


  Context (SM : SigmaStr M) (SN : SigmaStr N).

  Local Notation sz := (glue_sig_ty P SM SN z z₂).
  Local Notation φpp := (glue_plus P (glue_plus P x.2.2 z.1 z.2.1 z.2.2) z₂.1 z₂.2.1 z₂.2.2).
  Local Notation φs := (glue_plus P x.2.2 sz.1 sz.2.1 sz.2.2).

  (** * 2. The comprehension of a glued Σ-type *)

  (** [⟨p · p, ⟨q[p], q⟩⟩ · φ_Σ⁺ = φ⁺⁺ · F⟨p · p, ⟨q[p], q⟩⟩]. *)
  Lemma glue_sext_to_sq
    : cat_comp (sext_to M SM z.1 z₂.1) φs = cat_comp φpp (fmor F (sext_to N SN z.2.1 z₂.2.1)).
  Proof.
    refine (ap (cat_comp _) (glue_sig_plus P SM SN z z₂) @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w _) (sext_to_from M SM z.1 z₂.1) @ id_left _).
  Qed.

  Definition glue_sext_to : hom (cwf_ext G (cwf_ext G x z) z₂) (cwf_ext G x sz)
    := ((sext_to M SM z.1 z₂.1, sext_to N SN z.2.1 z₂.2.1); glue_sext_to_sq).

  Example glue_sext_to_m : fst glue_sext_to.1 = sext_to M SM z.1 z₂.1 := idpath.

  (** [⟨⟨p, fst q⟩, snd q⟩ · φ⁺⁺ = φ_Σ⁺ · F⟨⟨p, fst q⟩, snd q⟩]. *)
  Lemma glue_sext_from_sq
    : cat_comp (sext_from M SM z.1 z₂.1) φpp = cat_comp φs (fmor F (sext_from N SN z.2.1 z₂.2.1)).
  Proof.
    refine (_ @ ap (fun w => cat_comp w _) (glue_sig_plus P SM SN z z₂)^).
    refine ((id_right _)^ @ _).
    refine (ap (cat_comp _) (fmor_id F _)^ @ _).
    refine (ap (fun w => cat_comp _ (fmor F w)) (sext_to_from N SN z.2.1 z₂.2.1)^ @ _).
    refine (ap (cat_comp _) (fmor_comp F _ _) @ _).
    rewrite !assoc. reflexivity.
  Qed.

  Definition glue_sext_from : hom (cwf_ext G x sz) (cwf_ext G (cwf_ext G x z) z₂)
    := ((sext_from M SM z.1 z₂.1, sext_from N SN z.2.1 z₂.2.1); glue_sext_from_sq).

  Example glue_sext_from_n : snd glue_sext_from.1 = sext_from N SN z.2.1 z₂.2.1 := idpath.

  (** * 3. The glued pairing *)

  (** [ψ_Σ(⟨a, a₂⟩) = Q(⟨b, b₂⟩)[φ]], from [⟨⟨id, t⟩, t₂⟩ · ⟨p · p, ⟨q[p], q⟩⟩ = ⟨id, ⟨t, t₂⟩⟩]. *)
  Lemma glue_sig_pair_cond (y : sig_tm_pairs G z z₂)
    : ty_iso_tm M x.1 sz.2.2 (sig_pair SM (cm_pairs (cwf_glue_pr_m P) y))
      = tm_subst TyM TmM x.2.2 (pm_tm P (sig_pair SN (cm_pairs (cwf_glue_pr_n P) y))).
  Proof.
    apply (glue_cond_of_sect (cat_comp (cwf_pair G (cwf_inst G y.1) y.2) glue_sext_to)).
    - exact (ap (fun w => cat_comp w _) (glue_pair_ext_m y)
             @ sext_pair_to M SM _ _ (cm_pairs (cwf_glue_pr_m P) y)).
    - exact (ap (fun w => cat_comp w _) (glue_pair_ext_n y)
             @ sext_pair_to N SN _ _ (cm_pairs (cwf_glue_pr_n P) y)).
  Qed.

  Definition glue_sig_pair (y : sig_tm_pairs G z z₂) : GTm x sz
    := ((sz; (sig_pair SM (cm_pairs (cwf_glue_pr_m P) y);
              (sig_pair SN (cm_pairs (cwf_glue_pr_n P) y); glue_sig_pair_cond y))); idpath).

  Example glue_sig_pair_m (y : sig_tm_pairs G z z₂)
    : glue_tm_m P (glue_sig_pair y) = sig_pair SM (cm_pairs (cwf_glue_pr_m P) y) := idpath.

  Example glue_sig_pair_n (y : sig_tm_pairs G z z₂)
    : glue_tm_n P (glue_sig_pair y) = sig_pair SN (cm_pairs (cwf_glue_pr_n P) y) := idpath.

End GluePair.
