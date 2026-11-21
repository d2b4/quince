(** The Σ-structure on the glued cwf. For a pseudo cwf-morphism
    [Q : N -> M] between cwfs with Σ-structures, the glued Σ-type
    ([CwFGlueSigmaTy]), stable under substitution ([CwFGlueSigmaSubst]),
    with the glued pairing, an equivalence ([CwFGlueSigmaPair],
    [CwFGlueSigmaUnpair]), is a Σ-structure on [Gl(Q)] ([glue_sigma]):
    pairing is stable under substitution, [⟨t, t₂⟩[m] = ⟨t[m], t₂[m]⟩]
    ([glue_sig_pair_subst]), as its parts in [M] and in [N] are
    ([glue_sig_pair_subst_m]). Both projections [Gl(Q) -> M] and
    [Gl(Q) -> N] preserve it on the nose ([glue_pr_m_preserves_sigma],
    [glue_pr_n_preserves_sigma]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules.

    Contents:
    1. Pairs with their types, under substitution
    2. Glued pairing under substitution
    3. The Σ-structure on Gl(Q)

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFPseudoMor
  CwFSigma CwFMorSigma CwFTransport CwFGlueTy CwFGlueExt CwFGlue CwFGlueSigmaTy
  CwFGlueSigmaSubst CwFGlueId CwFGlueSigmaPair CwFGlueSigmaUnpair.

(** * 1. Pairs with their types, under substitution *)

Section Totals.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** [t[u]] for [t] transported along a path of types, with its type. *)
  Lemma total_subst_transport {Γ Δ : C} (u : hom Δ Γ) {T T' : Ty Γ} (e : T = T') (a : Tm (Γ; T))
    : ((ty_subst Ty u T'; tm_subst Ty Tm u (transport (fun T'' => Tm (Γ; T'')) e a))
        : total_tm_ob M Δ)
      = (ty_subst Ty u T; tm_subst Ty Tm u a).
  Proof. destruct e. reflexivity. Qed.

  (** Pairs equal with their types, for two equal second types. *)
  Lemma sig_pair_total (S : SigmaStr M) {Γ : C} {A : Ty Γ} {B B' : Ty (cwf_ext M Γ A)}
    (eB : B = B') (y : sig_tm_pairs M A B) (y' : sig_tm_pairs M A B') (e : y.1 = y'.1)
    (h : ((ty_subst Ty (cwf_inst M y.1) B; y.2) : total_tm_ob M Γ)
         = (ty_subst Ty (cwf_inst M y'.1) B'; y'.2))
    : ((sig_ty S A B; sig_pair S y) : total_tm_ob M Γ) = (sig_ty S A B'; sig_pair S y').
  Proof. destruct eB. exact (ap (fun w => ((sig_ty S A B; sig_pair S w) : total_tm_ob M Γ))
                          (path_pairs_total M y y' e h)). Qed.

End Totals.

Section GlueSigma.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M)
    (SM : SigmaStr M) (SN : SigmaStr N).

  Local Notation G := (cwf_glue P).
  Local Notation TyG := (cwf_ty (cwf_glue P)).
  Local Notation TmG := (cwf_tm (cwf_glue P)).
  Local Notation TyM := (cwf_ty M).
  Local Notation TmM := (cwf_tm M).
  Local Notation TyN := (cwf_ty N).
  Local Notation TmN := (cwf_tm N).
  Local Notation GTm x z := (cwf_tm (cwf_glue P) (x; z)).

  (** * 2. Glued pairing under substitution *)

  (** The part in [M] of a glued term transported along a path of glued types, with its type. *)
  Lemma glue_tm_m_transport {x : glue_ctx P} {w w' : GlueTy P x} (e : w = w') (t : GTm x w)
    : ((w'.1; glue_tm_m P (transport (fun w'' => GTm x w'') e t)) : total_tm_ob M x.1)
      = (w.1; glue_tm_m P t).
  Proof. destruct e. reflexivity. Qed.

  Lemma glue_tm_n_transport {x : glue_ctx P} {w w' : GlueTy P x} (e : w = w') (t : GTm x w)
    : ((w'.2.1; glue_tm_n P (transport (fun w'' => GTm x w'') e t)) : total_tm_ob N x.2.1)
      = (w.2.1; glue_tm_n P t).
  Proof. destruct e. reflexivity. Qed.

  Context {x y : glue_ctx P} (m : hom y x) (z : GlueTy P x) (z₂ : GlueTy P (cwf_ext G x z))
    (p : sig_tm_pairs G z z₂).

  (** The parts of [⟨t, t₂⟩[m]] are those of [⟨t[m], t₂[m]⟩], along any path
      [Σ(z, z₂)[m] = Σ(z[m], z₂[m⁺])], such as [glue_sig_subst]: types form a set. Stating it
      for [glue_sig_subst] itself, or for a path fixed by [Context], ties that path's universes
      to those of [glue_sig_pair], and checking the statement then unfolds the glued Σ-type
      (40 s and more). *)
  Lemma glue_sig_pair_subst_m
    (e : ty_subst TyG m (glue_sig_ty P SM SN z z₂)
           = glue_sig_ty P SM SN (ty_subst TyG m z) (ty_subst TyG (cwf_weaken G m z) z₂))
    : glue_tm_m P (transport (fun w => GTm y w) e (tm_subst TyG TmG m (glue_sig_pair P SM SN p)))
      = glue_tm_m P (glue_sig_pair P SM SN (sig_tm_pairs_subst G m p)).
  Proof.
    apply (total_path_transport M idpath).
    refine (glue_tm_m_transport e _ @ _).
    refine (ap (exist (fun T => TmM (y.1; T)) _)
              (glue_tm_m_subst P m _ (glue_sig_pair P SM SN p)) @ _).
    refine ((total_transport_fwd M (sig_ty_subst _ SM _ _ (fst m.1) z.1 z₂.1) _)^ @ _).
    refine (ap (exist (fun T => TmM (y.1; T)) _) (sig_pair_subst _ SM _ _ (fst m.1) z.1 z₂.1 _)
            @ _).
    srefine (sig_pair_total M SM (ap (fun w => ty_subst TyM w z₂.1) (glue_weaken_m P m z)^)
               _ _ _ _).
    - exact (glue_tm_m_subst P m z p.1)^.
    - refine (total_transport_fwd M _ _ @ total_subst_transport M _ _ _ @ _).
      refine (_ @ (total_transport_fwd M _ _)^).
      refine (_ @ (glue_tm_m_transport (cwf_inst_subst_ty G m p.1 z₂) _)^).
      exact (ap (exist (fun T => TmM (y.1; T)) _) (glue_tm_m_subst P m _ p.2)^).
  Qed.

  Lemma glue_sig_pair_subst_n
    (e : ty_subst TyG m (glue_sig_ty P SM SN z z₂)
           = glue_sig_ty P SM SN (ty_subst TyG m z) (ty_subst TyG (cwf_weaken G m z) z₂))
    : glue_tm_n P (transport (fun w => GTm y w) e (tm_subst TyG TmG m (glue_sig_pair P SM SN p)))
      = glue_tm_n P (glue_sig_pair P SM SN (sig_tm_pairs_subst G m p)).
  Proof.
    apply (total_path_transport N idpath).
    refine (glue_tm_n_transport e _ @ _).
    refine (ap (exist (fun T => TmN (y.2.1; T)) _)
              (glue_tm_n_subst P m _ (glue_sig_pair P SM SN p)) @ _).
    refine ((total_transport_fwd N (sig_ty_subst _ SN _ _ (snd m.1) z.2.1 z₂.2.1) _)^ @ _).
    refine (ap (exist (fun T => TmN (y.2.1; T)) _)
              (sig_pair_subst _ SN _ _ (snd m.1) z.2.1 z₂.2.1 _) @ _).
    srefine (sig_pair_total N SN (ap (fun w => ty_subst TyN w z₂.2.1) (glue_weaken_n P m z)^)
               _ _ _ _).
    - exact (glue_tm_n_subst P m z p.1)^.
    - refine (total_transport_fwd N _ _ @ total_subst_transport N _ _ _ @ _).
      refine (_ @ (total_transport_fwd N _ _)^).
      refine (_ @ (glue_tm_n_transport (cwf_inst_subst_ty G m p.1 z₂) _)^).
      exact (ap (exist (fun T => TmN (y.2.1; T)) _) (glue_tm_n_subst P m _ p.2)^).
  Qed.

  (** [⟨t, t₂⟩[m] = ⟨t[m], t₂[m]⟩]. *)
  Theorem glue_sig_pair_subst
    (e : ty_subst TyG m (glue_sig_ty P SM SN z z₂)
           = glue_sig_ty P SM SN (ty_subst TyG m z) (ty_subst TyG (cwf_weaken G m z) z₂))
    : transport (fun w => GTm y w) e (tm_subst TyG TmG m (glue_sig_pair P SM SN p))
      = glue_sig_pair P SM SN (sig_tm_pairs_subst G m p).
  Proof. exact (path_glue_tm_mn P _ _ (glue_sig_pair_subst_m e) (glue_sig_pair_subst_n e)). Qed.

End GlueSigma.

(** * 3. The Σ-structure on Gl(Q) *)

Section Structure.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M)
    (SM : SigmaStr M) (SN : SigmaStr N).

  Definition glue_sigma : SigmaStr (cwf_glue P)
    := @Build_SigmaStr _ _ (cwf_glue P) (fun x z z₂ => glue_sig_ty P SM SN z z₂)
         (fun x z z₂ => glue_sig_pair P SM SN) (fun x z z₂ => isequiv_glue_sig_pair P SM SN)
         (fun x y m z z₂ => glue_sig_subst P SM SN m z z₂)
         (fun x y m z z₂ p => glue_sig_pair_subst P SM SN m z z₂ p _).

  Example glue_sigma_ty {x : glue_ctx P} (z : GlueTy P x) (z₂ : GlueTy P (cwf_glue_ext P x z))
    : sig_ty glue_sigma z z₂ = glue_sig_ty P SM SN z z₂ := idpath.

  (** Both projections send [Σ(z, z₂)] and [⟨t, t₂⟩] to their parts, on the nose. *)

  Definition glue_pr_m_preserves_sigma : PreservesSigma (cwf_glue_pr_m P) glue_sigma SM
    := @Build_PreservesSigma _ _ _ _ _ (cwf_glue_pr_m P) glue_sigma SM
         (fun x z z₂ => idpath) (fun x z z₂ p => idpath).

  Definition glue_pr_n_preserves_sigma : PreservesSigma (cwf_glue_pr_n P) glue_sigma SN
    := @Build_PreservesSigma _ _ _ _ _ (cwf_glue_pr_n P) glue_sigma SN
         (fun x z z₂ => idpath) (fun x z z₂ p => idpath).


  Example glue_pr_m_preserves_sigma_ty {x : glue_ctx P} (z : GlueTy P x)
    (z₂ : GlueTy P (cwf_glue_ext P x z))
    : pres_sig_ty glue_pr_m_preserves_sigma x z z₂ = idpath := idpath.

  Example glue_pr_n_preserves_sigma_pair {x : glue_ctx P} (z : GlueTy P x)
    (z₂ : GlueTy P (cwf_glue_ext P x z)) (p : sig_tm_pairs (cwf_glue P) z z₂)
    : pres_sig_pair glue_pr_n_preserves_sigma x z z₂ p = idpath := idpath.

End Structure.
