(** The glued pairing is an equivalence. Its inverse sends a glued term
    [c] of [Σ(z, z₂)], with parts [c₁] in [M] and [c₂] in [N], to the
    pair read off the map [w = ⟨id, c⟩ · ⟨⟨p, fst q⟩, snd q⟩ : x -> x.z.z₂]
    of [Gl(Q)] ([glue_unpair_w]): its first term has parts [fst c₁] and
    [fst c₂], with its condition from the section [w · p]
    ([glue_unpair_fst]), and its second term is [q[w]], transported
    along [w · p = ⟨id, t⟩] ([glue_unpair_snd]). The pairs in [M] and in
    [N] of the result are those of [c₁] and [c₂]
    ([glue_unpair_pairs_m]); two glued pairs are equal when those pairs
    are ([path_glue_pairs]); so both composites are identities
    ([isequiv_glue_sig_pair]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules.

    Contents:
    1. Pairs with their types
    2. Glued pairs equal by their parts
    3. The inverse of the glued pairing

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Comma.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFPseudoMor CwFMorphism
  CwFSigma CwFMorSigma CwFPseudoSigmaTm CwFTransport CwFGlueTy CwFGlue CwFGlueSigmaTy CwFGlueId
  CwFGlueSigmaPair.

(** * 1. Pairs with their types *)

(** Two pairs are equal when their first terms are, and their second terms with their types. *)
Lemma path_pairs_total `{Funext} {C : PreCategory} (M : CwF C) {Γ : C} {A : cwf_ty M Γ}
  {B : cwf_ty M (cwf_ext M Γ A)} (y y' : sig_tm_pairs M A B) (e : y.1 = y'.1)
  (h : ((ty_subst (cwf_ty M) (cwf_inst M y.1) B; y.2) : total_tm_ob M Γ)
       = (ty_subst (cwf_ty M) (cwf_inst M y'.1) B; y'.2))
  : y = y'.
Proof.
  destruct y as [a b], y' as [a' b']. cbn in *. destruct e.
  exact (ap (exist _ a) (total_path_transport M idpath _ _ h)).
Qed.

(** A term transported along a path of substitutions, with its type. *)
Lemma total_transport_sub `{Funext} {C : PreCategory} (M : CwF C) {Γ Δ : C} {s s' : hom Δ Γ}
  (e : s = s') (B : cwf_ty M Γ) (b : cwf_tm M (Δ; ty_subst (cwf_ty M) s B))
  : ((ty_subst (cwf_ty M) s' B; transport (fun s'' => cwf_tm M (Δ; ty_subst (cwf_ty M) s'' B)) e b)
      : total_tm_ob M Δ)
    = (ty_subst (cwf_ty M) s B; b).
Proof. destruct e. reflexivity. Qed.

Section GlueUnpair.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M).

  Local Notation TyM := (cwf_ty M).
  Local Notation TmM := (cwf_tm M).
  Local Notation TyN := (cwf_ty N).
  Local Notation TmN := (cwf_tm N).
  Local Notation G := (cwf_glue P).
  Local Notation GTm x z := (cwf_tm (cwf_glue P) (x; z)).

  Context {x : glue_ctx P} {z : GlueTy P x} {z₂ : GlueTy P (cwf_ext G x z)}.

  (** * 2. Glued pairs equal by their parts *)

  (** Two glued pairs are equal when their pairs in [M] and in [N] are. *)
  Lemma path_glue_pairs (y y' : sig_tm_pairs G z z₂)
    (em : cm_pairs (cwf_glue_pr_m P) y = cm_pairs (cwf_glue_pr_m P) y')
    (en : cm_pairs (cwf_glue_pr_n P) y = cm_pairs (cwf_glue_pr_n P) y')
    : y = y'.
  Proof.
    destruct y as [t t₂], y' as [t' t₂'].
    destruct (path_glue_tm_mn P t t' em..1 en..1).
    apply ap. apply path_glue_tm_mn.
    - pose proof (ap (fun r => transport _ r _) (path_ishprop idpath em..1) @ em..2) as h.
      cbn in h.
      exact (@equiv_inj _ _ _ (isequiv_transport (fun B' : TyM x.1 => TmM (x.1; B'))
                                 (cm_inst_ty (cwf_glue_pr_m P) t z₂)) _ _ h).
    - pose proof (ap (fun r => transport _ r _) (path_ishprop idpath en..1) @ en..2) as h.
      cbn in h.
      exact (@equiv_inj _ _ _ (isequiv_transport (fun B' : TyN x.2.1 => TmN (x.2.1; B'))
                                 (cm_inst_ty (cwf_glue_pr_n P) t z₂)) _ _ h).
  Qed.

  Context (SM : SigmaStr M) (SN : SigmaStr N).

  Local Notation sz := (glue_sig_ty P SM SN z z₂).
  Local Notation glue_sig_pair := (glue_sig_pair P SM SN).
  Local Notation glue_sext_from := (glue_sext_from P SM SN).

  (** * 3. The inverse of the glued pairing *)

  Section Unpair.

    Context (c : GTm x sz).

    Local Notation cm := (sig_unpair M SM (glue_tm_m P c)).
    Local Notation cn := (sig_unpair N SN (glue_tm_n P c)).

    (** [w = ⟨id, c⟩ · ⟨⟨p, fst q⟩, snd q⟩]. *)
    Definition glue_unpair_w : hom x (cwf_ext G (cwf_ext G x z) z₂)
      := cat_comp (cwf_inst G c) glue_sext_from.

    Example glue_unpair_w_def : glue_unpair_w = cat_comp (cwf_inst G c) glue_sext_from := idpath.

    (** Its parts are [⟨⟨id, fst c₁⟩, snd c₁⟩] and [⟨⟨id, fst c₂⟩, snd c₂⟩]. *)

    Lemma glue_unpair_w_m : fst glue_unpair_w.1 = cwf_pair M (cwf_inst M cm.1) cm.2.
    Proof.
      exact (ap (fun v => cat_comp v _) (glue_inst_m P c) @ sext_inst_from M SM _ _ (glue_tm_m P c)).
    Qed.

    Lemma glue_unpair_w_n : snd glue_unpair_w.1 = cwf_pair N (cwf_inst N cn.1) cn.2.
    Proof.
      exact (ap (fun v => cat_comp v _) (glue_inst_n P c) @ sext_inst_from N SN _ _ (glue_tm_n P c)).
    Qed.

    (** The glued term with parts [fst c₁] and [fst c₂]. *)
    Definition glue_unpair_fst : GTm x z
      := ((z; (cm.1; (cn.1;
            glue_cond_of_sect P (cat_comp glue_unpair_w (cwf_p G _ _)) cm.1 cn.1
              (ap (fun v => cat_comp v _) glue_unpair_w_m @ cwf_p_pair M _ _)
              (ap (fun v => cat_comp v _) glue_unpair_w_n @ cwf_p_pair N _ _)))); idpath).

    Example glue_unpair_fst_m : glue_tm_m P glue_unpair_fst = cm.1 := idpath.

    Lemma glue_unpair_p : cat_comp glue_unpair_w (cwf_p G _ _) = cwf_inst G glue_unpair_fst.
    Proof.
      apply path_comma_mor. apply path_prod.
      - exact (ap (fun v => cat_comp v _) glue_unpair_w_m @ cwf_p_pair M _ _
               @ (glue_inst_m P glue_unpair_fst)^).
      - exact (ap (fun v => cat_comp v _) glue_unpair_w_n @ cwf_p_pair N _ _
               @ (glue_inst_n P glue_unpair_fst)^).
    Qed.

    (** [q[w]], a glued term of [z₂[w · p]] = [z₂[⟨id, t⟩]]. *)
    Definition glue_unpair_snd : GTm x (ty_subst (cwf_ty G) (cwf_inst G glue_unpair_fst) z₂)
      := transport (fun s => GTm x (ty_subst (cwf_ty G) s z₂)) glue_unpair_p
           (cwf_ext_mor G glue_unpair_w).2.

    Definition glue_sig_unpair : sig_tm_pairs G z z₂ := (glue_unpair_fst; glue_unpair_snd).

    Example glue_sig_unpair_fst : glue_sig_unpair.1 = glue_unpair_fst := idpath.

    (** The second term in [M] is [snd c₁], with its type. *)

    Lemma glue_unpair_snd_m
      : ((ty_subst TyM (cwf_inst M cm.1) z₂.1; (cm_pairs (cwf_glue_pr_m P) glue_sig_unpair).2)
          : total_tm_ob M x.1)
        = (ty_subst TyM (cwf_inst M cm.1) z₂.1; cm.2).
    Proof.
      refine (total_transport_fwd M _ _ @ _).
      refine (ap (cm_total (cwf_glue_pr_m P)) (total_transport_sub G glue_unpair_p z₂ _) @ _).
      refine ((cm_ext_tm (cwf_glue_pr_m P) glue_unpair_w)^ @ _).
      exact (ap (cwf_ext_tm M) glue_unpair_w_m @ cwf_ext_tm_pair M _ _).
    Qed.

    Lemma glue_unpair_snd_n
      : ((ty_subst TyN (cwf_inst N cn.1) z₂.2.1; (cm_pairs (cwf_glue_pr_n P) glue_sig_unpair).2)
          : total_tm_ob N x.2.1)
        = (ty_subst TyN (cwf_inst N cn.1) z₂.2.1; cn.2).
    Proof.
      refine (total_transport_fwd N _ _ @ _).
      refine (ap (cm_total (cwf_glue_pr_n P)) (total_transport_sub G glue_unpair_p z₂ _) @ _).
      refine ((cm_ext_tm (cwf_glue_pr_n P) glue_unpair_w)^ @ _).
      exact (ap (cwf_ext_tm N) glue_unpair_w_n @ cwf_ext_tm_pair N _ _).
    Qed.

  End Unpair.

  (** The pairs of [glue_sig_unpair c] in [M] and in [N] are [c₁] and [c₂] unpaired. *)
  Lemma glue_unpair_pairs_m (c : GTm x sz)
    : cm_pairs (cwf_glue_pr_m P) (glue_sig_unpair c) = sig_unpair M SM (glue_tm_m P c).
  Proof.
    exact (path_pairs_total M (cm_pairs (cwf_glue_pr_m P) (glue_sig_unpair c))
             (sig_unpair M SM (glue_tm_m P c)) idpath (glue_unpair_snd_m c)).
  Qed.

  Lemma glue_unpair_pairs_n (c : GTm x sz)
    : cm_pairs (cwf_glue_pr_n P) (glue_sig_unpair c) = sig_unpair N SN (glue_tm_n P c).
  Proof.
    exact (path_pairs_total N (cm_pairs (cwf_glue_pr_n P) (glue_sig_unpair c))
             (sig_unpair N SN (glue_tm_n P c)) idpath (glue_unpair_snd_n c)).
  Qed.

  (** Pairing after unpairing, and unpairing after pairing, are identities. *)
  Lemma glue_sig_pair_unpair (c : GTm x sz) : glue_sig_pair (glue_sig_unpair c) = c.
  Proof.
    apply path_glue_tm_mn.
    - exact (ap (sig_pair SM) (glue_unpair_pairs_m c)
             @ @eisretr _ _ _ (sig_pair_equiv M SM _ _ _) _).
    - exact (ap (sig_pair SN) (glue_unpair_pairs_n c)
             @ @eisretr _ _ _ (sig_pair_equiv N SN _ _ _) _).
  Qed.

  Lemma glue_sig_unpair_pair (y : sig_tm_pairs G z z₂) : glue_sig_unpair (glue_sig_pair y) = y.
  Proof.
    apply path_glue_pairs.
    - exact (glue_unpair_pairs_m (glue_sig_pair y)
             @ @eissect _ _ _ (sig_pair_equiv M SM x.1 z.1 z₂.1) (cm_pairs (cwf_glue_pr_m P) y)).
    - exact (glue_unpair_pairs_n (glue_sig_pair y)
             @ @eissect _ _ _ (sig_pair_equiv N SN x.2.1 z.2.1 z₂.2.1)
                 (cm_pairs (cwf_glue_pr_n P) y)).
  Qed.

  (** Pairing of glued terms is an equivalence. *)
  Global Instance isequiv_glue_sig_pair : IsEquiv glue_sig_pair
    := isequiv_adjointify glue_sig_pair glue_sig_unpair glue_sig_pair_unpair glue_sig_unpair_pair.

End GlueUnpair.
