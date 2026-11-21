(** [Γ.A.B ≅ Γ.Σ(A, B)] in a category with families with a
    Σ-structure. The map [Γ.A.B -> Γ.Σ(A, B)] is [⟨p · p, ⟨q[p], q⟩⟩],
    and its inverse is [⟨⟨p, fst q⟩, snd q⟩]; each composite is the
    identity because a substitution into a comprehension is determined
    by its projection and its term, and a term of a Σ-type by its two
    components. So a context isomorphic to [1.X] has each comprehension
    [Γ.A] isomorphic to [1.Σ(X, A[f])], for [f : 1.X ≅ Γ]: represented
    contexts are closed under comprehension, and with [N₁] representing
    the empty context, every context built from it by comprehension is
    represented.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, page 36, after Definition 26: "In any cwf C with a
    Σ-structure, for any Γ ∈ C₀, A ∈ Ty(Γ) and B ∈ Ty(Γ·A), we have the
    isomorphism Γ·A·B ≅ Γ·Σ(A, B)", stated there without proof; the
    closure of represented contexts (Definition 3, page 9) under
    comprehension is the induction step of the remark on the same page
    that a contextual cwf with [N₁]- and Σ-structures is democratic.

    Contents:
    1. The two maps
    2. Their terms
    3. The isomorphism
    4. Represented contexts closed under comprehension

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFSigma CwFSigmaTotal
  CwFDemocratic.

Section SigmaExt.

  Context `{Funext} {C : PreCategory} (M : CwF C) (S : SigmaStr M).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).

  Context {Γ : C} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)).

  Local Notation GA := (cwf_ext M Γ A).
  Local Notation E := (cwf_ext M GA B).
  Local Notation F := (cwf_ext M Γ (sig_ty S A B)).
  Local Notation pA := (cwf_p M Γ A).
  Local Notation pB := (cwf_p M GA B).
  Local Notation pS := (cwf_p M Γ (sig_ty S A B)).

  (** * 1. The two maps *)

  (** [p · p : Γ.A.B -> Γ] and [q[p]], the components of [p]. *)
  Definition sext_pp : hom E Γ := (cwf_ext_mor M pB).1.

  Example sext_pp_comp : sext_pp = cat_comp pB pA := idpath.

  Definition sext_a : Tm (E; ty_subst Ty sext_pp A) := (cwf_ext_mor M pB).2.

  (** [B[p] = B[(p · p)⁺][⟨id, q[p]⟩]]. *)
  Definition sext_b_ty
    : ty_subst Ty pB B = ty_subst Ty (cwf_inst M sext_a) (ty_subst Ty (cwf_weaken M sext_pp A) B)
    := ap (fun k => ty_subst Ty k B)
         ((cwf_pair_ext_mor M pB)^ @ (cwf_inst_weaken M sext_pp sext_a)^)
       @ ty_subst_comp Ty _ _ B.

  (** The pair [(q[p], q)]. *)
  Definition sext_pairs
    : sig_tm_pairs M (ty_subst Ty sext_pp A) (ty_subst Ty (cwf_weaken M sext_pp A) B)
    := (sext_a; transport (fun T => Tm (E; T)) sext_b_ty (cwf_q M GA B)).

  Example sext_pairs_fst : sext_pairs.1 = sext_a := idpath.

  (** [⟨q[p], q⟩], a term of [Σ(A, B)[p · p]]. *)
  Definition sext_c : Tm (E; ty_subst Ty sext_pp (sig_ty S A B))
    := transport (fun T => Tm (E; T)) (sig_ty_subst _ S Γ E sext_pp A B)^ (sig_pair S sext_pairs).

  (** [⟨p · p, ⟨q[p], q⟩⟩ : Γ.A.B -> Γ.Σ(A, B)]. *)
  Definition sext_to : hom E F := cwf_pair M sext_pp sext_c.

  Example sext_to_p : cat_comp sext_to pS = sext_pp := cwf_p_pair M _ _.

  (** [q], a term of [Σ(A[p], B[p⁺])] in [Γ.Σ(A, B)]. *)
  Definition sext_q
    : Tm (F; sig_ty S (ty_subst Ty pS A) (ty_subst Ty (cwf_weaken M pS A) B))
    := transport (fun T => Tm (F; T)) (sig_ty_subst _ S Γ F pS A B) (cwf_q M Γ (sig_ty S A B)).

  Definition sext_fst : Tm (F; ty_subst Ty pS A) := sig_fst S sext_q.

  Example sext_fst_unpair : sext_fst = (sig_unpair M S sext_q).1 := idpath.

  (** [⟨p, fst q⟩ : Γ.Σ(A, B) -> Γ.A]. *)
  Definition sext_proj : hom F GA := cwf_pair M pS sext_fst.

  Example sext_proj_p : cat_comp sext_proj pA = pS := cwf_p_pair M _ _.

  Definition sext_snd_ty
    : ty_subst Ty (cwf_inst M sext_fst) (ty_subst Ty (cwf_weaken M pS A) B)
      = ty_subst Ty sext_proj B
    := (ty_subst_comp Ty _ _ B)^ @ ap (fun k => ty_subst Ty k B) (cwf_inst_weaken M pS sext_fst).

  (** [⟨⟨p, fst q⟩, snd q⟩ : Γ.Σ(A, B) -> Γ.A.B]. *)
  Definition sext_from : hom F E
    := cwf_pair M sext_proj (transport (fun T => Tm (F; T)) sext_snd_ty (sig_snd S sext_q)).

  Example sext_from_p : cat_comp sext_from pB = sext_proj := cwf_p_pair M _ _.

  (** * 2. Their terms *)

  Lemma sext_to_tm
    : cwf_ext_tm M sext_to = sig_total M S (sig_idx_at M A B sext_pp) sext_pairs.
  Proof. exact (cwf_ext_tm_pair M _ _ @ total_transport M _ _). Qed.

  Lemma sext_q_total
    : cwf_total_el M Γ (sig_ty S A B) = sig_total M S (sig_idx_at M A B pS) (sig_unpair M S sext_q).
  Proof.
    refine (path_sigma' _ (sig_ty_subst _ S Γ F pS A B) idpath @ _).
    exact (ap (exist (fun T => Tm (F; T)) _) (sig_pair_eta M S sext_q)^).
  Qed.

  Lemma sext_from_tm
    : cwf_ext_tm M sext_from
      = ((ty_subst Ty (cwf_inst M sext_fst) (ty_subst Ty (cwf_weaken M pS A) B);
          sig_snd S sext_q) : TT F).
  Proof. exact (cwf_ext_tm_pair M _ _ @ (path_sigma' _ sext_snd_ty idpath)^). Qed.

  Lemma sext_q_el
    : cwf_total_el M GA B
      = ((ty_subst Ty (cwf_inst M sext_a) (ty_subst Ty (cwf_weaken M sext_pp A) B);
          sext_pairs.2) : TT E).
  Proof. exact (path_sigma' _ sext_b_ty idpath). Qed.

  (** A pair substituted, with its type, is the substituted pair. *)
  Lemma pairs_subst_snd {W Z : C} (v : hom Z W) {X : Ty W} {Y : Ty (cwf_ext M W X)}
    (y : sig_tm_pairs M X Y)
    : ((ty_subst Ty (cwf_inst M (sig_tm_pairs_subst M v y).1)
          (ty_subst Ty (cwf_weaken M v X) Y);
        (sig_tm_pairs_subst M v y).2) : TT Z)
      = total_tm_fmor M v (ty_subst Ty (cwf_inst M y.1) Y; y.2).
  Proof. exact (path_sigma' _ (cwf_inst_subst_ty M v y.1 Y) idpath)^. Qed.

  (** [p · p] after the inverse is [p]. *)
  Lemma sext_from_pp : cat_comp sext_from sext_pp = pS.
  Proof.
    exact (assoc _ _ _ @ ap (fun k => cat_comp k pA) (cwf_p_pair M _ _) @ cwf_p_pair M _ _).
  Qed.

  (** The term of [sext_to], computed through its components. *)
  Lemma sext_to_tm_components
    : sig_total M S (sig_idx_at M (ty_subst Ty pS A) (ty_subst Ty (cwf_weaken M pS A) B) sext_to)
        (sig_tm_pairs_subst M sext_to (sig_unpair M S sext_q))
      = sig_total M S (sig_idx_at M A B sext_pp) sext_pairs.
  Proof.
    refine ((sig_total_subst M S sext_to (sig_idx_at M A B pS) (sig_unpair M S sext_q))^ @ _).
    refine (ap (total_tm_fmor M sext_to) sext_q_total^ @ _).
    exact ((cwf_ext_tm_subst M sext_to)^ @ sext_to_tm).
  Qed.

  Definition sext_to_idx
    : sig_idx_at M (ty_subst Ty pS A) (ty_subst Ty (cwf_weaken M pS A) B) sext_to
      = sig_idx_at M A B sext_pp
    := (sig_idx_at_comp M A B sext_to pS)^ @ ap (sig_idx_at M A B) (cwf_p_pair M _ _).

  Definition sext_to_components := sig_total_path_inv M S sext_to_idx _ _ sext_to_tm_components.

  (** * 3. The isomorphism *)

  Lemma sext_from_to : cat_comp sext_from sext_to = cat_id F.
  Proof.
    apply path_cwf_ext.
    - exact (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_pair M _ _) @ sext_from_pp @ (id_left _)^).
    - refine (cwf_ext_tm_comp M _ _ @ ap (total_tm_fmor M _) sext_to_tm @ _).
      refine (sig_total_subst M S sext_from _ _ @ _ @ sext_q_total^ @ (cwf_ext_tm_id M _)^).
      srapply sig_total_path.
      + exact ((sig_idx_at_comp M A B sext_from sext_pp)^ @ ap (sig_idx_at M A B) sext_from_pp).
      + refine ((cwf_ext_tm_comp M sext_from pB)^ @ _ @ cwf_ext_tm_pair M _ _).
        exact (ap (cwf_ext_tm M) (cwf_p_pair M _ _)).
      + refine (pairs_subst_snd sext_from sext_pairs @ _ @ sext_from_tm).
        exact (ap (total_tm_fmor M sext_from) sext_q_el^ @ (cwf_ext_tm_subst M sext_from)^).
  Qed.

  Lemma sext_to_proj : cat_comp sext_to sext_proj = pB.
  Proof.
    apply path_cwf_ext.
    - exact (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_pair M _ _) @ cwf_p_pair M _ _).
    - refine (cwf_ext_tm_comp M _ _ @ ap (total_tm_fmor M _) (cwf_ext_tm_pair M _ _) @ _).
      exact (fst sext_to_components).
  Qed.

  Lemma sext_to_from : cat_comp sext_to sext_from = cat_id E.
  Proof.
    apply path_cwf_ext.
    - exact (assoc' _ _ _ @ ap (cat_comp _) (cwf_p_pair M _ _) @ sext_to_proj @ (id_left _)^).
    - refine (cwf_ext_tm_comp M _ _ @ ap (total_tm_fmor M _) sext_from_tm @ _).
      refine ((pairs_subst_snd sext_to (sig_unpair M S sext_q))^ @ _).
      exact (snd sext_to_components @ sext_q_el^ @ (cwf_ext_tm_id M _)^).
  Qed.

  (** [Γ.A.B ≅ Γ.Σ(A, B)]. *)
  Definition sigma_ext_iso : Iso E F
    := Build_Iso C E F sext_to (Build_IsIso C E F sext_to sext_from sext_to_from sext_from_to).

  Example sigma_ext_iso_mor : iso_mor sigma_ext_iso = sext_to := idpath.

End SigmaExt.

(** * 4. Represented contexts closed under comprehension *)

Section Closure.

  Context `{Funext} {C : PreCategory} (M : CwF C) (S : SigmaStr M).

  Local Notation Ty := (cwf_ty M).
  Local Notation one := (cwf_empty M).

  (** [Γ ≅ 1.X] gives [Γ.A ≅ 1.X.A[f] ≅ 1.Σ(X, A[f])], for [f : 1.X ≅ Γ]. *)
  Definition ctx_rep_ext {Γ : C} (r : CtxRep M Γ) (A : Ty Γ) : CtxRep M (cwf_ext M Γ A)
    := (sig_ty S r.1 (ty_subst Ty (iso_mor (iso_inverse r.2)) A);
        iso_comp (iso_inverse (cwf_ext_iso M (iso_inverse r.2) A))
          (sigma_ext_iso M S r.1 (ty_subst Ty (iso_mor (iso_inverse r.2)) A))).

  Example ctx_rep_ext_ty {Γ : C} (r : CtxRep M Γ) (A : Ty Γ)
    : (ctx_rep_ext r A).1 = sig_ty S r.1 (ty_subst Ty (iso_mor (iso_inverse r.2)) A) := idpath.

End Closure.
