(** Σ-types in the presheaf model of dependent type theory: pairing
    and the Σ-structure. A pair of terms [a] of [A] and [b] of
    [B[⟨id, a⟩]] is the section [γ ↦ (a γ, b γ)] of [Σ(A, B)], decoded
    through the codes' equivalence; its inverse takes the two
    components of a section. Both are natural, pairing is stable under
    substitution, and the presheaf model has a Σ-structure.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, section 4.2 (page 46): the
    presheaf model has Σ-types, defined pointwise.

    Contents:
    1. Pairing and its components
    2. Pairing an equivalence
    3. Stability under substitution
    4. The Σ-structure

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, CwFSigma, PresheafTypes,
    PresheafTerms, PresheafCwF, PresheafLift, PresheafSigma;
    Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFSigma PresheafTypes PresheafTerms
  PresheafCwF PresheafLift PresheafSigma.

Section PresheafSigmaPair.

  Context `{Funext} (U : HSet) (El : U -> HSet) (K : PreCategory)
    (sigc : forall u : U, (El u -> U) -> U)
    (El_sigc : forall (u : U) (b : El u -> U), El (sigc u b) <~> {x : El u & El (b x)}).

  Local Notation PSh := (presheaf_precategory K).
  Local Notation M := (psh_cwf U El K).
  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation SigTy := (psh_sig_ty U El K sigc El_sigc).

  (** Transport along a path of codes [σ(u, b) = σ(u, b')] of a pair, given paths of
      the families and of the first components. *)
  Lemma transport_El_sigc {u : U} {b b' : El u -> U} (q : b = b') {x x' : El u} (p : x = x')
    (y : El (b x)) (l : sigc u b = sigc u b') (l' : b x = b' x')
    : transport El l ((El_sigc u b)^-1 (x; y)) = (El_sigc u b')^-1 (x'; transport El l' y).
  Proof.
    destruct q, p. destruct (path_ishprop idpath l), (path_ishprop idpath l'). reflexivity.
  Qed.

  (** * 1. Pairing and its components *)

  Section Pairs.

    Context {Γ : PSh} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)).

    Local Notation P e := (fun z => El (cpsh_ob B (psh_ext_el U El K A e z))).


    (** [γ ↦ (a γ, b γ)]. *)
    Definition psh_sig_pair (x : sig_tm_pairs M A B) : Tm (Γ; SigTy A B).
    Proof.
      exists (fun e => (El_sigc _ _)^-1 (psh_inst_val U El K x.1 e; x.2.1 e)).
      intros a b f. apply (ap (El_sigc _ _)^-1).
      refine (ap (psh_sig_act U El K A B f) (eisretr _ _) @ _).
      snapply path_sigma.
      - exact (ap (cpsh_mor A f) (psh_inst_val_eq U El K x.1 a) @ x.1.2 a b f
               @ (psh_inst_val_eq U El K x.1 b)^).
      - refine (cpsh_mor_ext_transport U El K B (psh_lift U El K A f _)
                  (fmor (elements_on_nattrans (cwf_inst M x.1)) f) _ idpath _ _ @ _);
          [reflexivity |].
        exact (x.2.2 a b f).
    Defined. (* data: Σ-introduction of the presheaf model *)

    Example psh_sig_pair_value (x : sig_tm_pairs M A B) (e : elements Γ)
      : (psh_sig_pair x).1 e = (El_sigc _ _)^-1 (psh_inst_val U El K x.1 e; x.2.1 e)
      := idpath.

    (** The naturality of a section of [Σ(A, B)], on decoded pairs. *)
    Definition psh_sig_nat (c : Tm (Γ; SigTy A B)) {a b : elements Γ} (f : hom a b)
      : psh_sig_act U El K A B f (El_sigc _ _ (c.1 a)) = El_sigc _ _ (c.1 b)
      := (eisretr _ _)^ @ ap (El_sigc _ _) (c.2 a b f).

    Definition psh_sig_fst (c : Tm (Γ; SigTy A B)) : Tm (Γ; A).
    Proof.
      exists (fun e => (El_sigc _ _ (c.1 e)).1).
      intros a b f. exact (psh_sig_nat c f)..1.
    Defined. (* data: the first projection *)

    Example psh_sig_fst_value (c : Tm (Γ; SigTy A B)) (e : elements Γ)
      : (psh_sig_fst c).1 e = (El_sigc _ _ (c.1 e)).1 := idpath.

    Definition psh_sig_snd (c : Tm (Γ; SigTy A B))
      : Tm (Γ; ty_subst Ty (cwf_inst M (psh_sig_fst c)) B).
    Proof.
      exists (fun e => transport (P e) (psh_inst_val_eq U El K (psh_sig_fst c) e)^
                         (El_sigc _ _ (c.1 e)).2).
      intros a b f.
      refine ((cpsh_mor_ext_transport U El K B (psh_lift U El K A f _)
                 (fmor (elements_on_nattrans (cwf_inst M (psh_sig_fst c))) f) _
                 (psh_inst_val_eq U El K (psh_sig_fst c) a)^
                 ((psh_sig_nat c f)..1 @ (psh_inst_val_eq U El K (psh_sig_fst c) b)^) _)^ @ _);
        [reflexivity |].
      refine (transport_pp (P b) _ _ _ @ _). apply ap. exact (psh_sig_nat c f)..2.
    Defined. (* data: the second projection *)

    Example psh_sig_snd_value (c : Tm (Γ; SigTy A B)) (e : elements Γ)
      : (psh_sig_snd c).1 e
        = transport (P e) (psh_inst_val_eq U El K (psh_sig_fst c) e)^ (El_sigc _ _ (c.1 e)).2
      := idpath.

    (** * 2. Pairing an equivalence *)

    Lemma psh_sig_pair_eta (c : Tm (Γ; SigTy A B))
      : psh_sig_pair (psh_sig_fst c; psh_sig_snd c) = c.
    Proof.
      apply path_pshtm; intro e. cbn.
      refine (_ @ eissect (El_sigc _ _) (c.1 e)). apply ap.
      snapply path_sigma; [exact (psh_inst_val_eq U El K (psh_sig_fst c) e) |].
      exact (transport_pV _ _ _).
    Qed.

    Lemma psh_sig_unpair_pair (x : sig_tm_pairs M A B)
      : ((psh_sig_fst (psh_sig_pair x); psh_sig_snd (psh_sig_pair x)) : sig_tm_pairs M A B)
        = x.
    Proof.
      snapply path_sigma.
      - apply path_pshtm; intro e.
        exact ((eisretr (El_sigc _ _) (psh_inst_val U El K x.1 e; x.2.1 e))..1
               @ psh_inst_val_eq U El K x.1 e).
      - apply path_pshtm; intro e.
        refine (pshtm_transport_value U El K (fun a => ty_subst Ty (cwf_inst M a) B) _ _ e
                  (ap (fun z => cpsh_ob B (psh_ext_el U El K A e z))
                     (psh_inst_val_eq U El K (psh_sig_fst (psh_sig_pair x)) e
                      @ (eisretr (El_sigc _ _) _)..1)) @ _).
        refine ((transport_compose El (fun z => cpsh_ob B (psh_ext_el U El K A e z)) _ _)^ @ _).
        refine ((transport_pp (P e) _ _ _)^ @ _).
        refine (ap (fun r => transport (P e) r _) (concat_V_pp _ _) @ _).
        exact (eisretr (El_sigc _ _) (psh_inst_val U El K x.1 e; x.2.1 e))..2.
    Qed.

    Lemma isequiv_psh_sig_pair : IsEquiv psh_sig_pair.
    Proof.
      exact (isequiv_adjointify psh_sig_pair (fun c => (psh_sig_fst c; psh_sig_snd c))
               psh_sig_pair_eta psh_sig_unpair_pair).
    Defined. (* computes: its inverse is the two projections *)

  End Pairs.

  (** * 3. Stability under substitution *)

  Lemma psh_sig_pair_subst {Γ Δ : PSh} (s : hom Δ Γ) (A : Ty Γ) (B : Ty (cwf_ext M Γ A))
    (x : sig_tm_pairs M A B)
    : transport (fun B' => Tm (Δ; B')) (psh_sig_ty_subst U El K sigc El_sigc s A B)
        (tm_subst Ty (cwf_tm M) s (psh_sig_pair A B x))
      = psh_sig_pair (ty_subst Ty s A) (ty_subst Ty (cwf_weaken M s A) B)
          (sig_tm_pairs_subst M s x).
  Proof.
    apply path_pshtm; intros [I δ].
    assert (q : (fun z : El (cpsh_ob A (I; s I δ)) => cpsh_ob B (I; (s I δ; z)))
                = (fun z => cpsh_ob B (I; cwf_weaken M s A I (δ; z)))).
    { apply path_forall; intro z.
      exact (ap (fun t : NatTrans (cwf_ext M Δ (ty_subst Ty s A)) (cwf_ext M Γ A) =>
                   cpsh_ob B (I; t I (δ; z))) (psh_weaken_eq U El K s A)^). }
    pose (p := psh_inst_val_eq U El K x.1 (I; s I δ)
               @ (psh_inst_val_eq U El K (tm_subst Ty (cwf_tm M) s x.1) (I; δ))^).
    refine (pshtm_transport_value U El K (fun B' : Ty Δ => B')
              (psh_sig_ty_subst U El K sigc El_sigc s A B)
              (tm_subst Ty (cwf_tm M) s (psh_sig_pair A B x)) (I; δ) (ap (sigc _) q) @ _).
    refine (transport_El_sigc q p (x.2.1 (I; s I δ)) (ap (sigc _) q)
              (ap10 q _ @ ap (fun z => cpsh_ob B (I; cwf_weaken M s A I (δ; z))) p) @ _).
    refine (ap (El_sigc _ _)^-1 _). snapply path_sigma; [reflexivity |].
    exact (pshtm_transport_value U El K (fun B' : Ty Δ => B') (cwf_inst_subst_ty M s x.1 B)
             (tm_subst Ty (cwf_tm M) s x.2) (I; δ) _)^.
  Qed.

  (** * 4. The Σ-structure *)

  Definition psh_sig_str : SigmaStr M
    := @Build_SigmaStr _ _ M (fun Γ A B => SigTy A B) (fun Γ A B => psh_sig_pair A B)
         (fun Γ A B => isequiv_psh_sig_pair A B)
         (fun Γ Δ s A B => psh_sig_ty_subst U El K sigc El_sigc s A B)
         (fun Γ Δ s A B x => psh_sig_pair_subst s A B x).

  Example psh_sig_str_ty {Γ : PSh} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)) (I : K) (γ : Γ I)
    : cpsh_ob (sig_ty psh_sig_str A B) (I; γ)
      = sigc (cpsh_ob A (I; γ)) (fun x => cpsh_ob B (I; (γ; x)))
    := idpath.

  (** The first projection reads the first component of the decoded pair. *)
  Example psh_sig_str_fst {Γ : PSh} (A : Ty Γ) (B : Ty (cwf_ext M Γ A))
    (c : Tm (Γ; sig_ty psh_sig_str A B)) (e : elements Γ)
    : (sig_fst psh_sig_str c).1 e = (El_sigc _ _ (c.1 e)).1
    := idpath.

End PresheafSigmaPair.
