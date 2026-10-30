(** Derivations over the signature with Henkin constants. Substituting
    terms for constants and variables at once ([Logic/HenkinSig]) carries
    a derivation to a derivation, in either mode. Three uses follow. A
    constant [c] absent from the context and from [φ] is a variable in
    disguise: [Γ ⊢ φ[c]] gives [Γ ⊢ ∀φ]. A Henkin axiom
    [φ[c] → ∀φ] with such a constant can be dropped from a classical
    derivation of [⊥]. And a derivation between formulas of the original
    signature, through formulas with constants, returns to the original
    signature one scope up, every constant read as the new variable.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory
    (extended version)", arXiv 2006.04399v2, the proof of Lemma 11, step
    b (p. 8): the Henkin axiom [φₙ[n] → ∀φₙ] is eliminated using that
    [n] is fresh for [φₙ] and for the closed theory. There [n] is a free
    variable and [⊥] may be any closed formula; here [n] is the constant
    [c n] and [⊥] is [⊥].

    Contents:
    1. Derivations along [fcsub]
    2. The original signature inside the extended one
    3. Generalising a fresh constant
    4. Henkin axioms
    5. Back to the original signature

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, NdNegation, HenkinSig;
    TypeTheory Binding, Substitution; Hierarchy FinSets, List,
    ListLength; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction NdNegation HenkinSig.

Local Open Scope list_scope.

(** * 1. Derivations along [fcsub] *)

Section NdCsub.

  Context `{Funext} {Sg Sg2 : FolSig} (F : SigMap Sg Sg2) (md : ndmode).

  Definition ctx_csub {m n : nat} (Γ : list (form (hsig Sg) m)) (κ : nat -> term Sg2 n)
    (σ : Fin m -> term Sg2 n) : list (form Sg2 n)
    := list_map (fun ψ => fcsub F ψ κ σ) Γ.

  Example ctx_csub_nil {m n : nat} (κ : nat -> term Sg2 n) (σ : Fin m -> term Sg2 n)
    : ctx_csub nil κ σ = nil
    := idpath.

  Lemma ctx_shift_fcsub {m n : nat} (Γ : list (form (hsig Sg) m)) (κ : nat -> term Sg2 n)
    (σ : Fin m -> term Sg2 n)
    : ctx_csub (ctx_shift Γ) (kshift κ) (lift_sub 1 σ) = ctx_shift (ctx_csub Γ κ σ).
  Proof.
    induction Γ as [|ψ Γ IH].
    - reflexivity.
    - exact (ap011 cons (fcsub_fshift F ψ κ σ) IH).
  Qed.

  Theorem nd_fcsub {m : nat} {Γ : list (form (hsig Sg) m)} {φ : form (hsig Sg) m}
    (d : nd md Γ φ)
    : forall {n} (κ : nat -> term Sg2 n) (σ : Fin m -> term Sg2 n),
        nd md (ctx_csub Γ κ σ) (fcsub F φ κ σ).
  Proof.
    induction d as [m Γ φ i | m Γ φ ψ d IH | m Γ φ ψ d1 IH1 d2 IH2 | m Γ φ d IH
                   | m Γ φ ψ d1 IH1 d2 IH2 | m Γ φ ψ d IH | m Γ φ ψ d IH
                   | m Γ φ ψ d IH | m Γ φ ψ d IH | m Γ φ ψ χ d1 IH1 d2 IH2 d3 IH3
                   | m Γ φ d IH | m Γ φ t d IH | m Γ φ t d IH | m Γ φ ψ d1 IH1 d2 IH2
                   | m Γ φ ψ p]; intros n κ σ; cbn.
    - exact (nd_ax (inlist_map _ Γ φ i)).
    - exact (nd_impI (IH _ κ σ)).
    - exact (nd_impE (IH1 _ κ σ) (IH2 _ κ σ)).
    - exact (nd_botE (IH _ κ σ)).
    - exact (nd_andI (IH1 _ κ σ) (IH2 _ κ σ)).
    - exact (nd_andE1 (IH _ κ σ)).
    - exact (nd_andE2 (IH _ κ σ)).
    - exact (nd_orI1 (IH _ κ σ)).
    - exact (nd_orI2 (IH _ κ σ)).
    - exact (nd_orE (IH1 _ κ σ) (IH2 _ κ σ) (IH3 _ κ σ)).
    - apply nd_allI.
      exact (transport (fun Δ => nd md Δ _) (ctx_shift_fcsub Γ κ σ) (IH _ _ _)).
    - refine (transport (nd md _) (fcsub_finst F φ t κ σ)^ _).
      exact (nd_allE (tcsub F t κ σ) (IH _ κ σ)).
    - apply (nd_exI (tcsub F t κ σ)).
      exact (transport (nd md _) (fcsub_finst F φ t κ σ) (IH _ κ σ)).
    - apply (nd_exE (IH1 _ κ σ)).
      refine (transport (fun Δ => nd md (_ :: Δ) _) (ctx_shift_fcsub Γ κ σ) _).
      exact (transport (nd md _) (fcsub_fshift F ψ κ σ) (IH2 _ (kshift κ) (lift_sub 1 σ))).
    - exact (nd_peirce _ _ p).
  Defined. (* data: the carried derivation is the result *)

End NdCsub.

(** * 2. The original signature inside the extended one *)

Section Embed.

  Context {Sg : FolSig}.

  Fixpoint temb {m : nat} (t : term Sg m) : term (hsig Sg) m
    := match t with
       | @tvar _ _ x => tvar x
       | @top _ _ f ts => top (Sg := term_sig (hsig Sg)) (inl f) (fun i => temb (ts i))
       end.

  Fixpoint femb {m : nat} (φ : form Sg m) : form (hsig Sg) m
    := match φ with
       | @fbot _ _ => fbot
       | @fatom _ _ P ts => fatom (Sg := hsig Sg) P (fun i => temb (ts i))
       | @fimp _ _ φ ψ => fimp (femb φ) (femb ψ)
       | @fand _ _ φ ψ => fand (femb φ) (femb ψ)
       | @forr _ _ φ ψ => forr (femb φ) (femb ψ)
       | @fall _ _ φ => fall (femb φ)
       | @fex _ _ φ => fex (femb φ)
       end.

  Example femb_fneg {m : nat} (φ : form Sg m) : femb (fneg φ) = fneg (femb φ)
    := idpath.

  (** An embedded formula has no constants. *)
  Lemma tbound_temb {m : nat} (t : term Sg m) : tbound 0 (temb t).
  Proof.
    induction t as [m x | m f ts IH]; cbn.
    - exact tt.
    - exact IH.
  Defined. (* data: the bound is a family of unit values *)

  Lemma fbound_femb {m : nat} (φ : form Sg m) : fbound 0 (femb φ).
  Proof.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; cbn.
    - exact tt.
    - exact (fun i => tbound_temb (ts i)).
    - exact (IHφ, IHψ).
    - exact (IHφ, IHψ).
    - exact (IHφ, IHψ).
    - exact IH.
    - exact IH.
  Defined. (* data: the bound is a family of unit values *)

  Context `{Funext}.

  (** Read back in the original signature, an embedded formula is
      substituted as before. *)
  Lemma tcsub_temb {m : nat} (t : term Sg m) {n : nat} (κ : nat -> term Sg n)
    (σ : Fin m -> term Sg n) : tcsub (sigmap_id Sg) (temb t) κ σ = subst t σ.
  Proof.
    induction t as [m x | m f ts IH]; cbn.
    - reflexivity.
    - apply (ap (top _)), path_forall; intro i; apply IH.
  Qed.

  Lemma fcsub_femb {m : nat} (φ : form Sg m) {n : nat} (κ : nat -> term Sg n)
    (σ : Fin m -> term Sg n) : fcsub (sigmap_id Sg) (femb φ) κ σ = fsubst φ σ.
  Proof.
    revert n κ σ.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intros n κ σ; cbn.
    - reflexivity.
    - exact (ap (fatom P) (path_forall _ _ (fun i => tcsub_temb _ _ _))).
    - exact (ap011 fimp (IHφ _ _ _) (IHψ _ _ _)).
    - exact (ap011 fand (IHφ _ _ _) (IHψ _ _ _)).
    - exact (ap011 forr (IHφ _ _ _) (IHψ _ _ _)).
    - exact (ap fall (IH _ _ _)).
    - exact (ap fex (IH _ _ _)).
  Qed.

  (** Substitution in the extended signature is [fcsub] with every
      constant kept. *)
  Lemma kshift_hconst {n : nat} (k : nat) : kshift (Sg2 := hsig Sg) (n := n) hconst k = hconst k.
  Proof.
    unfold kshift, hconst; cbn. apply (ap (top _)), path_forall; intros [].
  Qed.

  Lemma tcsub_hsig {m : nat} (t : term (hsig Sg) m) {n : nat} (σ : Fin m -> term (hsig Sg) n)
    : tcsub (sigmap_hsig Sg) t hconst σ = subst t σ.
  Proof.
    induction t as [m x | m [f | k] ts IH]; cbn.
    - reflexivity.
    - apply (ap (top _)), path_forall; intro i; apply IH.
    - apply (ap (top _)), path_forall; intros [].
  Qed.

  Lemma fcsub_hsig {m : nat} (φ : form (hsig Sg) m) {n : nat} (σ : Fin m -> term (hsig Sg) n)
    : fcsub (sigmap_hsig Sg) φ hconst σ = fsubst φ σ.
  Proof.
    revert n σ.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intros n σ; cbn.
    - reflexivity.
    - exact (ap (fatom P) (path_forall _ _ (fun i => tcsub_hsig _ _))).
    - exact (ap011 fimp (IHφ _ _) (IHψ _ _)).
    - exact (ap011 fand (IHφ _ _) (IHψ _ _)).
    - exact (ap011 forr (IHφ _ _) (IHψ _ _)).
    - exact (ap fall (fcsub_ext _ _ _ _ _ _ kshift_hconst (fun _ => idpath) @ IH _ _)).
    - exact (ap fex (fcsub_ext _ _ _ _ _ _ kshift_hconst (fun _ => idpath) @ IH _ _)).
  Qed.

End Embed.

(** * 3. Generalising a fresh constant *)

Section Generalise.

  Context `{Funext} {Sg : FolSig}.

  (** [c] becomes the new variable; every other constant stays. *)
  Definition kfresh {n : nat} (c k : nat) : term (hsig Sg) (S n)
    := match dec_paths k c with inl _ => tvar var0 | inr _ => hconst k end.

  Example kfresh_self {n : nat} (c : nat)
    : kfresh (n := n) c c = tvar var0
    := match dec_paths c c as s return (match s with inl _ => tvar var0 | inr _ => hconst c end
                                        = tvar var0) with
       | inl _ => idpath
       | inr ne => Empty_rec (ne idpath)
       end.

  Lemma kfresh_below {n : nat} (c k : nat) (lt : (k < c)%nat) : kfresh (n := n) c k = hconst k.
  Proof.
    unfold kfresh. destruct (dec_paths k c) as [e | ne].
    - destruct e. apply Empty_rec, (lt_irrefl _ lt).
    - reflexivity.
  Qed.

  (** A formula with constants below [c] is only weakened. *)
  Lemma fcsub_kfresh {n : nat} (c : nat) (ψ : form (hsig Sg) n) (b : fbound c ψ)
    : fcsub (sigmap_hsig Sg) ψ (kfresh c) (fun x => tvar (fin_incl x)) = fshift ψ.
  Proof.
    refine (fcsub_bound _ ψ b _ _ _ (fun k lt => kfresh_below c k lt) @ _).
    exact (fcsub_hsig _ _).
  Qed.

  Definition AllBound {n : nat} (c : nat) (Γ : list (form (hsig Sg) n)) : Type
    := forall ψ, InList ψ Γ -> fbound c ψ.

  Example allbound_nil {n : nat} (c : nat) : AllBound c (@nil (form (hsig Sg) n))
    := fun ψ (i : InList ψ nil) => Empty_rec i.

  Lemma ctx_csub_kfresh {n : nat} (c : nat) (Γ : list (form (hsig Sg) n)) (b : AllBound c Γ)
    : ctx_csub (sigmap_hsig Sg) Γ (kfresh c) (fun x => tvar (fin_incl x)) = ctx_shift Γ.
  Proof.
    induction Γ as [|ψ Γ IH].
    - reflexivity.
    - exact (ap011 cons (fcsub_kfresh c ψ (b ψ (inlist_here _ _)))
                       (IH (fun χ i => b χ (inlist_there _ i)))).
  Qed.

  (** [Γ ⊢ φ[c]] with [c] fresh gives [Γ ⊢ ∀φ]. *)
  Theorem nd_gen_const (md : ndmode) {n : nat} (c : nat) {Γ : list (form (hsig Sg) n)}
    {φ : form (hsig Sg) (S n)} (bΓ : AllBound c Γ) (bφ : fbound c φ)
    (d : nd md Γ (finst φ (hconst c))) : nd md Γ (fall φ).
  Proof.
    apply nd_allI.
    pose proof (nd_fcsub (sigmap_hsig Sg) md d (kfresh c) (fun x => tvar (fin_incl x))) as d'.
    rewrite (ctx_csub_kfresh c Γ bΓ) in d'.
    refine (transport (nd md _) _ d').
    refine (fcsub_fsubst _ _ _ _ _ @ _).
    refine (fcsub_bound _ φ bφ _ _ _ (fun k lt => kfresh_below c k lt) @ _).
    refine (fcsub_hsig _ _ @ _ @ fsubst_var φ).
    apply fsubst_ext. intros [y | []]; cbn.
    - reflexivity.
    - exact (kfresh_self c).
  Defined. (* data: a derivation *)

  (** * 4. Henkin axioms *)

  (** The Henkin axiom of [φ] with witness [c]: [φ[c] → ∀φ]. *)
  Definition henkin_ax {n : nat} (φ : form (hsig Sg) (S n)) (c : nat) : form (hsig Sg) n
    := fimp (finst φ (hconst c)) (fall φ).

  Example henkin_ax_shape {n : nat} (φ : form (hsig Sg) (S n)) (c : nat)
    : henkin_ax φ c = fimp (finst φ (hconst c)) (fall φ)
    := idpath.

  (** A Henkin axiom whose constant is fresh for the rest of the context
      and for [φ] can be dropped from a classical derivation of [⊥]. *)
  Theorem henkin_elim {n : nat} (c : nat) {Γ : list (form (hsig Sg) n)}
    {φ : form (hsig Sg) (S n)} (bΓ : AllBound c Γ) (bφ : fbound c φ)
    (d : nd clas (henkin_ax φ c :: Γ) fbot) : nd clas Γ fbot.
  Proof.
    pose (nh := nd_impI d : nd clas Γ (fneg (henkin_ax φ c))).
    assert (dc : nd clas Γ (finst φ (hconst c))).
    { apply nd_dne, nd_impI.
      refine (nd_impE (nd_wk clas _ nh) (nd_impI (nd_botE _))).
      exact (nd_impE nd_h1 (nd_ax (inlist_here _ _))). }
    exact (nd_impE nh (nd_impI (nd_wk clas _ (nd_gen_const clas c bΓ bφ dc)))).
  Defined. (* data: a derivation *)

End Generalise.

(** * 5. Back to the original signature *)

Section Back.

  Context `{Funext} {Sg : FolSig}.

  (** A derivation over the extended signature between embedded
      formulas gives one over [Sg] a scope up, each constant read as the
      new variable. *)
  Theorem nd_unhenkin (md : ndmode) {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
    (d : nd md (list_map femb Γ) (femb φ)) : nd md (ctx_shift Γ) (fshift φ).
  Proof.
    pose proof (nd_fcsub (sigmap_id Sg) md d (fun _ => tvar var0)
                  (fun x => tvar (fin_incl x))) as d'.
    refine (transport (fun Δ => nd md Δ _) _ (transport (nd md _) (fcsub_femb _ _ _) d')).
    unfold ctx_csub. refine ((list_map_compose _ _ _)^ @ _). clear d d'.
    induction Γ as [|ψ Γ IH].
    - reflexivity.
    - exact (ap011 cons (fcsub_femb _ _ _) IH).
  Defined. (* data: a derivation *)

End Back.
