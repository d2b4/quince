(** A universe closed under Σ, the analogue of [CwFUniverseCodes] for
    Σ-types. A code [Σ̂(a, b)] in [Γ], for [b] a code over [Γ.El a], is
    stable under substitution, [Σ̂(a, b)[s] = Σ̂(a[s], b[s⁺])], and
    decodes to the Σ-type, [El(Σ̂(a, b)) = Σ(El a, El b)]. Pairing is
    then an equivalence onto the terms of [El(Σ̂(a, b))], with its
    projections and their laws, and the closure is determined by its
    code former.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, section 2.1.6, page 13, rules
    U-Π and U-Π-Ty with Σ in place of Π: Hofmann states no rule for Σ
    and says closure under other type formers can be stipulated in the
    same way, so the rule here is this file's analogue.

    Contents:
    1. Closure under Σ

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, CwFSigma, CwFUniverse,
    CwFUniverseCodes; Categories Category, Functor, Elements; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFSigma CwFUniverse CwFUniverseCodes.

Section SigmaCodes.

  Context `{Funext} {C : PreCategory} (M : CwF C) (V : UnivStr M).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation UTm Γ := (Tm (Γ; univ_ty V Γ)).
  Local Notation El := (univ_el V).

  (** * 1. Closure under Σ *)

  Record UnivSigma (S : SigmaStr M) := {
    univ_sig : forall (Γ : C) (a : UTm Γ), UTm (cwf_ext M Γ (El a)) -> UTm Γ ;
    univ_sig_subst : forall (Γ Δ : C) (s : hom Δ Γ) (a : UTm Γ) (b : UTm (cwf_ext M Γ (El a))),
      univ_subst V s (univ_sig Γ a b) = univ_sig Δ (univ_subst V s a) (univ_subst_ext V s a b) ;
    univ_sig_el : forall (Γ : C) (a : UTm Γ) (b : UTm (cwf_ext M Γ (El a))),
      El (univ_sig Γ a b) = sig_ty S (El a) (El b) }.

  Theorem path_univ_sigma {S : SigmaStr M} (Y Y' : UnivSigma S)
    (e : forall (Γ : C) (a : UTm Γ) (b : UTm (cwf_ext M Γ (El a))),
        univ_sig S Y Γ a b = univ_sig S Y' Γ a b)
    : Y = Y'.
  Proof.
    destruct Y as [f fs fe], Y' as [g gs ge]. cbn in e.
    assert (q : f = g).
    { apply path_forall; intro Γ. apply path_forall; intro a. apply path_forall; intro b.
      exact (e Γ a b). }
    destruct q.
    destruct (path_ishprop fs gs), (path_ishprop fe ge). reflexivity.
  Qed.

  Section Sigma.

  Context {S : SigmaStr M} (Y : UnivSigma S).

  (** [El(Σ̂(a, b))[s] = Σ(El(a[s]), El(b[s⁺]))]. *)
  Lemma univ_sig_el_subst {Γ Δ : C} (s : hom Δ Γ) (a : UTm Γ) (b : UTm (cwf_ext M Γ (El a)))
    : ty_subst Ty s (El (univ_sig S Y Γ a b))
      = sig_ty S (El (univ_subst V s a)) (El (univ_subst_ext V s a b)).
  Proof.
    exact (univ_el_subst V s _ @ ap El (univ_sig_subst S Y Γ Δ s a b)
           @ univ_sig_el S Y Δ _ _).
  Qed.

  (** Pairing, an equivalence onto the terms of [El(Σ̂(a, b))]. *)
  Definition univ_sig_pair {Γ : C} {a : UTm Γ} {b : UTm (cwf_ext M Γ (El a))}
    (x : sig_tm_pairs M (El a) (El b)) : Tm (Γ; El (univ_sig S Y Γ a b))
    := transport (fun B => Tm (Γ; B)) (univ_sig_el S Y Γ a b)^ (sig_pair S x).

  Example univ_sig_pair_unfold {Γ : C} {a : UTm Γ} {b : UTm (cwf_ext M Γ (El a))}
    (x : sig_tm_pairs M (El a) (El b))
    : univ_sig_pair x = transport (fun B => Tm (Γ; B)) (univ_sig_el S Y Γ a b)^ (sig_pair S x)
    := idpath.

  Definition isequiv_univ_sig_pair {Γ : C} (a : UTm Γ) (b : UTm (cwf_ext M Γ (El a)))
    : IsEquiv (@univ_sig_pair Γ a b).
  Proof.
    pose proof (sig_pair_equiv M S Γ (El a) (El b)).
    exact (@isequiv_compose _ _ _ (sig_pair S (B := El b)) _
             (transport (fun B => Tm (Γ; B)) (univ_sig_el S Y Γ a b)^)
             (isequiv_transport (fun B => Tm (Γ; B)) _)).
  Defined. (* computes: its inverse is the projections after the transport back *)

  (** The first projection, a term of [El a]. *)
  Definition univ_sig_fst {Γ : C} {a : UTm Γ} {b : UTm (cwf_ext M Γ (El a))}
    (c : Tm (Γ; El (univ_sig S Y Γ a b))) : Tm (Γ; El a)
    := sig_fst S (transport (fun B => Tm (Γ; B)) (univ_sig_el S Y Γ a b) c).

  Example univ_sig_fst_unfold {Γ : C} {a : UTm Γ} {b : UTm (cwf_ext M Γ (El a))}
    (c : Tm (Γ; El (univ_sig S Y Γ a b)))
    : univ_sig_fst c = sig_fst S (transport (fun B => Tm (Γ; B)) (univ_sig_el S Y Γ a b) c)
    := idpath.

  (** The second projection, a term of [El(b)[⟨id, fst c⟩]]. *)
  Definition univ_sig_snd {Γ : C} {a : UTm Γ} {b : UTm (cwf_ext M Γ (El a))}
    (c : Tm (Γ; El (univ_sig S Y Γ a b))) : Tm (Γ; ty_subst Ty (cwf_inst M (univ_sig_fst c)) (El b))
    := sig_snd S (transport (fun B => Tm (Γ; B)) (univ_sig_el S Y Γ a b) c).

  Example univ_sig_snd_unfold {Γ : C} {a : UTm Γ} {b : UTm (cwf_ext M Γ (El a))}
    (c : Tm (Γ; El (univ_sig S Y Γ a b)))
    : univ_sig_snd c = sig_snd S (transport (fun B => Tm (Γ; B)) (univ_sig_el S Y Γ a b) c)
    := idpath.

  (** [fst ⟨x, y⟩ = x]. *)
  Theorem univ_sig_fst_pair {Γ : C} {a : UTm Γ} {b : UTm (cwf_ext M Γ (El a))}
    (x : sig_tm_pairs M (El a) (El b))
    : univ_sig_fst (univ_sig_pair x) = x.1.
  Proof.
    unfold univ_sig_fst, univ_sig_pair. rewrite transport_pV. exact (sig_fst_pair M S x).
  Qed.

  (** [⟨fst c, snd c⟩ = c]. *)
  Theorem univ_sig_pair_eta {Γ : C} {a : UTm Γ} {b : UTm (cwf_ext M Γ (El a))}
    (c : Tm (Γ; El (univ_sig S Y Γ a b)))
    : univ_sig_pair (univ_sig_fst c; univ_sig_snd c) = c.
  Proof.
    unfold univ_sig_pair, univ_sig_fst, univ_sig_snd. rewrite (sig_pair_eta M S).
    exact (transport_Vp (fun B => Tm (Γ; B)) _ c).
  Qed.

  End Sigma.

End SigmaCodes.

Arguments UnivSigma {_ C M} V S : rename.
Arguments univ_sig {_ C M V S} Y {Γ} a b : rename.
Arguments univ_sig_subst {_ C M V S} Y {Γ Δ} s a b : rename.
Arguments univ_sig_el {_ C M V S} Y {Γ} a b : rename.
Arguments univ_sig_pair {_ C M V S} Y {Γ a b} x : rename.
Arguments univ_sig_fst {_ C M V S} Y {Γ a b} c : rename.
Arguments univ_sig_snd {_ C M V S} Y {Γ a b} c : rename.
