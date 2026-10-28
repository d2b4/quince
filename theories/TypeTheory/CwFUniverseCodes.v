(** A universe closed under Π. Over a Tarski universe [(U, El)]
    in a category with families, a code [b] over [Γ.El a] substitutes
    along the weakening [s⁺ : Δ.El(a[s]) -> Γ.El a], which is
    [cwf_weaken] with its domain transported along
    [(El a)[s] = El(a[s])]. Closure under Π is Hofmann's rule U-Π, a
    code [Π̂(a, b)] in [Γ] stable under substitution,
    [Π̂(a, b)[s] = Π̂(a[s], b[s⁺])], together with his rule U-Π-Ty,
    [El(Π̂(a, b)) = Π(El a, El b)] as types. From U-Π-Ty the term
    formers of U-Π-I, U-Π-E and U-Π-C follow: abstraction [λ̂] is an
    equivalence onto the terms of [El(Π̂(a, b))], application [Âpp] is
    defined from it, and β holds. Since terms and types form sets, the
    closure is determined by its code former. [CwFUniverseSigma] does
    the same for Σ.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, section 2.1.6, page 13: rule
    U-Π with its term formers, and rule U-Π-Ty, which replaces them.

    Contents:
    1. Weakening along a decoded code
    2. Closure under Π

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, CwFPi, CwFUniverse;
    Categories Category, Functor, Elements; Hierarchy Operations,
    Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFPi CwFUniverse.

Section Codes.

  Context `{Funext} {C : PreCategory} (M : CwF C) (V : UnivStr M).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation UTm Γ := (Tm (Γ; univ_ty V Γ)).
  Local Notation El := (univ_el V).

  (** * 1. Weakening along a decoded code *)

  (** [s⁺ : Δ.El(a[s]) -> Γ.El a]. *)
  Definition univ_weaken {Γ Δ : C} (s : hom Δ Γ) (a : UTm Γ)
    : hom (cwf_ext M Δ (El (univ_subst V s a))) (cwf_ext M Γ (El a))
    := transport (fun B => hom (cwf_ext M Δ B) (cwf_ext M Γ (El a)))
         (univ_el_subst V s a) (cwf_weaken M s (El a)).

  Lemma ext_transport_comp {Δ Θ Ξ : C} {B B' : Ty Δ} (e : B = B')
    (f : hom (cwf_ext M Δ B) Θ) (g : hom Θ Ξ) (k : hom Δ Ξ)
    (h : cat_comp f g = cat_comp (cwf_p M Δ B) k)
    : cat_comp (transport (fun B0 => hom (cwf_ext M Δ B0) Θ) e f) g = cat_comp (cwf_p M Δ B') k.
  Proof. destruct e. exact h. Qed.

  Lemma ext_transport_ty {Δ Θ : C} {B B' : Ty Δ} (e : B = B') (f : hom (cwf_ext M Δ B) Θ)
    (X : Ty Θ)
    : transport (fun B0 => Ty (cwf_ext M Δ B0)) e (ty_subst Ty f X)
      = ty_subst Ty (transport (fun B0 => hom (cwf_ext M Δ B0) Θ) e f) X.
  Proof. destruct e. reflexivity. Qed.

  (** [s⁺ · p = p · s]. *)
  Lemma univ_weaken_p {Γ Δ : C} (s : hom Δ Γ) (a : UTm Γ)
    : cat_comp (univ_weaken s a) (cwf_p M Γ (El a))
      = cat_comp (cwf_p M Δ (El (univ_subst V s a))) s.
  Proof. exact (ext_transport_comp _ _ _ _ (cwf_p_weaken M s (El a))). Qed.

  (** [b[s⁺]], a code over [Δ.El(a[s])]. *)
  Definition univ_subst_ext {Γ Δ : C} (s : hom Δ Γ) (a : UTm Γ)
    (b : UTm (cwf_ext M Γ (El a))) : UTm (cwf_ext M Δ (El (univ_subst V s a)))
    := univ_subst V (univ_weaken s a) b.

  Example univ_subst_ext_unfold {Γ Δ : C} (s : hom Δ Γ) (a : UTm Γ)
    (b : UTm (cwf_ext M Γ (El a)))
    : univ_subst_ext s a b = univ_subst V (univ_weaken s a) b := idpath.

  (** [El(b[s⁺])] is [(El b)[s⁺]] for [cwf_weaken]'s [s⁺], moved along
      [(El a)[s] = El(a[s])]. *)
  Lemma univ_el_subst_ext {Γ Δ : C} (s : hom Δ Γ) (a : UTm Γ) (b : UTm (cwf_ext M Γ (El a)))
    : El (univ_subst_ext s a b)
      = transport (fun B => Ty (cwf_ext M Δ B)) (univ_el_subst V s a)
          (ty_subst Ty (cwf_weaken M s (El a)) (El b)).
  Proof. exact ((univ_el_subst V (univ_weaken s a) b)^ @ (ext_transport_ty _ _ _)^). Qed.

  (** * 2. Closure under Π *)

  Record UnivPi (P : PiStr M) := {
    univ_pi : forall (Γ : C) (a : UTm Γ), UTm (cwf_ext M Γ (El a)) -> UTm Γ ;
    univ_pi_subst : forall (Γ Δ : C) (s : hom Δ Γ) (a : UTm Γ) (b : UTm (cwf_ext M Γ (El a))),
      univ_subst V s (univ_pi Γ a b) = univ_pi Δ (univ_subst V s a) (univ_subst_ext s a b) ;
    univ_pi_el : forall (Γ : C) (a : UTm Γ) (b : UTm (cwf_ext M Γ (El a))),
      El (univ_pi Γ a b) = pi_ty P (El a) (El b) }.

  (** Terms and types form sets, so the code former determines the rest. *)
  Theorem path_univ_pi {P : PiStr M} (W W' : UnivPi P)
    (e : forall (Γ : C) (a : UTm Γ) (b : UTm (cwf_ext M Γ (El a))),
        univ_pi P W Γ a b = univ_pi P W' Γ a b)
    : W = W'.
  Proof.
    destruct W as [f fs fe], W' as [g gs ge]. cbn in e.
    assert (q : f = g).
    { apply path_forall; intro Γ. apply path_forall; intro a. apply path_forall; intro b.
      exact (e Γ a b). }
    destruct q.
    destruct (path_ishprop fs gs), (path_ishprop fe ge). reflexivity.
  Qed.

  Section Pi.

  Context {P : PiStr M} (W : UnivPi P).

  (** [El(Π̂(a, b))[s] = Π(El(a[s]), El(b[s⁺]))]. *)
  Lemma univ_pi_el_subst {Γ Δ : C} (s : hom Δ Γ) (a : UTm Γ) (b : UTm (cwf_ext M Γ (El a)))
    : ty_subst Ty s (El (univ_pi P W Γ a b))
      = pi_ty P (El (univ_subst V s a)) (El (univ_subst_ext s a b)).
  Proof.
    exact (univ_el_subst V s _ @ ap El (univ_pi_subst P W Γ Δ s a b)
           @ univ_pi_el P W Δ _ _).
  Qed.

  (** U-Π-I: [λ̂], an equivalence. *)
  Definition univ_lam {Γ : C} {a : UTm Γ} {b : UTm (cwf_ext M Γ (El a))}
    (t : Tm (cwf_ext M Γ (El a); El b)) : Tm (Γ; El (univ_pi P W Γ a b))
    := transport (fun B => Tm (Γ; B)) (univ_pi_el P W Γ a b)^ (pi_lam P t).

  Example univ_lam_unfold {Γ : C} {a : UTm Γ} {b : UTm (cwf_ext M Γ (El a))}
    (t : Tm (cwf_ext M Γ (El a); El b))
    : univ_lam t = transport (fun B => Tm (Γ; B)) (univ_pi_el P W Γ a b)^ (pi_lam P t)
    := idpath.

  Definition isequiv_univ_lam {Γ : C} (a : UTm Γ) (b : UTm (cwf_ext M Γ (El a)))
    : IsEquiv (@univ_lam Γ a b).
  Proof.
    pose proof (pi_lam_equiv M P Γ (El a) (El b)).
    exact (@isequiv_compose _ _ _ (pi_lam P (B := El b)) _
             (transport (fun B => Tm (Γ; B)) (univ_pi_el P W Γ a b)^) (isequiv_transport (fun B => Tm (Γ; B)) _)).
  Defined. (* computes: its inverse is pi_lam's after the transport back *)

  (** U-Π-E: [Âpp(c, x)], a term of [El(b)[⟨id, x⟩]]. *)
  Definition univ_app {Γ : C} {a : UTm Γ} {b : UTm (cwf_ext M Γ (El a))}
    (c : Tm (Γ; El (univ_pi P W Γ a b))) (x : Tm (Γ; El a))
    : Tm (Γ; ty_subst Ty (cwf_inst M x) (El b))
    := pi_app P (transport (fun B => Tm (Γ; B)) (univ_pi_el P W Γ a b) c) x.

  Example univ_app_unfold {Γ : C} {a : UTm Γ} {b : UTm (cwf_ext M Γ (El a))}
    (c : Tm (Γ; El (univ_pi P W Γ a b))) (x : Tm (Γ; El a))
    : univ_app c x = pi_app P (transport (fun B => Tm (Γ; B)) (univ_pi_el P W Γ a b) c) x
    := idpath.

  (** U-Π-C: [Âpp(λ̂(t), x) = t[⟨id, x⟩]]. *)
  Theorem univ_beta {Γ : C} {a : UTm Γ} {b : UTm (cwf_ext M Γ (El a))}
    (t : Tm (cwf_ext M Γ (El a); El b)) (x : Tm (Γ; El a))
    : univ_app (univ_lam t) x = tm_subst Ty Tm (cwf_inst M x) t.
  Proof.
    unfold univ_app, univ_lam. rewrite transport_pV. exact (pi_beta M P t x).
  Qed.

  (** Every term of [El(Π̂(a, b))] is an abstraction. *)
  Lemma univ_lam_surj {Γ : C} {a : UTm Γ} {b : UTm (cwf_ext M Γ (El a))}
    (c : Tm (Γ; El (univ_pi P W Γ a b)))
    : univ_lam (@equiv_inv _ _ _ (isequiv_univ_lam a b) c) = c.
  Proof. exact (eisretr _ c). Qed.

  End Pi.

End Codes.

Arguments univ_weaken {_ C M} V {Γ Δ} s a : rename.
Arguments univ_subst_ext {_ C M} V {Γ Δ} s a b : rename.
Arguments UnivPi {_ C M} V P : rename.
Arguments univ_pi {_ C M V P} W {Γ} a b : rename.
Arguments univ_pi_subst {_ C M V P} W {Γ Δ} s a b : rename.
Arguments univ_pi_el {_ C M V P} W {Γ} a b : rename.
Arguments univ_lam {_ C M V P} W {Γ a b} t : rename.
Arguments univ_app {_ C M V P} W {Γ a b} c x : rename.
