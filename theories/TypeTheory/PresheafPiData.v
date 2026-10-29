(** Data for Π-types in the presheaf model of dependent type theory. A
    Π-datum over a presheaf [Θ] is a type [X] in [Θ] with a type [Y] in
    [Θ.X], and its terms are the terms of [Y]. A natural transformation
    [τ : Θ' -> Θ] restricts a datum [(A, B)] to [(A[τ], B[τ⁺])] and its
    terms by precomposition; restricting along [h] and then [s] is
    restricting along [h · s], up to a path of data. Since codes and
    their decodings are sets, the value of a term moved along any path
    of data is its value at the corresponding point, up to any path of
    codes; the lemmas here state that once, for use by every law of the
    Π-type.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, section 4.2 (page 46): the
    fibre of [Π(σ, τ)] at [γ ∈ Γ(I)] is made of the families over the
    restrictions of [γ], that is of terms over the representable [y I].

    Contents:
    1. Paths of codes
    2. Π-data and their restriction
    3. Values along paths

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, ReducibilityPi, PresheafTypes,
    PresheafTerms, PresheafCwF, PresheafLift; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CwF CwFWeaken ReducibilityPi PresheafTypes PresheafTerms
  PresheafCwF PresheafLift.

Section PresheafPiData.

  Context `{Funext} (U : HSet) (El : U -> HSet) (K : PreCategory).

  Local Notation PSh := (presheaf_precategory K).
  Local Notation M := (psh_cwf U El K).
  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation ext_el := (psh_ext_el U El K).

  (** * 1. Paths of codes *)

  Lemma transport_El_loop {u : U} (l : u = u) (y : El u) : transport El l y = y.
  Proof. destruct (path_ishprop idpath l). reflexivity. Qed.

  Lemma transport_El_any {u v : U} (l l' : u = v) (y : El u)
    : transport El l y = transport El l' y.
  Proof. destruct (path_ishprop l l'). reflexivity. Qed.

  Lemma transport_El_twice {u v w : U} (l1 : u = v) (l2 : v = w) (l3 : u = w) (y : El u)
    : transport El l2 (transport El l1 y) = transport El l3 y.
  Proof. exact ((transport_pp El l1 l2 y)^ @ transport_El_any _ _ y). Qed.

  (** [u : (I, θ) -> (J, θ u)], a morphism of elements. *)
  Definition elem_mor {Θ : PSh} {I J : opposite K} (u : hom I J) (θ : Θ I)
    : hom ((I; θ) : elements Θ) (J; fmor Θ u θ)
    := (u; idpath).

  Example elem_mor_arrow {Θ : PSh} {I J : opposite K} (u : hom I J) (θ : Θ I)
    : (elem_mor u θ).1 = u := idpath.

  (** The values of a section at two equal points, up to any path of their codes. *)
  Lemma pshtm_value_path {Θ : PSh} {Y : Ty Θ} (t : PshTm U El K Θ Y) {z1 z2 : elements Θ}
    (P : z1 = z2) (l : cpsh_ob Y z1 = cpsh_ob Y z2)
    : transport El l (t.1 z1) = t.1 z2.
  Proof. destruct P. exact (transport_El_loop l _). Qed.

  (** Points of a comprehension, equal when their components are. *)
  Lemma path_ext_el {Θ : PSh} (X : Ty Θ) {L : K} {θ1 θ2 : Θ L} (p : θ1 = θ2)
    {x1 : El (cpsh_ob X (L; θ1))} {x2 : El (cpsh_ob X (L; θ2))}
    (l : cpsh_ob X (L; θ1) = cpsh_ob X (L; θ2)) (hx : transport El l x1 = x2)
    : ext_el X (L; θ1) x1 = ext_el X (L; θ2) x2.
  Proof. destruct p, hx. destruct (path_ishprop idpath l). reflexivity. Qed.

  (** The action of a presheaf of codes along morphisms with the same arrow, between
      equal ends, up to any paths of codes. *)
  Lemma cpsh_mor_transport_El {Θ : PSh} (B : Ty Θ) {L L' : K} {θ1 θ1' : Θ L}
    {θ2 θ2' : Θ L'} (P1 : θ1' = θ1) (P2 : θ2' = θ2)
    (m : hom ((L; θ1) : elements Θ) (L'; θ2)) (m' : hom ((L; θ1') : elements Θ) (L'; θ2'))
    (e : m.1 = m'.1) (l1 : cpsh_ob B (L; θ1') = cpsh_ob B (L; θ1))
    (l2 : cpsh_ob B (L'; θ2') = cpsh_ob B (L'; θ2)) (y : El (cpsh_ob B (L; θ1')))
    : cpsh_mor B m (transport El l1 y) = transport El l2 (cpsh_mor B m' y).
  Proof.
    destruct P1, P2. refine (ap (cpsh_mor B m) (transport_El_loop l1 y) @ _).
    refine (_ @ (transport_El_loop l2 _)^).
    apply (ap (fun g => cpsh_mor B g y)). apply path_elem_mor. exact e.
  Qed.

  (** * 2. Π-data and their restriction *)

  Definition PiData (Θ : PSh) : Type := {X : Ty Θ & Ty (cwf_ext M Θ X)}.

  Definition PiTm {Θ : PSh} (W : PiData Θ) : Type := PshTm U El K (psh_ext U El K Θ W.1) W.2.

  (** [(A[τ], B[τ⁺])], with the computing weakening. *)
  Definition pd_at {Γ Θ : PSh} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)) (τ : hom Θ Γ) : PiData Θ
    := (ty_subst Ty τ A; ty_subst Ty (psh_wk U El K τ A) B).

  Example pd_at_fst {Γ Θ : PSh} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)) (τ : hom Θ Γ)
    : (pd_at A B τ).1 = ty_subst Ty τ A := idpath.

  Definition pd_restr {Θ Θ' : PSh} {W : PiData Θ} (t : PiTm W) (τ : hom Θ' Θ)
    : PiTm (pd_at W.1 W.2 τ)
    := pshtm_pre U El K (psh_wk U El K τ W.1) t.

  Example pd_restr_value {Θ Θ' : PSh} {W : PiData Θ} (t : PiTm W) (τ : hom Θ' Θ) (L : K)
    (θ : Θ' L) (x : El (cpsh_ob W.1 (L; τ L θ)))
    : (pd_restr t τ).1 (ext_el (pd_at W.1 W.2 τ).1 (L; θ) x) = t.1 (ext_el W.1 (L; τ L θ) x)
    := idpath.

  (** [(h · s)⁺ = h⁺ · s⁺], along [A[h · s] = A[s][h]]. *)
  Lemma psh_wk_comp {Γ Δ Θ : PSh} (h : hom Θ Δ) (s : hom Δ Γ) (A : Ty Γ)
    : transport (fun Z => hom (cwf_ext M Θ Z) (cwf_ext M Γ A)) (ty_subst_comp Ty h s A)
        (psh_wk U El K (cat_comp h s) A)
      = cat_comp (psh_wk U El K h (ty_subst Ty s A)) (psh_wk U El K s A).
  Proof.
    rewrite <- !(psh_weaken_eq U El K). exact (cwf_weaken_comp M h s A).
  Qed.

  (** Restricting along [g = h · s] is restricting along [s], then [h]. *)
  Lemma path_pd_at {Γ Δ Θ : PSh} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)) (s : hom Δ Γ)
    (h : hom Θ Δ) (g : hom Θ Γ) (eg : cat_comp h s = g)
    : pd_at A B g = pd_at (ty_subst Ty s A) (ty_subst Ty (psh_wk U El K s A) B) h.
  Proof.
    destruct eg. srapply path_sigma'.
    - exact (ty_subst_comp Ty h s A).
    - refine (transport_ext_ty_subst M _ _ _ @ _).
      exact (ap (fun k => ty_subst Ty k B) (psh_wk_comp h s A) @ ty_subst_comp Ty _ _ B).
  Qed.

  (** * 3. Values along paths *)

  (** A term moved along a path of data, at a point. *)
  Lemma pitm_transport_value {Θ : PSh} {W1 W2 : PiData Θ} (q : W1 = W2) (t : PiTm W1)
    (L : K) (θ : Θ L) (x1 : El (cpsh_ob W1.1 (L; θ))) (x2 : El (cpsh_ob W2.1 (L; θ)))
    (l0 : cpsh_ob W1.1 (L; θ) = cpsh_ob W2.1 (L; θ)) (hx : transport El l0 x1 = x2)
    (l : cpsh_ob W1.2 (ext_el W1.1 (L; θ) x1) = cpsh_ob W2.2 (ext_el W2.1 (L; θ) x2))
    : (transport PiTm q t).1 (ext_el W2.1 (L; θ) x2) = transport El l (t.1 (ext_el W1.1 (L; θ) x1)).
  Proof.
    destruct q, hx. destruct (path_ishprop idpath l0). exact (transport_El_loop l _)^.
  Qed.

  (** A restricted term moved along a path of data, at a point, is the original term at
      any point equal to the image. *)
  Lemma pd_restr_transport_value {Θ Θ' : PSh} {W : PiData Θ} (τ : hom Θ' Θ) {W' : PiData Θ'}
    (q : pd_at W.1 W.2 τ = W') (t : PiTm W) (L : K) (θ : Θ' L) (x : El (cpsh_ob W'.1 (L; θ)))
    (θ' : Θ L) (p : τ L θ = θ') (x' : El (cpsh_ob W.1 (L; θ')))
    (l1 : cpsh_ob W'.1 (L; θ) = cpsh_ob W.1 (L; θ')) (hx : transport El l1 x = x')
    (l : cpsh_ob W.2 (ext_el W.1 (L; θ') x') = cpsh_ob W'.2 (ext_el W'.1 (L; θ) x))
    : (transport PiTm q (pd_restr t τ)).1 (ext_el W'.1 (L; θ) x)
      = transport El l (t.1 (ext_el W.1 (L; θ') x')).
  Proof.
    destruct q, p, hx. destruct (path_ishprop idpath l1). exact (transport_El_loop l _)^.
  Qed.

End PresheafPiData.
