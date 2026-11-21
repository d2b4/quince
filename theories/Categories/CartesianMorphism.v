(** Cartesian morphisms over a functor. For [p : E -> B], a morphism
    [f : e₁ -> e₂] of [E] is cartesian when every [g : z -> e₂] whose
    image factors as [h · p f], with [h : p z -> p e₁], factors
    uniquely as [k · f] with [p k = h]. Identities, composites and
    isomorphisms are cartesian; a cartesian morphism over an
    isomorphism is one; two cartesian morphisms into the same object
    over the same base map, up to an isomorphism [i] of the bases, have
    domains isomorphic over [i].

    Translated from UniMath CategoryTheory.DisplayedCats.StreetFibration
    ([is_cartesian_sfib], [isaprop_is_cartesian_sfib],
    [cartesian_factorization_sfib] and its laws,
    [z_iso_is_cartesian_sfib], [comp_is_cartesian_sfib],
    [lift_unique_sfib], whose two isomorphisms [β₁], [β₂] from the
    bases onto a common object are here one isomorphism [i] between
    the bases; Niels van der Weide) into the Coq-HoTT
    foundation, the definition of a cartesian morphism for a functor
    rather than for a displayed category. That a cartesian morphism
    over an isomorphism is one follows
    CategoryTheory.DisplayedCats.Fibrations ([is_z_iso_from_is_cartesian]),
    reproved for a functor.

    Contents:
    1. Cartesian morphisms and their factorisations
    2. Identities, composites and isomorphisms
    3. Cartesian morphisms over isomorphisms; uniqueness of cartesian lifts

    Layer: Categories.

    Provenance: UniMath; module
    UniMath.CategoryTheory.DisplayedCats.StreetFibration (is_cartesian_sfib,
    cartesian_factorization_sfib, z_iso_is_cartesian_sfib,
    comp_is_cartesian_sfib, lift_unique_sfib); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 840 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso.

(** * 1. Cartesian morphisms and their factorisations *)

Section Cartesian.

  Context {E B : PreCategory} (p : Functor E B).

  Definition IsCartesian {e₁ e₂ : E} (f : hom e₁ e₂) : Type
    := forall (z : E) (g : hom z e₂) (h : hom (p z) (p e₁)),
         fmor p g = cat_comp h (fmor p f)
         -> Contr {k : hom z e₁ & (fmor p k = h) * (cat_comp k f = g)}.

  Global Instance ishprop_iscartesian `{Funext} {e₁ e₂ : E} (f : hom e₁ e₂)
    : IsHProp (IsCartesian f).
  Proof. unfold IsCartesian. exact _. Qed.

  Context {e₁ e₂ : E} {f : hom e₁ e₂}.

  Definition cart_factor (Hf : IsCartesian f) {z : E} (g : hom z e₂) (h : hom (p z) (p e₁))
    (q : fmor p g = cat_comp h (fmor p f)) : hom z e₁
    := (@center _ (Hf z g h q)).1.

  Lemma cart_factor_over (Hf : IsCartesian f) {z : E} (g : hom z e₂) (h : hom (p z) (p e₁))
    (q : fmor p g = cat_comp h (fmor p f))
    : fmor p (cart_factor Hf g h q) = h.
  Proof. exact (fst (@center _ (Hf z g h q)).2). Qed.

  Lemma cart_factor_comm (Hf : IsCartesian f) {z : E} (g : hom z e₂) (h : hom (p z) (p e₁))
    (q : fmor p g = cat_comp h (fmor p f))
    : cat_comp (cart_factor Hf g h q) f = g.
  Proof. exact (snd (@center _ (Hf z g h q)).2). Qed.

  (** Two morphisms into [e₁] with the same image and the same
      composite with [f] are equal. *)
  Lemma cart_unique (Hf : IsCartesian f) {z : E} (k k' : hom z e₁)
    : fmor p k = fmor p k' -> cat_comp k f = cat_comp k' f -> k = k'.
  Proof.
    intros ep ef.
    pose (q := fmor_comp p k f : fmor p (cat_comp k f) = cat_comp (fmor p k) (fmor p f)).
    exact (ap pr1 (@path_contr _ (Hf z _ _ q) (k; (idpath, idpath)) (k'; (ep^, ef^)))).
  Qed.

  (** Existence and uniqueness of factorisations give a cartesian
      morphism. *)
  Lemma build_iscartesian
    (fac : forall (z : E) (g : hom z e₂) (h : hom (p z) (p e₁)),
      fmor p g = cat_comp h (fmor p f)
      -> {k : hom z e₁ & (fmor p k = h) * (cat_comp k f = g)})
    (uniq : forall (z : E) (k k' : hom z e₁),
      fmor p k = fmor p k' -> cat_comp k f = cat_comp k' f -> k = k')
    : IsCartesian f.
  Proof.
    intros z g h q. apply (Build_Contr _ (fac z g h q)). intros [k [kh kg]].
    apply path_sigma_hprop. apply uniq.
    - exact (fst (fac z g h q).2 @ kh^).
    - exact (snd (fac z g h q).2 @ kg^).
  Qed.

End Cartesian.

Arguments cart_factor {E B p e₁ e₂ f} Hf {z} g h q.
Arguments cart_factor_over {E B p e₁ e₂ f} Hf {z} g h q.
Arguments cart_factor_comm {E B p e₁ e₂ f} Hf {z} g h q.
Arguments cart_unique {E B p e₁ e₂ f} Hf {z} k k' _ _.

(** Over the identity functor every morphism is cartesian: the
    factorisation of [g] over [h] is [h]. *)
Lemma iscartesian_identity {C : PreCategory} {a b : C} (f : hom a b)
  : IsCartesian (functor_identity C) f.
Proof.
  apply build_iscartesian.
  - intros z g h q. exact (h; (idpath, q^)).
  - intros z k k' e _. exact e.
Qed.

Example cart_factor_identity {C : PreCategory} {a b z : C} (f : hom a b) (h : hom z a)
  : cart_factor (iscartesian_identity f) (cat_comp h f) h idpath = h
  := cart_factor_over (iscartesian_identity f) (cat_comp h f) h idpath.

(** * 2. Identities, composites and isomorphisms *)

Section Closure.

  Context {E B : PreCategory} (p : Functor E B).

  Lemma iscartesian_id (e : E) : IsCartesian p (cat_id e).
  Proof.
    apply build_iscartesian.
    - intros z g h q. refine (g; (_, id_right g)).
      exact (q @ ap (cat_comp h) (fmor_id p e) @ id_right h).
    - intros z k k' _ ef. exact ((id_right k)^ @ ef @ id_right k').
  Qed.

  Lemma iscartesian_comp {e₁ e₂ e₃ : E} {f₁ : hom e₁ e₂} {f₂ : hom e₂ e₃}
    (H₁ : IsCartesian p f₁) (H₂ : IsCartesian p f₂)
    : IsCartesian p (cat_comp f₁ f₂).
  Proof.
    apply build_iscartesian.
    - intros z g h q.
      pose (q₂ := q @ ap (cat_comp h) (fmor_comp p f₁ f₂) @ assoc _ _ _).
      pose (k₂ := cart_factor H₂ g _ q₂).
      refine (cart_factor H₁ k₂ h (cart_factor_over H₂ g _ q₂); (_, _)).
      + exact (cart_factor_over H₁ _ _ _).
      + refine (assoc _ _ _ @ ap (fun w => cat_comp w f₂) (cart_factor_comm H₁ _ _ _) @ _).
        exact (cart_factor_comm H₂ _ _ _).
    - intros z k k' ep ef. apply (cart_unique H₁ k k' ep).
      apply (cart_unique H₂).
      + exact (fmor_comp p k f₁ @ ap (fun w => cat_comp w _) ep @ (fmor_comp p k' f₁)^).
      + exact ((assoc _ _ _)^ @ ef @ assoc _ _ _).
  Qed.

  (** If [f] and [φ · f] are cartesian, so is [φ]. *)
  Lemma iscartesian_cancel {e₁ e₂ e₃ : E} {φ : hom e₁ e₂} {f : hom e₂ e₃}
    (Hf : IsCartesian p f) (Hφf : IsCartesian p (cat_comp φ f))
    : IsCartesian p φ.
  Proof.
    apply build_iscartesian.
    - intros z g h q.
      pose (r := fmor_comp p g f @ ap (fun w => cat_comp w _) q @ (assoc _ _ _)^
                 @ ap (cat_comp h) (fmor_comp p φ f)^).
      refine (cart_factor Hφf (cat_comp g f) h r; (cart_factor_over Hφf _ _ r, _)).
      apply (cart_unique Hf).
      + exact (fmor_comp p _ _ @ ap (fun w => cat_comp w _) (cart_factor_over Hφf _ _ r) @ q^).
      + exact ((assoc _ _ _)^ @ cart_factor_comm Hφf _ _ r).
    - intros z k k' ep ef. apply (cart_unique Hφf k k' ep).
      exact (assoc _ _ _ @ ap (fun w => cat_comp w f) ef @ (assoc _ _ _)^).
  Qed.

  Lemma iscartesian_iso {e₁ e₂ : E} (s : Iso e₁ e₂) : IsCartesian p (iso_mor s).
  Proof.
    pose (t := iso_is_iso s).
    apply build_iscartesian.
    - intros z g h q. refine (cat_comp g (iso_inv t); (_, _)).
      + refine (fmor_comp p _ _ @ ap (fun w => cat_comp w _) q @ (assoc _ _ _)^ @ _).
        refine (ap (cat_comp h) ((fmor_comp p _ _)^ @ ap (fmor p) (iso_sect t) @ fmor_id p _) @ _).
        exact (id_right h).
      + exact ((assoc _ _ _)^ @ ap (cat_comp g) (iso_retr t) @ id_right g).
    - intros z k k' _ ef.
      refine ((id_right k)^ @ ap (cat_comp k) (iso_sect t)^ @ assoc _ _ _ @ _).
      refine (ap (fun w => cat_comp w _) ef @ (assoc _ _ _)^ @ _).
      exact (ap (cat_comp k') (iso_sect t) @ id_right k').
  Qed.

End Closure.

(** * 3. Cartesian morphisms over isomorphisms; uniqueness of cartesian lifts *)

Section OverIso.

  Context {E B : PreCategory} (p : Functor E B).

  (** A cartesian morphism over an isomorphism is an isomorphism. *)
  Definition cartesian_over_iso {e₁ e₂ : E} {f : hom e₁ e₂} (Hf : IsCartesian p f)
    (i : IsIso (fmor p f)) : IsIso f.
  Proof.
    pose (q := (fmor_id p e₂ @ (iso_retr i)^)
               : fmor p (cat_id e₂) = cat_comp (iso_inv i) (fmor p f)).
    snapply Build_IsIso.
    - exact (cart_factor Hf (cat_id e₂) (iso_inv i) q).
    - apply (cart_unique Hf).
      + refine (fmor_comp p _ _ @ ap (cat_comp _) (cart_factor_over Hf _ _ q) @ _).
        exact (iso_sect i @ (fmor_id p e₁)^).
      + refine ((assoc _ _ _)^ @ ap (cat_comp f) (cart_factor_comm Hf _ _ q) @ _).
        exact (id_right f @ (id_left f)^).
    - exact (cart_factor_comm Hf _ _ q).
  Defined. (* data: the inverse is the factorisation of the identity *)

  (** Two cartesian morphisms into [e] whose images agree up to an
      isomorphism [i] of their bases have domains isomorphic over
      [i]. *)
  Definition cartesian_lift_iso {e₁ e₁' e : E} {f : hom e₁ e} {f' : hom e₁' e}
    (Hf : IsCartesian p f) (Hf' : IsCartesian p f') (i : Iso (p e₁) (p e₁'))
    (q : fmor p f = cat_comp (iso_mor i) (fmor p f')) : Iso e₁ e₁'.
  Proof.
    pose (Hφ := iscartesian_cancel p Hf' (transport (IsCartesian p) (cart_factor_comm Hf' f i q)^ Hf)).
    snapply (Build_Iso _ _ _ (cart_factor Hf' f i q)). apply (cartesian_over_iso Hφ).
    exact (transport IsIso (cart_factor_over Hf' f i q)^ (iso_is_iso i)).
  Defined. (* data: the isomorphism is the factorisation of [f] through [f'] *)

  Lemma cartesian_lift_iso_over {e₁ e₁' e : E} {f : hom e₁ e} {f' : hom e₁' e}
    (Hf : IsCartesian p f) (Hf' : IsCartesian p f') (i : Iso (p e₁) (p e₁'))
    (q : fmor p f = cat_comp (iso_mor i) (fmor p f'))
    : fmor p (iso_mor (cartesian_lift_iso Hf Hf' i q)) = iso_mor i.
  Proof. exact (cart_factor_over Hf' f i q). Qed.

  Lemma cartesian_lift_iso_comm {e₁ e₁' e : E} {f : hom e₁ e} {f' : hom e₁' e}
    (Hf : IsCartesian p f) (Hf' : IsCartesian p f') (i : Iso (p e₁) (p e₁'))
    (q : fmor p f = cat_comp (iso_mor i) (fmor p f'))
    : cat_comp (iso_mor (cartesian_lift_iso Hf Hf' i q)) f' = f.
  Proof. exact (cart_factor_comm Hf' f i q). Qed.

End OverIso.
