(** Pseudo cwf-morphisms that preserve identity, unit and Π-types and a
    base type, up to isomorphism. For a pseudo cwf-morphism [(F, σ)]
    from [M] to [N], the type [σB] over [F(Γ · A)] moved along
    [ρ⁻¹ : FΓ · σA -> F(Γ · A)] is the type [σB[ρ⁻¹]] over [FΓ · σA].
    [F] preserves identity types when there are isomorphisms
    [σ(I_A(a, a')) ≅ I_{σA}(σa, σa')] in the category of types over
    [FΓ]; unit types, when [σ(1_Γ) ≅ 1_{FΓ}]; a base type [o] over the
    empty context, when [σo ≅ o'[!F⁻¹]] over [F1]; and Π-types, when
    there are isomorphisms [i_{A,B} : σ(Π(A, B)) ≅ Π(σA, σB[ρ⁻¹])] under
    which application is preserved. Application is asked of its
    uncurried form [λ⁻¹], from which [ap(c, a) = λ⁻¹(c)[⟨id, a⟩]]: the
    term [σ(λ⁻¹(c))[ρ⁻¹]] is [λ⁻¹(i(σc))]. The identity pseudo
    cwf-morphism preserves each structure, and so does the pseudo
    cwf-morphism of a strict one that preserves it on the nose.
    Original, following Castellan, Clairambault and Dybjer,
    "Categories with families: unityped, simply typed, dependently
    typed", arXiv 1904.00827v2: section 5.2.1 (page 35) for identity
    types; Definition 25 (page 36) for unit types, whose preservation
    the paper leaves implicit; Definition 29 (page 40) for Π-types,
    which asks that "application is preserved, modulo some transports
    (notably by [i_{A,B}])" and refers the details elsewhere; and page
    43, where the base type is "preserved ... up to isomorphism" by the
    pseudo morphisms; and Clairambault and Dybjer, "The biequivalence
    of locally cartesian closed categories and Martin-Löf type
    theories", arXiv 1112.3456v1, Definition 8 (page 9), which asks
    only the isomorphisms for identity and Π-types. The base type's
    isomorphism over [F1], against [o'] moved along [!F⁻¹], is this
    file's reading of "up to isomorphism". Σ-types need no condition:
    Proposition 8 (page 37) of the first paper derives their
    preservation from the comprehension isomorphisms [ρ].
    Contents:
    1. Types over a comprehension, and transports of types and terms
    2. The four preservation conditions
    3. The identity pseudo cwf-morphism
    4. Strict preservation gives pseudo preservation
    Layer: TypeTheory.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso Terminal IdtomorSquare.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTypeCat CwFTySubst
  CwFMorphism CwFPseudoMor CwFPseudoMorId CwFMorPseudo CwFUnit CwFIdentity CwFPi
  CwFMorUnitId CwFMorPi.

(** * 1. Types over a comprehension, and transports of types and terms *)

Section Transports.

  Context `{Funext} {D : PreCategory} (N : CwF D).

  Local Notation Ty := (cwf_ty N).
  Local Notation Tm := (cwf_tm N).

  (** A type moved along [e : X = Y] is the type substituted along [e⁻¹]. *)
  Lemma transport_ty_subst {X Y : D} (e : X = Y) (B : Ty X)
    : transport (fun Z : D => Ty Z) e B = ty_subst Ty (idtomor e^) B.
  Proof. destruct e. exact (ty_subst_id Ty B)^. Qed.

  (** [B[e][e⁻¹] = B], as a substitution along [e] of [B] moved along [e]. *)
  Lemma ty_subst_idtomor_transport {X Y : D} (e : X = Y) (B : Ty X)
    : ty_subst Ty (idtomor e) (transport (fun Z : D => Ty Z) e B) = B.
  Proof. destruct e. exact (ty_subst_id Ty B). Qed.

  (** [b[id]] is [b], up to a path of types. *)
  Lemma tm_subst_id_transport {X : D} (B : Ty X) (b : Tm (X; B))
    : tm_subst Ty Tm (cat_id X) b = transport (fun B' => Tm (X; B')) (ty_subst_id Ty B)^ b.
  Proof.
    apply (moveL_transport_V (fun B' : Ty X => Tm (X; B'))).
    refine (_ @ ap10 (fmor_id Tm (X; B)) b).
    refine (_ @ (tm_fmor_transport Ty Tm _ _ b)^).
    apply (ap (fun p => transport (fun B' : Ty X => Tm (X; B')) p _)). apply path_ishprop.
  Qed.

  (** A term moved along [e : X = Y] is the term substituted along any
      morphism equal to [e⁻¹], up to a path of types. *)
  Definition tm_subst_transportD {X Y : D} (e : X = Y) {w : hom Y X} (r : idtomor e^ = w)
    (B : Ty X)
    : {p : transport (fun Z : D => Ty Z) e B = ty_subst Ty w B
      & forall b : Tm (X; B), tm_subst Ty Tm w b
        = transport (fun B' => Tm (Y; B')) p
            (transportD (fun Z : D => Ty Z) (fun Z B' => Tm (Z; B')) e B b)}.
  Proof. destruct r, e. exact ((ty_subst_id Ty B)^; tm_subst_id_transport B). Defined. (* data: its path or isomorphism is used *)

End Transports.

(** [λ⁻¹] commutes with moving the codomain along a path. *)
Lemma pi_unlam_transport `{Funext} {D : PreCategory} (N : CwF D) (P : PiStr N) {Γ : D}
  {A : cwf_ty N Γ} {B B' : cwf_ty N (cwf_ext N Γ A)} (E : B = B') (c : cwf_tm N (Γ; pi_ty P A B))
  : pi_unlam N P (transport (fun X => cwf_tm N (Γ; X)) (ap (pi_ty P A) E) c)
    = transport (fun X => cwf_tm N (cwf_ext N Γ A; X)) E (pi_unlam N P c).
Proof. destruct E. reflexivity. Qed.

Section Over.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N).

  Local Notation F := (pm_fun P).

  (** [ρ⁻¹ : FΓ · σA -> F(Γ · A)]. *)
  Definition pm_rho_inv (Γ : C) (A : cwf_ty M Γ)
    : hom (cwf_ext N (F Γ) (pm_ty P A)) (F (cwf_ext M Γ A))
    := iso_inv (iso_is_iso (pm_rho P Γ A)).

  Example pm_rho_inv_def (Γ : C) (A : cwf_ty M Γ)
    : pm_rho_inv Γ A = iso_inv (iso_is_iso (pm_rho P Γ A))
    := idpath.

  (** [σB[ρ⁻¹]], the type [σB] over [FΓ · σA]. *)
  Definition pm_ty_ext {Γ : C} {A : cwf_ty M Γ} (B : cwf_ty M (cwf_ext M Γ A))
    : cwf_ty N (cwf_ext N (F Γ) (pm_ty P A))
    := ty_subst (cwf_ty N) (pm_rho_inv Γ A) (pm_ty P B).

  Example pm_ty_ext_def {Γ : C} {A : cwf_ty M Γ} (B : cwf_ty M (cwf_ext M Γ A))
    : pm_ty_ext B = ty_subst (cwf_ty N) (iso_inv (iso_is_iso (pm_rho P Γ A))) (pm_ty P B)
    := idpath.

  (** [!F⁻¹ : F1 -> 1]. *)
  Definition pm_bang_inv : hom (F (cwf_empty M)) (cwf_empty N)
    := iso_inv (iso_is_iso (pm_bang P)).

  Example pm_bang_inv_def : pm_bang_inv = iso_inv (iso_is_iso (pm_bang P)) := idpath.

End Over.

Arguments pm_rho_inv {_ C D M N} P Γ A : rename.
Arguments pm_ty_ext {_ C D M N} P {Γ A} B : rename.
Arguments pm_bang_inv {_ C D M N} P : rename.

(** * 2. The four preservation conditions *)

Section Preserves.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N).

  Local Notation F := (pm_fun P).
  Local Notation TyIso Γ := (Iso (C := ty_precategory N Γ)).

  (** [σo ≅ o'[!F⁻¹]] over [F1]. *)
  Definition PseudoPreservesBase (ob : cwf_ty M (cwf_empty M)) (ob' : cwf_ty N (cwf_empty N))
    : Type
    := TyIso (F (cwf_empty M)) (pm_ty P ob) (ty_subst (cwf_ty N) (pm_bang_inv P) ob').

  (** [σ(1_Γ) ≅ 1_{FΓ}]. *)
  Definition PseudoPreservesUnit (U : UnitStr M) (U' : UnitStr N) : Type
    := forall Γ : C, TyIso (F Γ) (pm_ty P (unit_ty U Γ)) (unit_ty U' (F Γ)).

  (** [σ(I_A(a, a')) ≅ I_{σA}(σa, σa')]. *)
  Definition PseudoPreservesId (J : IdStr M) (J' : IdStr N) : Type
    := forall (Γ : C) (A : cwf_ty M Γ) (a a' : cwf_tm M (Γ; A)),
       TyIso (F Γ) (pm_ty P (id_ty J A a a')) (id_ty J' (pm_ty P A) (pm_tm P a) (pm_tm P a')).

  (** [i_{A,B} : σ(Π(A, B)) ≅ Π(σA, σB[ρ⁻¹])], with [σ(λ⁻¹ c)[ρ⁻¹] = λ⁻¹(i(σc))]. *)
  Record PseudoPreservesPi (Q : PiStr M) (Q' : PiStr N) := {
    ppi_iso : forall (Γ : C) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A)),
      TyIso (F Γ) (pm_ty P (pi_ty Q A B)) (pi_ty Q' (pm_ty P A) (pm_ty_ext P B)) ;
    ppi_unlam : forall (Γ : C) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A))
      (c : cwf_tm M (Γ; pi_ty Q A B)),
      tm_subst (cwf_ty N) (cwf_tm N) (pm_rho_inv P Γ A) (pm_tm P (pi_unlam M Q c))
      = pi_unlam N Q' (ty_iso_tm N (F Γ) (ppi_iso Γ A B) (pm_tm P c)) }.

  (** Π-types preserved along paths of types. *)
  Definition pseudo_preserves_pi_path {Q : PiStr M} {Q' : PiStr N}
    (h : forall (Γ : C) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A)),
       pm_ty P (pi_ty Q A B) = pi_ty Q' (pm_ty P A) (pm_ty_ext P B))
    (hu : forall (Γ : C) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A))
       (c : cwf_tm M (Γ; pi_ty Q A B)),
       tm_subst (cwf_ty N) (cwf_tm N) (pm_rho_inv P Γ A) (pm_tm P (pi_unlam M Q c))
       = pi_unlam N Q' (transport (fun X => cwf_tm N (F Γ; X)) (h Γ A B) (pm_tm P c)))
    : PseudoPreservesPi Q Q'.
  Proof.
    refine {| ppi_iso := fun Γ A B => idtoiso (C := ty_precategory N (F Γ)) (h Γ A B) |}.
    intros Γ A B c. exact (hu Γ A B c @ ap (pi_unlam N Q') (ty_iso_tm_idtoiso N _ _)^).
  Defined. (* data: its path or isomorphism is used *)

  Example pseudo_preserves_pi_path_iso {Q : PiStr M} {Q' : PiStr N} h hu
    (Γ : C) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A))
    : ppi_iso _ _ (@pseudo_preserves_pi_path Q Q' h hu) Γ A B
      = idtoiso (C := ty_precategory N (F Γ)) (h Γ A B)
    := idpath.

End Preserves.

Arguments ppi_iso {_ C D M N P Q Q'} p Γ A B : rename.
Arguments ppi_unlam {_ C D M N P Q Q'} p Γ A B c : rename.

(** * 3. The identity pseudo cwf-morphism *)

Section Identity.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation I := (pseudo_cwf_data_id M).

  Definition pseudo_id_preserves_base (ob : cwf_ty M (cwf_empty M))
    : PseudoPreservesBase I ob ob.
  Proof.
    apply (idtoiso (C := ty_precategory M _)).
    refine ((ty_subst_id (cwf_ty M) ob)^ @ ap (fun w => ty_subst (cwf_ty M) w ob) _).
    exact (@path_contr _ (cwf_empty_terminal M _) _ _).
  Defined. (* data: its path or isomorphism is used *)

  Definition pseudo_id_preserves_unit (U : UnitStr M) : PseudoPreservesUnit I U U
    := fun Γ => iso_id (C := ty_precategory M Γ) (unit_ty U Γ).

  Example pseudo_id_preserves_unit_mor (U : UnitStr M) (Γ : C)
    : iso_mor (pseudo_id_preserves_unit U Γ) = ty_id M Γ (unit_ty U Γ)
    := idpath.

  Definition pseudo_id_preserves_id (J : IdStr M) : PseudoPreservesId I J J
    := fun Γ A a a' => iso_id (C := ty_precategory M Γ) (id_ty J A a a').

  Example pseudo_id_preserves_id_mor (J : IdStr M) (Γ : C) (A : cwf_ty M Γ)
    (a a' : cwf_tm M (Γ; A))
    : iso_mor (pseudo_id_preserves_id J Γ A a a') = ty_id M Γ (id_ty J A a a')
    := idpath.

  (** [B[ρ⁻¹] = B], since [ρ⁻¹ = id]. *)
  Definition pseudo_id_ty_ext {Γ : C} {A : cwf_ty M Γ} (B : cwf_ty M (cwf_ext M Γ A))
    : {p : B = pm_ty_ext I B
      & forall b : cwf_tm M (cwf_ext M Γ A; B),
        tm_subst (cwf_ty M) (cwf_tm M) (pm_rho_inv I Γ A) b
        = transport (fun X => cwf_tm M (_; X)) p b}
    := tm_subst_transportD M idpath
         ((pseudo_id_rho_inv M Γ A)^ : idtomor (idpath (cwf_ext M Γ A))^ = pm_rho_inv I Γ A) B.

  Definition pseudo_id_preserves_pi (Q : PiStr M) : PseudoPreservesPi I Q Q.
  Proof.
    refine (pseudo_preserves_pi_path I
              (fun Γ A B => ap (pi_ty Q A) (pseudo_id_ty_ext B).1) _).
    intros Γ A B c. cbn.
    refine ((pseudo_id_ty_ext B).2 _ @ _).
    exact (pi_unlam_transport M Q _ c)^.
  Defined. (* data: its path or isomorphism is used *)

End Identity.

(** * 4. Strict preservation gives pseudo preservation *)

Section Strict.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (F : CwFMor M N).

  Local Notation P := (cm_pseudo_data F).

  Definition cm_pseudo_preserves_base {ob : cwf_ty M (cwf_empty M)}
    {ob' : cwf_ty N (cwf_empty N)} (h : PreservesBase F ob ob')
    : PseudoPreservesBase P ob ob'.
  Proof.
    apply (idtoiso (C := ty_precategory N _)).
    refine ((ty_subst_idtomor_transport N (cm_empty F) (cm_ty F ob))^ @ _).
    refine (ap (fun w => ty_subst (cwf_ty N) w _) _ @ ap (ty_subst (cwf_ty N) _) h).
    exact (@path_contr _ (cwf_empty_terminal N _) _ _).
  Defined. (* data: its path or isomorphism is used *)

  Definition cm_pseudo_preserves_unit {U : UnitStr M} {U' : UnitStr N} (h : PreservesUnit F U U')
    : PseudoPreservesUnit P U U'
    := fun Γ => idtoiso (C := ty_precategory N _) (h Γ).

  Example cm_pseudo_preserves_unit_mor {U : UnitStr M} {U' : UnitStr N}
    (h : PreservesUnit F U U') (Γ : C)
    : cm_pseudo_preserves_unit h Γ = idtoiso (C := ty_precategory N _) (h Γ)
    := idpath.

  Definition cm_pseudo_preserves_id {J : IdStr M} {J' : IdStr N} (h : PreservesId F J J')
    : PseudoPreservesId P J J'
    := fun Γ A a a' => idtoiso (C := ty_precategory N _) (h Γ A a a').

  Example cm_pseudo_preserves_id_mor {J : IdStr M} {J' : IdStr N} (h : PreservesId F J J')
    (Γ : C) (A : cwf_ty M Γ) (a a' : cwf_tm M (Γ; A))
    : cm_pseudo_preserves_id h Γ A a a' = idtoiso (C := ty_precategory N _) (h Γ A a a')
    := idpath.

  (** [ρ⁻¹] is the morphism of [cm_ext] reversed. *)
  Lemma cm_rho_inv (Γ : C) (A : cwf_ty M Γ)
    : idtomor (cm_ext F Γ A)^ = pm_rho_inv P Γ A.
  Proof.
    refine ((id_right _)^ @ _).
    refine (ap (cat_comp _) (cm_pseudo_rho_sect F Γ A)^ @ _).
    refine (assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) (idtomor_inv_comp (cm_ext F Γ A)) @ _).
    exact (id_left _).
  Qed.

  (** [F B] moved along [cm_ext] is [σB[ρ⁻¹]], and so are its terms. *)
  Definition cm_ty_ext_pseudo {Γ : C} {A : cwf_ty M Γ} (B : cwf_ty M (cwf_ext M Γ A))
    : {p : cm_ty_ext F B = pm_ty_ext P B
      & forall b : cwf_tm M (cwf_ext M Γ A; B),
        tm_subst (cwf_ty N) (cwf_tm N) (pm_rho_inv P Γ A) (cm_tm F b)
        = transport (fun X => cwf_tm N (_; X)) p (cm_tm_ext F b)}
    := ((tm_subst_transportD N (cm_ext F Γ A) (cm_rho_inv Γ A) (cm_ty F B)).1;
        fun b => (tm_subst_transportD N (cm_ext F Γ A) (cm_rho_inv Γ A) (cm_ty F B)).2 (cm_tm F b)).

  Definition cm_pseudo_preserves_pi {Q : PiStr M} {Q' : PiStr N} (h : PreservesPi F Q Q')
    : PseudoPreservesPi P Q Q'.
  Proof.
    refine (pseudo_preserves_pi_path P
              (fun Γ A B => pres_pi_ty h Γ A B @ ap (pi_ty Q' _) (cm_ty_ext_pseudo B).1) _).
    intros Γ A B c. cbn.
    refine ((cm_ty_ext_pseudo B).2 _ @ _).
    refine (ap (transport (fun X => cwf_tm N (_; X)) _) (preserves_pi_unlam F h c) @ _).
    refine ((pi_unlam_transport N Q' _ _)^ @ _).
    exact (ap (pi_unlam N Q') (transport_pp (fun X => cwf_tm N (_; X)) _ _ _)^).
  Defined. (* data: its path or isomorphism is used *)

End Strict.
