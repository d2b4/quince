(** Tools on the generic term of a pseudo cwf-morphism. For a pseudo
    cwf-morphism [(F, σ)] from [M] to [N] and a type [T] over [Δ] in
    [M], the context morphism [ρ : F(Δ.T) ≅ FΔ.σT] pairs [Fp] with the
    term [a₀ = θ_p⁻¹(σq)] of [σT[Fp]], so a morphism of types out of
    [σT] is determined by its action on [a₀] ([pm_ty_hom_generic]), and
    [a₀] for [T[v]], moved along [Fp] after [Fv], is [a₀] for the
    composite ([pm_theta_generic_comp]). Alongside: the maps of terms of
    a Π-type along a path of substitutions ([pi_tm_map_base]), a
    morphism of types moved along [u] after [s] as moved along [u · s]
    ([tm_along_subst_fcomp]), and the map [E = θ · ρ⁻¹] of
    [CwFPseudoPiStable] along a composite [u · v], from the composition
    law of [θ] ([pm_ext_theta_comp]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules:
    the tools by which [CwFPseudoPiSubst] compares the isomorphisms
    [i_{A,B}] of its Definition 4.15 (page 18) with their substitutions.

    Contents:
    1. Maps of terms along a path of the base
    2. The generic term through [ρ]
    3. [E] along a composite

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Iso FullyFaithful.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFWeaken CwFTypeCat CwFTySubst
  CwFTySubstLaws CwFPseudoMor CwFPi CwFPiMaps CwFPiIsoTy CwFPseudoPreserves
  CwFPseudoWeaken CwFPseudoPiStable CwFPseudoSigmaTm CwFTyPaths CwFGlueLift CwFGlueSigmaSubst.

(** * 1. Maps of terms along a path of the base *)

Section Base.

  Context `{Funext} {C : PreCategory} (M : CwF C) (Q : PiStr M).

  Local Notation Ty := (cwf_ty M).

  Context {Γ : C} {A : Ty Γ} (B : Ty (cwf_ext M Γ A)).

  Lemma pi_tm_map_base {W : C} {s s' : hom W Γ} (r : s = s')
    (t : cwf_tm M (W; ty_subst Ty s (pi_ty Q A B))) (t' : cwf_tm M (W; ty_subst Ty s' (pi_ty Q A B)))
    (e : ((ty_subst Ty s (pi_ty Q A B); t) : total_tm_ob M W) = (ty_subst Ty s' (pi_ty Q A B); t'))
    : (pi_tm_map M Q B s t).1
      = cat_comp (ext_along M (ap (fun w => ty_subst Ty w A) r^)) (pi_tm_map M Q B s' t').1.
  Proof.
    destruct r. cbn. refine (_ @ (id_left _)^).
    exact (ap (fun c => (pi_tm_map M Q B s c).1) (total_path_transport M idpath t t' e)).
  Qed.

End Base.

(** * 2. The generic term through [ρ] *)

Section Generic.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N)
    `{Hc : !IsPseudoCwFMor P}.

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TyN := (cwf_ty N).
  Local Notation tymorN X e := (iso_mor (idtoiso (C := ty_precategory N X) e)).

  (** [θ⁻¹(σq)], the term of [σT[Fp]] over [F(Δ.T)] that [ρ] pairs with [Fp]. *)
  Local Notation a0 Δ T
    := ((ty_iso_tm N _ (pm_theta P (cwf_p M Δ T) T))^-1 (pm_tm P (cwf_q M Δ T))).

  (** A morphism of types out of [σT] is determined by its action on [θ⁻¹(σq)]. *)
  Lemma pm_ty_hom_generic {Δ : C} (T : TyM Δ) {Z : TyN (F Δ)}
    (f g : ty_hom N (F Δ) (pm_ty P T) Z)
    (e : tm_along N _ (ty_subst_hom N (fmor F (cwf_p M Δ T)) f) (a0 Δ T)
         = tm_along N _ (ty_subst_hom N (fmor F (cwf_p M Δ T)) g) (a0 Δ T))
    : f = g.
  Proof.
    apply path_ext_over.
    assert (k : forall x : ty_hom N (F Δ) (pm_ty P T) Z,
               x.1 = cat_comp (iso_inv (iso_is_iso (pm_rho P Δ T)))
                       (cwf_pair N (fmor F (cwf_p M Δ T))
                          (tm_along N _ (ty_subst_hom N (fmor F (cwf_p M Δ T)) x) (a0 Δ T)))).
    { intro x.
      refine ((id_left _)^ @ ap (fun w => cat_comp w _) (iso_retr (iso_is_iso (pm_rho P Δ T)))^
              @ assoc' _ _ _ @ _).
      apply ap. exact (cwf_pair_ty_hom N x _ _). }
    rewrite (k f), (k g), e. reflexivity.
  Qed.

  (** Along a path [e : T = T'], [θ⁻¹(σq)] moves to [θ⁻¹(σ(e(q)))]. *)
  Lemma pm_generic_tymor {Δ : C} (T T' : TyM Δ) (e : T = T')
    : tm_along N _ (ty_subst_hom N (fmor F (cwf_p M Δ T)) (tymorN (F Δ) (ap (pm_ty P) e)))
        (a0 Δ T)
      = (ty_iso_tm N _ (pm_theta P (cwf_p M Δ T) T'))^-1
          (pm_tm P (tm_along M _ (ty_subst_hom M (cwf_p M Δ T)
                                    (iso_mor (idtoiso (C := ty_precategory M Δ) e)))
                      (cwf_q M Δ T))).
  Proof.
    destruct e. cbn.
    exact (ap (fun f => tm_along N _ f _) (ty_subst_hom_id N _ _) @ tm_along_id N _ _ _
           @ ap (fun c => (ty_iso_tm N _ (pm_theta P (cwf_p M Δ T) T))^-1 (pm_tm P c))
                (ap (fun f => tm_along M _ f _) (ty_subst_hom_id M _ _) @ tm_along_id M _ _ _)^).
  Qed.

  (** [σ] of a term moved along a path of types. *)
  Lemma pm_tm_transport {Δ : C} {X Y : TyM Δ} (e : X = Y) (c : cwf_tm M (Δ; X))
    : tm_along N _ (tymorN (F Δ) (ap (pm_ty P) e)) (pm_tm P c)
      = pm_tm P (transport (fun Z => cwf_tm M (Δ; Z)) e c).
  Proof. destruct e. exact (tm_along_id N _ _ _). Qed.

  (** [θ_v⁻¹[Fp](θ_p⁻¹(σq)) = θ_{p·v}⁻¹(σq)], with their types, by the composition law of
      [θ]. *)
  Lemma pm_theta_generic_comp {Γ Δ : C} (v : hom Δ Γ) (T : TyM Γ)
    : ((ty_subst TyN (fmor F (cwf_p M Δ (ty_subst TyM v T))) (ty_subst TyN (fmor F v) (pm_ty P T));
        tm_along N _ (ty_subst_hom N (fmor F (cwf_p M Δ (ty_subst TyM v T)))
                        (iso_inv (iso_is_iso (pm_theta P v T))))
          (a0 Δ (ty_subst TyM v T)))
       : total_tm_ob N (F (cwf_ext M Δ (ty_subst TyM v T))))
      = (ty_subst TyN (fmor F (cat_comp (cwf_p M Δ (ty_subst TyM v T)) v)) (pm_ty P T);
         (ty_iso_tm N _ (pm_theta P (cat_comp (cwf_p M Δ (ty_subst TyM v T)) v) T))^-1
           (pm_tm P (transport (fun X => cwf_tm M (cwf_ext M Δ (ty_subst TyM v T); X))
                       (ty_subst_comp TyM (cwf_p M Δ (ty_subst TyM v T)) v T)^
                       (cwf_q M Δ (ty_subst TyM v T))))).
  Proof.
    set (pT := cwf_p M Δ (ty_subst TyM v T)).
    set (θv := pm_theta P v T).
    set (x := tm_along N _ (ty_subst_hom N (fmor F pT) (iso_inv (iso_is_iso θv)))
                (a0 Δ (ty_subst TyM v T))).
    refine ((tm_along_idtoiso_total N (pm_theta_comp_src P pT v T) x)^ @ _).
    apply (ap (fun c => (_; c))).
    apply (equiv_inj (ty_iso_tm N _ (pm_theta P (cat_comp pT v) T))).
    rewrite eisretr.
    change (tm_along N _ (iso_mor (pm_theta P (cat_comp pT v) T))
              (tm_along N _ (iso_mor (idtoiso (C := ty_precategory N _)
                                        (pm_theta_comp_src P pT v T))) x)
            = pm_tm P (transport (fun X => cwf_tm M (cwf_ext M Δ (ty_subst TyM v T); X))
                         (ty_subst_comp TyM pT v T)^ (cwf_q M Δ (ty_subst TyM v T)))).
    rewrite <- (tm_along_comp N), (pm_theta_comp P), !(tm_along_comp N).
    unfold x.
    rewrite <- (tm_along_comp N _ (ty_subst_hom N (fmor F pT) (iso_inv (iso_is_iso θv)))
                  (ty_subst_hom N (fmor F pT) (iso_mor θv))).
    rewrite <- (ty_subst_hom_comp N).
    rewrite (iso_retr (iso_is_iso θv)
             : ty_comp N _ (iso_inv (iso_is_iso θv)) (iso_mor θv) = ty_id N _ _).
    rewrite (ty_subst_hom_id N), (tm_along_id N).
    exact (ap (tm_along N _ _) (eisretr (ty_iso_tm N _ (pm_theta P pT _)) _)
           @ pm_tm_transport _ _).
  Qed.

End Generic.

(** A morphism of types moved along [u] after [s] is moved along [u · s]. *)
Lemma tm_along_subst_fcomp `{Funext} {D : PreCategory} (N : CwF D) {Γ Δ Θ : D}
  (u : hom Θ Δ) (s : hom Δ Γ) (w : hom Θ Γ) (r : cat_comp u s = w)
  {X Y : cwf_ty N Γ} (f : ty_hom N Γ X Y)
  (x : cwf_tm N (Θ; ty_subst (cwf_ty N) u (ty_subst (cwf_ty N) s X)))
  (y : cwf_tm N (Θ; ty_subst (cwf_ty N) w X))
  (e : ((ty_subst (cwf_ty N) u (ty_subst (cwf_ty N) s X); x) : total_tm_ob N Θ)
       = (ty_subst (cwf_ty N) w X; y))
  : ((ty_subst (cwf_ty N) u (ty_subst (cwf_ty N) s Y);
      tm_along N Θ (ty_subst_hom N u (ty_subst_hom N s f)) x) : total_tm_ob N Θ)
    = (ty_subst (cwf_ty N) w Y; tm_along N Θ (ty_subst_hom N w f) y).
Proof.
  destruct r.
  exact (tm_along_total_path N _ _ _ _ (ty_subst_hom_cat_comp_inv N u s f) _ _ e^)^.
Qed.

(** * 3. [E] along a composite *)

Lemma ext_along_tymor `{Funext} {C : PreCategory} (M : CwF C) {Δ : C} {X X' : cwf_ty M Δ}
  (e : X = X')
  : ext_along M e = (iso_mor (idtoiso (C := ty_precategory M Δ) e^)).1.
Proof. destruct e. reflexivity. Qed.

Section ThetaComp.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFData M N)
    `{Hc : !IsPseudoCwFMor P}.

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).
  Local Notation TyN := (cwf_ty N).
  Local Notation tymorN X e := (iso_mor (idtoiso (C := ty_precategory N X) e)).
  Local Notation tymorM X e := (iso_mor (idtoiso (C := ty_precategory M X) e)).

  Lemma pm_ty_hom_tymor {Γ : C} {X Y : TyM Γ} (e : X = Y)
    : pm_ty_hom P (tymorM Γ e) = tymorN (F Γ) (ap (pm_ty P) e).
  Proof. destruct e. exact (pm_ty_hom_id P _). Qed.

  (** [θ_v⁻¹[Fu] · E_{u·v} = E_u · F(Δ'.A[v][u] -> Δ'.A[u·v])], along the paths of types. *)
  Lemma pm_ext_theta_comp {Γ Δ Δ' : C} (u : hom Δ' Δ) (v : hom Δ Γ) (A : TyM Γ)
    : cat_comp (ty_subst_hom N (fmor F u) (iso_inv (iso_is_iso (pm_theta P v A)))).1
        (cat_comp (ext_along N (ty_subst_comp TyN (fmor F u) (fmor F v) (pm_ty P A)))
           (cat_comp (ext_along N (ap (fun w => ty_subst TyN w (pm_ty P A)) (fmor_comp F u v)^^))
              (pm_ext_theta P (cat_comp u v) A)))
      = cat_comp (pm_ext_theta P u (ty_subst TyM v A))
          (fmor F (ext_along M (ty_subst_comp TyM u v A))).
  Proof.
    apply (cancel_sect_r _ _
             (iso_sect (iso_is_iso (pm_rho P Δ' (ty_subst TyM (cat_comp u v) A))))).
    unfold pm_ext_theta, pm_rho_inv. rewrite !assoc'.
    rewrite (iso_retr (iso_is_iso (pm_rho P _ _))), id_right.
    rewrite (ext_along_tymor M), assoc, (assoc (iso_inv _)).
    change (cat_comp (cat_comp (iso_inv (iso_is_iso (pm_rho P Δ' (ty_subst TyM u
                                                                   (ty_subst TyM v A)))))
                        (fmor F (tymorM Δ' (ty_subst_comp TyM u v A)^).1))
              (iso_mor (pm_rho P Δ' (ty_subst TyM (cat_comp u v) A))))
      with (pm_ty_hom P (tymorM Δ' (ty_subst_comp TyM u v A)^)).1.
    rewrite pm_ty_hom_tymor, !(ext_along_tymor N).
    refine (assoc' _ _ _ @ _).
    rewrite (assoc (tymorN _ _).1 (tymorN _ _).1), <- (ty_comp_mor N), (tymor_pp N).
    rewrite (path_ishprop ((ty_subst_comp TyN (fmor F u) (fmor F v) (pm_ty P A))^
                           @ (ap (fun w => ty_subst TyN w (pm_ty P A)) (fmor_comp F u v)^^)^)
               (pm_theta_comp_src P u v A)).
    change (cat_comp (tymorN _ (pm_theta_comp_src P u v A)).1
              (iso_mor (pm_theta P (cat_comp u v) A)).1)
      with (ty_comp N _ (tymorN _ (pm_theta_comp_src P u v A))
              (iso_mor (pm_theta P (cat_comp u v) A))).1.
    rewrite (pm_theta_comp P). cbn [ty_comp pr1].
    rewrite assoc.
    change (cat_comp (ty_subst_hom N (fmor F u) (iso_inv (iso_is_iso (pm_theta P v A)))).1
              (ty_subst_hom N (fmor F u) (iso_mor (pm_theta P v A))).1)
      with (ty_comp N _ (ty_subst_hom N (fmor F u) (iso_inv (iso_is_iso (pm_theta P v A))))
              (ty_subst_hom N (fmor F u) (iso_mor (pm_theta P v A)))).1.
    rewrite <- (ty_subst_hom_comp N).
    rewrite (iso_retr (iso_is_iso (pm_theta P v A))
             : ty_comp N _ _ (iso_mor (pm_theta P v A)) = ty_id N _ _).
    rewrite (ty_subst_hom_id N). exact (id_left _).
  Qed.

End ThetaComp.
