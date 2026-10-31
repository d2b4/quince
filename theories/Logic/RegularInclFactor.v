(** Factoring through the subobjects [{x̄ | φ}] of [{x̄ | ⊤}] in the
    syntactic category R(T) of a regular theory. An arrow
    [{γ} : c -> {x̄ | ⊤}] factors through the inclusion of [{x̄ | φ}]
    exactly when [γ ⊢ φ] ([factors_rt_incl_iff]): one way by the domain
    of the factor and the right unit law, the other by changing [γ]'s
    codomain. So [{x̄ | ⊤}] is the top, [{x̄ | φ ∧ ψ}] the meet,
    [{x̄ | φ[σ]}] the pullback of [{ȳ | φ}] along the tuple of [σ]
    ([factors_rt_incl_subst]), by replacing [σ(x̄)] by [ȳ] in the
    composite [γ ; σ] one way and introducing [ȳ := σ(x̄)] the other,
    and [{x̄ | s = t}] the equaliser of [s] and [t]
    ([factors_rt_incl_req]), through the equaliser
    [{x̄ | ∃y (s = y ∧ t = y)}] of [Logic/RegularEqualizer].

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 6, p. 29,
    where these are the cases of "[{z̄ | φ}^(U) = {z̄ | φ}]", which
    Butz calls an easy induction and does not prove.

    Contents:
    1. Factoring through an inclusion
    2. Composing with a tuple
    3. Equations
    4. Factoring in R(T)
    5. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus,
    RegularDerived, RegularBlock, RegularFunctional, RegularCompose,
    RegularLaws, RegularProduct, RegularPullback, RegularCover,
    RegularEqualizer, Subobject, SubobjectImage, RegularSynCat,
    RegularTerminal, RegularMonic, RegularTuples; Categories Category,
    MonicEpi, Equalizer; TypeTheory Binding, Substitution; Hierarchy
    FinSets, FinBlocks; HoTT Basics, Types, Truncations.Core,
    Colimits.Quotient, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category MonicEpi Equalizer.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularDerived RegularBlock
  RegularFunctional RegularCompose RegularLaws RegularProduct RegularPullback RegularCover
  RegularEqualizer Subobject SubobjectImage RegularSynCat RegularTerminal RegularMonic
  RegularTuples.

(** * 1. Factoring through an inclusion *)

Section Inclusion.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence}.

  (** [{x̄ | φ}] as a subobject of [{x̄ | ⊤}]. *)
  Definition rt_incl {n : nat} (φ : rform Sg n) : Subobject (C := rt_cat T) (rt_pow n)
    := Build_Subobject (C := rt_cat T) ((n; φ) : rt_ob)
         (class_of _ (rfun_incl T (rd_top φ))) (ismonic_rt_incl T (rd_top φ)).

  (** [{γ}] factors through [{x̄ | φ}] exactly when [γ ⊢ φ]. *)
  Theorem factors_rt_incl_iff {n : nat} {c : rt_ob (Sg := Sg)} (γ : rfun T c (rt_pow n))
    (φ : rform Sg n)
    : FactorsThrough (C := rt_cat T) (class_of _ γ) (rt_incl φ)
      <-> merely (rderiv T γ.1 (rsubst φ (bvar n c.1))).
  Proof.
    split.
    - intros [k p]. revert k p. srapply Quotient_ind_hprop. intros w p.
      pose proof (rt_class_path_deriv T γ (rfun_comp T w (rfun_incl T (rd_top φ))) p^) as d.
      strip_truncations. apply tr.
      exact (rd_cut _ _ _ d (rd_cut _ _ _ (rd_rcomp_id_r T)
               (rd_cut _ _ _ (rf_dom T _ _ _ w.2) (rd_and_snd T _ _)))).
    - intro d. strip_truncations.
      exists (class_of _ ((γ.1; rf_cod_change T γ.2 d) : rfun T c (n; φ))).
      exact (rt_eq_of_deriv T (rfun_comp T ((γ.1; rf_cod_change T γ.2 d) : rfun T c (n; φ))
                                 (rfun_incl T (rd_top φ))) γ (rd_rcomp_id_r T)).
  Qed.

End Inclusion.

(** * 2. Composing with a tuple *)

Section Tuple.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.
  Context {n m l : nat} (γ : rform Sg (n + l)%nat)
    (σ : Fin m -> term Sg n) (φ : rform Sg m).

  (** [γ(w̄, x̄) ⊢ φ(σ(x̄))] gives [∃x̄ (γ(w̄, x̄) ∧ σ(x̄) = ȳ) ⊢ φ(ȳ)],
      replacing [σ(x̄)] by [ȳ]; and back, introducing [ȳ := σ(x̄)]. *)
  Definition rd_rcomp_tuple (d : rderiv T γ (rsubst (rsubst φ σ) (bvar n l)))
    : rderiv T (rcomp γ (rgraph rtop σ)) (rsubst φ (bvar m l)).
  Proof.
    refine (rd_exs_elim T n _ _ _).
    pose (S1 := fun i => subst (σ i) (blk1 (Sg := Sg) n m l)).
    pose proof (rd_subst _ _ (fin_app n l (blk1 n m l) (blk3 n m l)) d) as d'.
    unfold rcomp. rewrite rgraph_at.
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ (rd_cut _ _ _ (rd_and_snd T _ _) (rd_and_snd T _ _))
                            (rd_cut _ _ _ (rd_and_fst T _ _) (transport (rderiv T _) _ d')))
              (transport (rderiv T _) _ (rd_replace T φ S1 (blk2 n m l)))).
    - refine (rsubst_rsubst _ _ _ @ rsubst_rsubst_pw φ σ _ S1 _). intro i.
      refine (subst_ext _ _ _ _). intro x. exact (fin_app_l n l _ _ x).
    - exact (rsubst_rsubst_pw φ (bvar m l) (ovar n (m + l)) (blk2 n m l) (fun i => idpath))^.
  Defined. (* data: a derivation *)

  Definition rd_rcomp_tuple_inv
    (e : rderiv T (rcomp γ (rgraph rtop σ)) (rsubst φ (bvar m l)))
    : rderiv T γ (rsubst (rsubst φ σ) (bvar n l)).
  Proof.
    pose (Z := fun i => subst (σ i) (bvar (Sg := Sg) n l)).
    pose proof (rd_rcomp_intro_at T γ (rgraph rtop σ) (ovar n l) (bvar n l) Z) as d.
    rewrite rsubst_join_var, rgraph_at in d.
    pose proof (rd_subst _ _ (fin_app m l Z (ovar n l)) e) as e'.
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ (rd_refl γ)
                            (rd_and_intro T _ _ _ (rd_top _) (rd_reqs_refl T _)))
              (rd_cut _ _ _ d (transport (rderiv T _) _ e'))).
    refine (rsubst_rsubst_pw _ _ _ Z _ @ (rsubst_rsubst φ σ _)^). intro i.
    exact (fin_app_l m l Z _ i).
  Defined. (* data: a derivation *)

End Tuple.

(** * 3. Equations *)

Section Equation.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext} {n : nat} (s t : term Sg n).

  Local Notation εst := (req_form (rgraph rtop (fun _ : Fin 1 => s)) (rgraph rtop (fun _ : Fin 1 => t))).

  (** [∃y (s = y ∧ t = y)] and [s = t], one way and the other. *)
  Definition rd_eqz_req : rderiv T εst (req s t).
  Proof.
    refine (rd_exs_elim T 1 _ _ _).
    exact (rd_trans T (rd_cut _ _ _ (rd_and_fst T _ _) (rd_cut _ _ _ (rd_and_snd T _ _) (rd_and_snd T _ _)))
             (rd_sym T (rd_cut _ _ _ (rd_and_snd T _ _) (rd_cut _ _ _ (rd_and_snd T _ _) (rd_and_snd T _ _))))).
  Defined. (* data: a derivation *)

  Definition rd_req_eqz : rderiv T (req s t) εst.
  Proof.
    refine (rd_cut _ _ _ _ (rd_exs_intro T 1 _ (fun _ => t))).
    cbn [rsubst]. rewrite !rgraph_at, !(path_forall _ _ (fun i : Fin 1 => subst_var _)).
    exact (rd_and_intro T _ _ _ (rd_and_intro T _ _ _ (rd_top _) (rd_rconj_intro T _ (fun _ => rd_refl _)))
             (rd_and_intro T _ _ _ (rd_top _) (rd_reqs_refl T _))).
  Defined. (* data: a derivation *)

End Equation.

(** * 4. Factoring in R(T) *)

Section Factor.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence}.

  Local Notation FT := (FactorsThrough (C := rt_cat T)).

  (** Along a derivation. *)
  Lemma factors_rt_incl_deriv {n : nat} {c : rt_ob (Sg := Sg)} {φ ψ : rform Sg n}
    (d : rderiv T φ ψ) (h : rt_hom T c (rt_pow n))
    : FT h (rt_incl T φ) -> FT h (rt_incl T ψ).
  Proof.
    revert h. srapply Quotient_ind_hprop. intros γ f.
    apply (snd (factors_rt_incl_iff T γ ψ)).
    exact (Trunc_functor _ (fun e => rd_cut _ _ _ e (rd_subst _ _ _ d))
             (fst (factors_rt_incl_iff T γ φ) f)).
  Qed.

  Lemma factors_rt_incl_top {n : nat} {c : rt_ob (Sg := Sg)} (h : rt_hom T c (rt_pow n))
    : FT h (rt_incl T rtop).
  Proof.
    revert h. srapply Quotient_ind_hprop. intro γ.
    exact (snd (factors_rt_incl_iff T γ rtop) (tr (rd_top _))).
  Qed.

  Lemma factors_rt_incl_and {n : nat} {c : rt_ob (Sg := Sg)} (h : rt_hom T c (rt_pow n))
    (φ ψ : rform Sg n)
    : FT h (rt_incl T (rand φ ψ)) <-> FT h (rt_incl T φ) * FT h (rt_incl T ψ).
  Proof.
    split.
    - intro f. exact (factors_rt_incl_deriv (rd_and_fst T _ _) h f,
                      factors_rt_incl_deriv (rd_and_snd T _ _) h f).
    - revert h. srapply Quotient_ind_hprop. intros γ [f g].
      apply (snd (factors_rt_incl_iff T γ _)).
      pose proof (fst (factors_rt_incl_iff T γ φ) f) as d.
      pose proof (fst (factors_rt_incl_iff T γ ψ) g) as e.
      strip_truncations. exact (tr (rd_and_intro T _ _ _ d e)).
  Qed.

  (** [{x̄ | φ[σ]}] is the pullback of [{ȳ | φ}] along the tuple [σ]. *)
  Lemma factors_rt_incl_subst {n m : nat} {c : rt_ob (Sg := Sg)} (h : rt_hom T c (rt_pow n))
    (σ : Fin m -> term Sg n) (φ : rform Sg m)
    : FT h (rt_incl T (rsubst φ σ)) <-> FT (cat_comp (A := rt_cat T) h (rt_tuple T σ)) (rt_incl T φ).
  Proof.
    revert h. srapply Quotient_ind_hprop. intro γ.
    refine (iff_compose (factors_rt_incl_iff T γ _)
              (iff_compose _ (iff_inverse (factors_rt_incl_iff T (rfun_comp T γ (rfun_tuple T σ)) φ)))).
    split; apply Trunc_functor; [exact (rd_rcomp_tuple T γ.1 σ φ) | exact (rd_rcomp_tuple_inv T γ.1 σ φ)].
  Qed.

  (** [{x̄ | s = t}] is the equaliser of [s] and [t]. *)
  Lemma factors_rt_incl_req {n : nat} {c : rt_ob (Sg := Sg)} (h : rt_hom T c (rt_pow n))
    (s t : term Sg n)
    : FT h (rt_incl T (req s t))
      <-> cat_comp (A := rt_cat T) h (rt_tuple T (fun _ : Fin 1 => s))
          = cat_comp (A := rt_cat T) h (rt_tuple T (fun _ : Fin 1 => t)).
  Proof.
    pose (E := isequalizer_rt_eqz T (rfun_tuple T (fun _ : Fin 1 => s)) (rfun_tuple T (fun _ : Fin 1 => t))).
    assert (p : rt_eqz_incl T (rfun_tuple T (fun _ : Fin 1 => s)) (rfun_tuple T (fun _ : Fin 1 => t))
                = sub_mor (rt_incl T (req_form (rgraph rtop (fun _ : Fin 1 => s))
                                                (rgraph rtop (fun _ : Fin 1 => t))))).
    { exact (rt_eq_of_deriv T (rfun_eqz_incl T _ _) (rfun_incl T (rd_top _)) (rd_refl _)). }
    split.
    - intro f. destruct (factors_rt_incl_deriv (rd_req_eqz T s t) h f) as [k q].
      refine (ap (fun w => cat_comp w _) q^ @ assoc' _ _ _ @ _ @ assoc _ _ _ @ ap (fun w => cat_comp w _) q).
      refine (ap (cat_comp k) _).
      exact (ap (fun w => cat_comp w _) p^ @ fst E @ ap (fun w => cat_comp w _) p).
    - intro e. apply (factors_rt_incl_deriv (rd_eqz_req T s t) h).
      pose (K := @center _ (snd E c h e)).
      exact (K.1; ap (cat_comp K.1) p^ @ K.2).
  Qed.

End Factor.

(** * 5. Examples *)

Example rt_incl_dom {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {n : nat} (φ : rform Sg n)
  : sub_dom (rt_incl T φ) = ((n; φ) : rt_ob) := idpath.

(** The inclusion is the identity formula [φ(x̄) ∧ x̄ = x̄']. *)
Example rt_incl_mor {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {n : nat} (φ : rform Sg n)
  : sub_mor (rt_incl T φ) = class_of _ (rfun_incl T (rd_top φ)) := idpath.

(** The equaliser formula of [s] and [t] that [rd_eqz_req] and
    [rd_req_eqz] compare with [s = t]. *)
Example req_form_terms {Sg : FolSig} `{Funext} {n : nat} (s t : term Sg n)
  : req_form (rgraph rtop (fun _ : Fin 1 => s)) (rgraph rtop (fun _ : Fin 1 => t))
    = rexs 1 (rand (rgraph rtop (fun _ : Fin 1 => s)) (rgraph rtop (fun _ : Fin 1 => t)))
  := idpath.
