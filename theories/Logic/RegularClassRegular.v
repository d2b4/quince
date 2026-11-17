(** R(T) with classes of formulas as objects, [rtc_cat] of
    Logic/RegularClassCat.v, is a regular category with its structure
    chosen, without a choice principle. The pullback of Butz's Lemma 6.1
    (iv), [{(x̄, ȳ) | ∃z̄ (φ(x̄, z̄) ∧ γ(ȳ, z̄))}], and its projections are
    built from the formulas [φ] and [γ] alone and respect provable
    equivalence, so they are functions of the classes ([rtc_pb]); so are
    the image [{ȳ | ∃x̄ φ}], the corestriction [{φ}] to it and the
    inclusion ([rtc_factorisation]). On representatives each is the
    comparison functor's image of the construction in [rt_cat]
    ([rtc_pb1_cls], [rtc_fac_epi_cls]), and the functor is fully
    faithful and onto objects merely, so the universal properties carry
    over (Categories/FullyFaithfulPullbacks.v), and so does regularity
    as a proposition ([rtc_isregularmere], by
    Logic/RegularMereTransfer.v). With [{· | ⊤}] terminal, a regular
    structure follows ([rtc_regular]).

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Lemma 6.1 (iv)
    (p. 27) for the pullback, the remark after Lemma 6.1 (p. 27) that
    with classes as objects such objects "are actually unique, and not
    just unique up to isomorphism", and Proposition 6.3 (p. 29). Over
    formulas as objects (Logic/RegularSynRegular.v) the pullbacks and
    factorisations exist only merely, since they are read off
    representatives of classes of morphisms; with classes as objects
    they are chosen, and [IsRegular] holds outright.

    Contents:
    1. Pullbacks of classes
    2. Factorisations of classes
    3. R(T) on classes is regular
    4. Examples

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinBlocks.
From Quince.TypeTheory Require Import Binding.
From Quince.Categories Require Import Category Functor FullyFaithful Terminal Equalizer
  MonicEpi FullyFaithfulPullbacks.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularBlock
  RegularFunctional RegularCompose RegularSynCat RegularProduct RegularPullback RegularMonic RegularCoverEpi
  Subobject RegularEpi RegularImage RegularMere RegularCategory RegularSynRegular
  RegularMereTransfer RegularClasses RegularClassCat RegularClassLimits.

Local Notation F T := (rt_cls_functor T).

(** * 1. Pullbacks of classes *)

Section Pullbacks.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence}.

  Definition rd_rpb_mono {m k n : nat} {φ φ' : rform Sg (n + m)%nat} {γ γ' : rform Sg (n + k)%nat}
    (d : rderiv T φ φ') (e : rderiv T γ γ') : rderiv T (rpb_form φ γ) (rpb_form φ' γ')
    := rd_rcomp_mono T d (rd_subst _ _ _ e).

  (** [∃z̄ (φ(x̄, z̄) ∧ γ(ȳ, z̄))] and its projections' graphs, on classes. *)
  Definition rcls_pb {m k n : nat} : rcls T (n + m) -> rcls T (n + k) -> rcls T (k + m)
    := rcls_lift2 T rpb_form (fun _ _ _ _ d e => rd_rpb_mono d e).

  Definition rcls_pb1 {m k n : nat} : rcls T (n + m) -> rcls T (n + k) -> rcls T (m + (k + m))
    := rcls_lift2 T (fun φ γ => rgraph (rpb_form φ γ) (ovar k m))
         (fun _ _ _ _ d e => rd_rgraph_mono T _ (rd_rpb_mono d e)).

  Definition rcls_pb2 {m k n : nat} : rcls T (n + m) -> rcls T (n + k) -> rcls T (k + (k + m))
    := rcls_lift2 T (fun φ γ => rgraph (rpb_form φ γ) (bvar k m))
         (fun _ _ _ _ d e => rd_rgraph_mono T _ (rd_rpb_mono d e)).

  Definition rfun_cls_pb1 {m k n : nat} (P : rcls T m) (R : rcls T n) (Φ : rcls T (n + m))
    (Γ : rcls T (n + k)) (fΦ : rfun_cls T P R Φ)
    : rfun_cls T (rcls_pb Φ Γ) P (rcls_pb1 Φ Γ).
  Proof.
    revert P R Φ Γ fΦ.
    srapply Quotient_ind_hprop; intro p; srapply Quotient_ind_hprop; intro r.
    srapply Quotient_ind_hprop; intro φ; srapply Quotient_ind_hprop; intros γ fφ.
    cbn in fφ |- *. strip_truncations.
    exact (tr (rgraph_functional T (rd_pb_dom1 T (γ := γ) fφ))).
  Qed.

  Definition rfun_cls_pb2 {m k n : nat} (Q : rcls T k) (R : rcls T n) (Φ : rcls T (n + m))
    (Γ : rcls T (n + k)) (fΓ : rfun_cls T Q R Γ)
    : rfun_cls T (rcls_pb Φ Γ) Q (rcls_pb2 Φ Γ).
  Proof.
    revert Q R Φ Γ fΓ.
    srapply Quotient_ind_hprop; intro q; srapply Quotient_ind_hprop; intro r.
    srapply Quotient_ind_hprop; intro φ; srapply Quotient_ind_hprop; intros γ fγ.
    cbn in fγ |- *. strip_truncations.
    exact (tr (rgraph_functional T (rd_pb_dom2 T (φ := φ) fγ))).
  Qed.

  Context {a b c : rtc_ob T (Sg := Sg)} (f : rtc_hom T a c) (g : rtc_hom T b c).

  Definition rtc_pb_ob : rtc_ob T := ((b.1 + a.1)%nat; rcls_pb f.1 g.1).

  Definition rtc_pb1 : rtc_hom T rtc_pb_ob a := (rcls_pb1 f.1 g.1; rfun_cls_pb1 a.2 c.2 f.1 g.1 f.2).

  Definition rtc_pb2 : rtc_hom T rtc_pb_ob b := (rcls_pb2 f.1 g.1; rfun_cls_pb2 b.2 c.2 f.1 g.1 g.2).

End Pullbacks.

Section PullbackCls.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence}.

  (** On representatives, the projections are the functor's images. *)
  Lemma rtc_pb1_cls {a b c : rt_ob (Sg := Sg)} (f : rfun T a c) (g : rfun T b c)
    : rtc_pb1 T (fmor (F T) (class_of _ f)) (fmor (F T) (class_of _ g))
      = fmor (F T) (rt_pb1 T f g).
  Proof. refine (path_sigma_hprop _ _ _). reflexivity. Qed.

  Lemma rtc_pb2_cls {a b c : rt_ob (Sg := Sg)} (f : rfun T a c) (g : rfun T b c)
    : rtc_pb2 T (fmor (F T) (class_of _ f)) (fmor (F T) (class_of _ g))
      = fmor (F T) (rt_pb2 T f g).
  Proof. refine (path_sigma_hprop _ _ _). reflexivity. Qed.

  (** Butz's Lemma 6.1 (iv), on classes. *)
  Theorem ispullback_rtc_pb (a b c : rtc_ob T) (f : rtc_hom T a c) (g : rtc_hom T b c)
    : @IsPullback (rtc_cat T) a b c (rtc_pb_ob T f g) f g (rtc_pb1 T f g) (rtc_pb2 T f g).
  Proof.
    revert a b c f g.
    refine (ff_surj_ind (F T) (rt_cls_surj T) _ _); intro a.
    refine (ff_surj_ind (F T) (rt_cls_surj T) _ _); intro b.
    refine (ff_surj_ind (F T) (rt_cls_surj T) _ _); intro c.
    refine (ff_hom_ind (F T) (fully_faithful_rt_cls T) _ _).
    srapply Quotient_ind_hprop; intro f.
    refine (ff_hom_ind (F T) (fully_faithful_rt_cls T) _ _).
    srapply Quotient_ind_hprop; intro g.
    cbv beta. rewrite (rtc_pb1_cls f g), (rtc_pb2_cls f g).
    exact (ff_ispullback (F T) (fully_faithful_rt_cls T) (rt_cls_surj T) (ispullback_rt_pb T f g)).
  Qed.

  Definition rtc_pullbacks : Pullbacks (rtc_cat T)
    := fun a b c f g => Build_PullbackOf (C := rtc_cat T) (rtc_pb_ob T f g) (rtc_pb1 T f g) (rtc_pb2 T f g)
                          (ispullback_rtc_pb a b c f g).

End PullbackCls.

(** * 2. Factorisations of classes *)

Section Factorisations.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence}.

  Definition rd_rimage_mono {m k : nat} {φ φ' : rform Sg (k + m)%nat} (d : rderiv T φ φ')
    : rderiv T (rexs m (rconv φ)) (rexs m (rconv φ'))
    := rd_exs_mono T m (rd_subst _ _ _ d).

  (** [∃x̄ φ(x̄, ȳ)], on classes. *)
  Definition rcls_image {m k : nat} : rcls T (k + m) -> rcls T k.
  Proof.
    srefine (Quotient_rec _ _ (fun φ => rcls_of T (rexs m (rconv φ))) _).
    intros φ φ' e. strip_truncations.
    exact (rcls_path T (rd_rimage_mono (fst e)) (rd_rimage_mono (snd e))).
  Defined. (* computes: [rcls_image_class] *)

  Definition rfun_cls_corestrict {m k : nat} (P : rcls T m) (Q : rcls T k) (Φ : rcls T (k + m))
    (fΦ : rfun_cls T P Q Φ) : rfun_cls T P (rcls_image Φ) Φ.
  Proof.
    revert P Q Φ fΦ.
    srapply Quotient_ind_hprop; intro p; srapply Quotient_ind_hprop; intro q.
    srapply Quotient_ind_hprop; intros φ fφ.
    cbn in fφ |- *. strip_truncations.
    exact (tr (rf_cod_change T fφ (rd_image_corestrict T))).
  Qed.

  Definition rfun_cls_image_incl {m k : nat} (P : rcls T m) (Q : rcls T k) (Φ : rcls T (k + m))
    (fΦ : rfun_cls T P Q Φ) : rfun_cls T (rcls_image Φ) Q (rcls_id T (rcls_image Φ)).
  Proof.
    revert P Q Φ fΦ.
    srapply Quotient_ind_hprop; intro p; srapply Quotient_ind_hprop; intro q.
    srapply Quotient_ind_hprop; intros φ fφ.
    cbn in fφ |- *. strip_truncations.
    exact (tr (rincl_functional T (rd_image_incl T fφ))).
  Qed.

  Context {a b : rtc_ob T (Sg := Sg)} (f : rtc_hom T a b).

  (** [{ȳ | ∃x̄ φ}], [{φ}] corestricted to it, and its inclusion. *)
  Definition rtc_image : rtc_ob T := (b.1; rcls_image f.1).

  Definition rtc_fac_epi : rtc_hom T a rtc_image := (f.1; rfun_cls_corestrict a.2 b.2 f.1 f.2).

  Definition rtc_fac_mono : rtc_hom T rtc_image b
    := (rcls_id T (rcls_image f.1); rfun_cls_image_incl a.2 b.2 f.1 f.2).

End Factorisations.

Section FactorisationCls.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence}.

  Lemma rtc_fac_epi_cls {a b : rt_ob (Sg := Sg)} (f : rfun T a b)
    : rtc_fac_epi T (fmor (F T) (class_of _ f)) = fmor (F T) (class_of _ (rfun_image_corestrict T f)).
  Proof. refine (path_sigma_hprop _ _ _). reflexivity. Qed.

  Lemma rtc_fac_mono_cls {a b : rt_ob (Sg := Sg)} (f : rfun T a b)
    : rtc_fac_mono T (fmor (F T) (class_of _ f)) = fmor (F T) (class_of _ (rfun_image_incl T f)).
  Proof. refine (path_sigma_hprop _ _ _). reflexivity. Qed.

  (** On a representative, the factorisation is the image of
      [rt_factorisation]; its three properties are propositions. *)
  Local Ltac reduce_reps :=
    refine (ff_surj_ind (F T) (rt_cls_surj T) _ _); intro a;
    refine (ff_surj_ind (F T) (rt_cls_surj T) _ _); intro b;
    refine (ff_hom_ind (F T) (fully_faithful_rt_cls T) _ _);
    srapply Quotient_ind_hprop; intro f; cbv beta;
    rewrite ?rtc_fac_epi_cls, ?rtc_fac_mono_cls.

  Lemma isregularepi_rtc_fac_epi (a b : rtc_ob T) (f : rtc_hom T a b)
    : IsRegularEpi (C := rtc_cat T) (rtc_fac_epi T f).
  Proof.
    revert a b f. reduce_reps.
    exact (ff_isregularepi (F T) (fully_faithful_rt_cls T) (rt_cls_surj T)
             (fac_regular (rt_factorisation T f))).
  Qed.

  Lemma ismonic_rtc_fac_mono (a b : rtc_ob T) (f : rtc_hom T a b)
    : IsMonic (C := rtc_cat T) (rtc_fac_mono T f).
  Proof.
    revert a b f. reduce_reps.
    exact (ff_ismonic (F T) (fully_faithful_rt_cls T) (rt_cls_surj T)
             (fac_monic (rt_factorisation T f))).
  Qed.

  Lemma rtc_fac_comm (a b : rtc_ob T) (f : rtc_hom T a b)
    : cat_comp (A := rtc_cat T) (rtc_fac_epi T f) (rtc_fac_mono T f) = f.
  Proof.
    revert a b f. reduce_reps.
    exact ((fmor_comp (F T) _ _)^ @ ap (fmor (F T)) (fac_comm (rt_factorisation T f))).
  Qed.

  Definition rtc_factorisation (a b : rtc_ob T) (f : rtc_hom T a b)
    : @RegEpiMonoFactorisation (rtc_cat T) a b f
    := Build_RegEpiMonoFactorisation (C := rtc_cat T) (rtc_image T f) (rtc_fac_epi T f)
         (rtc_fac_mono T f) (isregularepi_rtc_fac_epi a b f) (ismonic_rtc_fac_mono a b f)
         (rtc_fac_comm a b f).

End FactorisationCls.

(** * 3. R(T) on classes is regular *)

(** Butz's Proposition 6.3, as a proposition, carried from [rt_cat]. *)
Theorem rtc_isregularmere {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  : IsRegularMere (rtc_cat T).
Proof.
  exact (isregularmere_ff (F T) (fully_faithful_rt_cls T) (rt_cls_surj T) (rt_isregularmere T)).
Qed.

(** With its structure chosen, and no choice principle. *)
Definition rtc_regular {Sg : FolSig} (T : RegTheory Sg) `{Univalence} : IsRegular (rtc_cat T)
  := regular_of_mere (rtc_isregularmere T) (isterminal_rtc_top T) (rtc_pullbacks T)
       (rtc_factorisation T). (* data: the chosen structure *)

(** * 4. Examples *)

(** On representatives, the pullback object is the class of Butz's formula. *)
Example rtc_pb_ob_cls {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {a b c : rt_ob (Sg := Sg)}
  (f : rfun T a c) (g : rfun T b c)
  : rtc_pb_ob T (fmor (F T) (class_of _ f)) (fmor (F T) (class_of _ g)) = rt_cls T (rt_pb T f g)
  := idpath.

Example rcls_pb_class {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {m k n : nat}
  (φ : rform Sg (n + m)) (γ : rform Sg (n + k))
  : rcls_pb T (rcls_of T φ) (rcls_of T γ) = rcls_of T (rpb_form φ γ) := idpath.

Example rcls_pb1_class {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {m k n : nat}
  (φ : rform Sg (n + m)) (γ : rform Sg (n + k))
  : rcls_pb1 T (rcls_of T φ) (rcls_of T γ) = rcls_of T (rgraph (rpb_form φ γ) (ovar k m))
  := idpath.

Example rcls_pb2_class {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {m k n : nat}
  (φ : rform Sg (n + m)) (γ : rform Sg (n + k))
  : rcls_pb2 T (rcls_of T φ) (rcls_of T γ) = rcls_of T (rgraph (rpb_form φ γ) (bvar k m))
  := idpath.

Example rcls_image_class {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {m k : nat}
  (φ : rform Sg (k + m))
  : rcls_image T (rcls_of T φ) = rcls_of T (rexs m (rconv φ)) := idpath.

Example rtc_image_cls {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {a b : rt_ob (Sg := Sg)}
  (f : rfun T a b)
  : rtc_image T (fmor (F T) (class_of _ f)) = rt_cls T (rt_image T f) := idpath.

(** The regular structure's chosen pullback is [rtc_pb_ob]. *)
Example rtc_regular_pullback {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  {a b c : rtc_ob T (Sg := Sg)} (f : rtc_hom T a c) (g : rtc_hom T b c)
  : pb_ob (reg_pullbacks (rtc_regular T) a b c f g) = rtc_pb_ob T f g := idpath.

Example rtc_regular_terminal {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  : reg_terminal (rtc_regular T) = rtc_top T := idpath.
