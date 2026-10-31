(** Regular epis of R(T). An arrow [{φ} : {x̄ | p} → {ȳ | q}] is a
    regular epi iff [q ⊢ ∃x̄ φ(x̄, ȳ)]. If [q ⊢ ∃x̄ φ], then [{φ}] is
    the coequalizer of its kernel pair: an arrow [{h}] that agrees on
    the kernel pair factors as [{φ} ; {φ° ; h}] (Logic/RegularCover.v).
    Conversely, [{φ}] factors through the inclusion of
    [{ȳ | ∃x̄ φ(x̄, ȳ)}], which is monic (Logic/RegularMonic.v); a
    regular epi lifts against it, and the lift is a section of the
    inclusion, which gives [q ⊢ ∃x̄ φ].

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Lemma 6.2 (ii)
    (p. 28), whose proof he leaves as an exercise. Under Univalence,
    as in Logic/RegularPullback.v, an equation of classes gives its
    derivation only merely, so the criterion reads: regular epi iff,
    merely, the derivation exists.

    Contents:
    1. The image of a functional formula
    2. Covers are coequalizers of their kernel pairs
    3. Regular epis are covers
    4. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus,
    RegularDerived, RegularBlock, RegularFunctional, RegularCompose,
    RegularLaws, RegularSynCat, RegularTerminal, RegularProduct,
    RegularPullback, RegularMonic, RegularCover, RegularEpi;
    Categories Category, Coequalizer, MonicEpi; TypeTheory Binding,
    Substitution; Hierarchy FinSets, FinBlocks; HoTT Basics, Types,
    Truncations.Core, Colimits.Quotient, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category Coequalizer MonicEpi.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularDerived RegularBlock
  RegularFunctional RegularCompose RegularLaws RegularSynCat RegularTerminal RegularProduct
  RegularPullback RegularMonic RegularCover RegularEpi.

(** * 1. The image of a functional formula *)

Section Image.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext} {m k : nat} {p : rform Sg m}
    {q : rform Sg k} {φ : rform Sg (k + m)%nat}.

  (** [∃x̄ φ(x̄, ȳ) ⊢ q(ȳ)]. *)
  Definition rd_image_incl (fφ : RFunctional T p q φ) : rderiv T (rexs m (rconv φ)) q
    := rd_exs_elim T m _ q (rd_cut _ _ _ (rd_conv_dom T fφ) (rd_and_fst T _ _)).

  (** [φ(x̄, ȳ) ⊢ ∃x̄' φ(x̄', ȳ)], with witness [x̄]. *)
  Definition rd_image_corestrict : rderiv T φ (rsubst (rexs m (rconv φ)) (bvar k m)).
  Proof.
    refine (transport (fun ψ => rderiv T ψ _) _ (rd_exs_intro_at T m (rconv φ) (ovar k m) (bvar k m))).
    refine (rconv_at φ _ _ @ rsubst_ext φ _ _ _ @ rsubst_var φ). blk_pw.
  Defined. (* data: a derivation, which the corestriction uses *)

  (** A section [d] of the inclusion of [∃x̄ φ] into [q] gives
      [q ⊢ ∃x̄ φ]: [q(ȳ) ∧ ȳ = ȳ ⊢ (d ; incl)(ȳ, ȳ) ⊢ ∃x̄ φ(x̄, ȳ)]. *)
  Definition rd_image_section {d : rform Sg (k + k)%nat} (fd : RFunctional T q (rexs m (rconv φ)) d)
    (e : rderiv T (rid_form q) (rcomp d (rid_form (rexs m (rconv φ)))))
    : rderiv T q (rexs m (rconv φ)).
  Proof.
    pose proof (rd_subst _ _ (fin_app k k tvar tvar)
                  (rd_cut _ _ _ e (rd_cut _ _ _ (rd_rcomp_dom T (rf_dom T _ _ _ fd)
                                                   (rf_dom T _ _ _ (rid_functional T _)))
                                     (rd_and_snd T _ _)))) as d'.
    refine (rd_cut _ _ _ _ (transport (rderiv T _) (rsubst_rsubst_pw _ _ _ tvar _ @ rsubst_var _) d')).
    2: intro; blk_simp.
    refine (rd_and_intro T _ _ _ (transport (rderiv T q) (rwk_join k q tvar tvar @ rsubst_var q)^
                                    (rd_refl q)) _).
    refine (transport (rderiv T q) (rsubst_reqs _ _ _)^ _).
    refine (transport (fun s => rderiv T q (reqs s _)) (path_forall _ _ _)^ (rd_reqs_refl T _)).
    intro; blk_simp.
  Defined. (* data: a derivation *)

End Image.

(** * 2. Covers are coequalizers of their kernel pairs *)

Section Coequalizer.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {a b : rt_ob (Sg := Sg)}
    (f : rfun T a b) (cov : rderiv T b.2 (rexs a.1 (rconv f.1))).

  (** The mediating map [φ° ; h]. *)
  Definition rfun_cover_med {c : rt_ob} (h : rfun T a c)
    (kp : rderiv T (rcomp (rgraph (rpb_form f.1 f.1) (bvar a.1 a.1)) h.1)
            (rcomp (rgraph (rpb_form f.1 f.1) (ovar a.1 a.1)) h.1))
    : rfun T b c
    := (rcomp (rconv f.1) h.1; rcover_functional T f.2 h.2 kp cov).

  (** Butz's Lemma 6.2 (ii), one way. *)
  Theorem iscoequalizer_rt_cover
    : @IsCoequalizer (rt_cat T) _ _ _ (rt_pb1 T f f) (rt_pb2 T f f) (class_of _ f).
  Proof.
    refine (rt_pb_square T f f, _).
    intros c H0. revert H0. srapply Quotient_ind_hprop. intros h E.
    pose proof (rt_class_path_deriv T (rfun_comp T (rfun_pb2 T f f) h) (rfun_comp T (rfun_pb1 T f f) h) E^)
      as kp.
    strip_truncations.
    refine (Build_Contr _ (class_of _ (rfun_cover_med h kp);
                           rt_eq_of_deriv T (rfun_comp T f (rfun_cover_med h kp)) h
                             (rd_cover_triangle T kp)) _).
    intros [V e]. apply path_sigma_hprop. revert V e. srapply Quotient_ind_hprop. intros v e.
    pose proof (rt_class_path_deriv T h (rfun_comp T f v) e^) as hv.
    strip_truncations.
    exact (rt_eq_of_deriv T (rfun_cover_med h kp) v (rd_cover_unique T f.2 hv)).
  Qed.

  Corollary isregularepi_rt_cover : @IsRegularEpi (rt_cat T) a b (class_of _ f).
  Proof. exact (isregularepi_coequalizer iscoequalizer_rt_cover). Qed.

End Coequalizer.

(** * 3. Regular epis are covers *)

Section Converse.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {a b : rt_ob (Sg := Sg)} (f : rfun T a b).

  (** [{ȳ | ∃x̄ φ(x̄, ȳ)}], with [{φ}] corestricted to it and its
      inclusion into [{ȳ | q}]. *)
  Definition rt_image : rt_ob := (b.1; rexs a.1 (rconv f.1)).

  Definition rfun_image_corestrict : rfun T a rt_image
    := (f.1; rf_cod_change T f.2 (rd_image_corestrict T)).

  Definition rfun_image_incl : rfun T rt_image b := rfun_incl T (rd_image_incl T f.2).

  Lemma rt_image_factor
    : rt_comp T (class_of _ f) (class_of _ (rfun_id T b))
      = rt_comp T (class_of _ rfun_image_corestrict) (class_of _ rfun_image_incl).
  Proof.
    exact (rt_eq_of_deriv T (rfun_comp T f (rfun_id T b)) f (rd_rcomp_id_r T)
           @ (rt_eq_of_deriv T (rfun_comp T rfun_image_corestrict rfun_image_incl) f (rd_rcomp_id_r T))^).
  Qed.

  (** Butz's Lemma 6.2 (ii), the other way. *)
  Theorem rt_cover_of_regular_epi (R : @IsRegularEpi (rt_cat T) a b (class_of _ f))
    : merely (rderiv T b.2 (rexs a.1 (rconv f.1))).
  Proof.
    destruct (regular_epi_lift (C := rt_cat T) (class_of _ f) (class_of _ rfun_image_incl)
                (class_of _ rfun_image_corestrict) (class_of _ (rfun_id T b)) R (ismonic_rt_incl T _) rt_image_factor)
      as [D [_ e]].
    revert D e. srapply Quotient_ind_hprop. intros d e.
    exact (Trunc_functor _ (rd_image_section T d.2)
             (rt_class_path_deriv T (rfun_id T b) (rfun_comp T d rfun_image_incl) e^)).
  Qed.

End Converse.

(** Butz's Lemma 6.2 (ii). *)
Theorem rt_regular_epi_iff {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {a b : rt_ob (Sg := Sg)}
  (f : rfun T a b)
  : @IsRegularEpi (rt_cat T) a b (class_of _ f) <-> merely (rderiv T b.2 (rexs a.1 (rconv f.1))).
Proof.
  split.
  - exact (rt_cover_of_regular_epi T f).
  - intro c. strip_truncations. exact (isregularepi_rt_cover T f c).
Qed.

(** * 4. Examples *)

Example rt_image_unfold `{Univalence} {Sg : FolSig} (T : RegTheory Sg) {a b : rt_ob (Sg := Sg)}
  (f : rfun T a b) : rt_image T f = (b.1; rexs a.1 (rconv f.1)) := idpath.

Example rfun_image_incl_form `{Univalence} {Sg : FolSig} (T : RegTheory Sg) {a b : rt_ob (Sg := Sg)}
  (f : rfun T a b) : (rfun_image_incl T f).1 = rid_form (rexs a.1 (rconv f.1)) := idpath.

Example rfun_image_corestrict_form `{Univalence} {Sg : FolSig} (T : RegTheory Sg)
  {a b : rt_ob (Sg := Sg)} (f : rfun T a b) : (rfun_image_corestrict T f).1 = f.1 := idpath.
