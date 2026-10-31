(** R(T) is regular. Each representative [{φ} : {x̄ | p} → {ȳ | q}]
    factors as its corestriction to [{ȳ | ∃x̄ φ}], a cover and so a
    regular epi, followed by the inclusion, which is monic
    (Logic/RegularCoverEpi.v, Logic/RegularMonic.v); every cospan has
    a pullback (Logic/RegularPullback.v), and regular epis are stable
    along every pullback square (Logic/RegularPbStable.v). The
    pullbacks and factorisations are built from representatives of
    classes, so for a class they exist only merely: R(T) satisfies
    [IsRegularMere] (Logic/RegularMere.v), and any choice of pullbacks
    and factorisations makes it a regular category in the sense of
    [IsRegular].

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Proposition 6.3
    (p. 29), whose proof cites Lemma 6.1 for finite limits and shows
    the stability of regular epis. Stating regularity as a property, a
    choice being a hypothesis, is this port's.

    Contents:
    1. Factorisations
    2. R(T) is regular
    3. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus,
    RegularBlock, RegularFunctional, RegularCompose, RegularLaws, RegularSynCat,
    RegularTerminal, RegularPullback, RegularMonic, RegularCoverEpi,
    RegularPbStable, Subobject, RegularCategory, RegularEpi,
    RegularImage, RegularMere; Categories Category, Equalizer,
    MonicEpi, Terminal; HoTT Basics, Types, Truncations.Core,
    Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Categories Require Import Category Equalizer MonicEpi Terminal.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularBlock RegularFunctional
  RegularCompose RegularLaws RegularSynCat RegularTerminal RegularPullback RegularMonic RegularCoverEpi
  RegularPbStable Subobject RegularCategory RegularEpi RegularImage RegularMere.

(** * 1. Factorisations *)

Section Regular.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence}.

  (** [{φ}] is its corestriction followed by the inclusion of
      [{ȳ | ∃x̄ φ}]: the composite derives [φ] by [rd_rcomp_id_r]. *)
  Definition rt_factorisation {a b : rt_ob (Sg := Sg)} (f : rfun T a b)
    : @RegEpiMonoFactorisation (rt_cat T) a b (class_of _ f)
    := Build_RegEpiMonoFactorisation (C := rt_cat T) (rt_image T f)
         (class_of _ (rfun_image_corestrict T f)) (class_of _ (rfun_image_incl T f))
         (isregularepi_rt_cover T (rfun_image_corestrict T f) (rd_refl _))
         (ismonic_rt_incl T _)
         (rt_eq_of_deriv T (rfun_comp T (rfun_image_corestrict T f) (rfun_image_incl T f)) f
            (rd_rcomp_id_r T)).

  Lemma rt_merely_factorisation {a b : rt_ob (Sg := Sg)} (u : rt_hom T a b)
    : merely (@RegEpiMonoFactorisation (rt_cat T) a b u).
  Proof.
    revert u. srapply Quotient_ind_hprop. intro f. exact (tr (rt_factorisation f)).
  Qed.

  (** The pullback of Butz's Lemma 6.1 (iv), as a [PullbackOf]. *)
  Lemma rt_merely_pullback {a b c : rt_ob (Sg := Sg)} (f : rt_hom T a c) (g : rt_hom T b c)
    : merely (@PullbackOf (rt_cat T) a b c f g).
  Proof.
    pose proof (rt_has_pullbacks T f g) as P. strip_truncations.
    destruct P as [P [p1 [p2 HP]]]. exact (tr (Build_PullbackOf (C := rt_cat T) (f := f) (g := g) P p1 p2 HP)).
  Qed.

  (** * 2. R(T) is regular *)

  (** Butz's Proposition 6.3. *)
  Theorem rt_isregularmere : IsRegularMere (rt_cat T).
  Proof.
    srapply Build_IsRegularMere.
    - exact (tr (rt_top; isterminal_rt_top T)).
    - intros a b c; exact rt_merely_pullback.
    - intros a c; exact rt_merely_factorisation.
    - intros a b c P f g p1 p2; exact (rt_regular_epi_pullback_stable T f g p1 p2).
  Qed.

  (** With a choice of pullbacks and factorisations. *)
  Definition rt_regular (PB : Pullbacks (rt_cat T))
    (F : forall (a c : rt_ob) (u : rt_hom T a c), @RegEpiMonoFactorisation (rt_cat T) a c u)
    : IsRegular (rt_cat T)
    := regular_of_mere rt_isregularmere (isterminal_rt_top T) PB F. (* data: the chosen structure *)

End Regular.

(** * 3. Examples *)

Example rt_factorisation_mid {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  {a b : rt_ob (Sg := Sg)} (f : rfun T a b)
  : fac_mid (rt_factorisation T f) = (b.1; rexs a.1 (rconv f.1)) := idpath.

Example rt_factorisation_mono {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  {a b : rt_ob (Sg := Sg)} (f : rfun T a b)
  : fac_mono (rt_factorisation T f) = class_of _ (rfun_image_incl T f) := idpath.

Example rt_regular_terminal {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  (PB : Pullbacks (rt_cat T)) F
  : reg_terminal (rt_regular T PB F) = rt_top := idpath.

Example rt_regular_pullbacks {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  (PB : Pullbacks (rt_cat T)) F
  : reg_pullbacks (rt_regular T PB F) = PB := idpath.
