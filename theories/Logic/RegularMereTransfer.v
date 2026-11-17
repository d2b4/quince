(** Regularity, as the proposition [IsRegularMere] of
    Logic/RegularMere.v, carried along a fully faithful functor
    [F : C -> D] whose every object of [D] is merely an [F c]. Such a
    functor preserves and reflects regular epis ([ff_isregularepi],
    [ff_isregularepi_reflect]), as it does coequalisers
    (Categories/FullyFaithfulPullbacks.v), and carries a pullback and a
    regular epi-mono factorisation in [C] to one in [D]. Each clause of
    [IsRegularMere] is a proposition, so its objects may be taken to be
    images and its morphisms images of morphisms: [D] is regular when
    [C] is ([isregularmere_ff]).

    Original: no source for the proofs; written for
    Logic/RegularClassRegular.v, where R(T) with classes of formulas as
    objects inherits Butz's Proposition 6.3 ("Regular categories and
    regular logic", BRICS Lecture Series LS-98-2, October 1998, p. 29)
    from R(T) with formulas as objects.

    Contents:
    1. Regular epis
    2. Pullbacks and factorisations
    3. Regularity
    4. Examples

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor FullyFaithful Terminal Equalizer
  Coequalizer MonicEpi FullyFaithfulPullbacks.
From Quince.Logic Require Import Subobject RegularEpi RegularImage RegularMere.

Section Transfer.

  Context `{Funext} {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F)
    (S : forall d : D, merely {c : C & F c = d}).

  (** * 1. Regular epis *)

  Theorem ff_isregularepi {a b : C} {e : hom a b} (E : IsRegularEpi e)
    : IsRegularEpi (fmor F e).
  Proof.
    revert E. apply Trunc_functor. intros [w [g1 [g2 E]]].
    exact (F w; (fmor F g1; (fmor F g2; ff_iscoequalizer F FF S E))).
  Qed.

  Theorem ff_isregularepi_reflect {a b : C} {e : hom a b} (E : IsRegularEpi (fmor F e))
    : IsRegularEpi e.
  Proof.
    revert E. apply Trunc_rec. intros [w [g1 [g2 E]]]. revert w g1 g2 E.
    refine (ff_surj_ind F S _ _). intro w.
    refine (ff_hom_ind F FF _ _). intro g1. refine (ff_hom_ind F FF _ _). intros g2 E.
    exact (isregularepi_coequalizer (ff_iscoequalizer_reflect F FF E)).
  Qed.

  (** * 2. Pullbacks and factorisations *)

  Definition ff_pullbackof {a b c : C} {f : hom a c} {g : hom b c} (P : PullbackOf f g)
    : PullbackOf (fmor F f) (fmor F g)
    := Build_PullbackOf (F (pb_ob P)) (fmor F (pb_pr1 P)) (fmor F (pb_pr2 P))
         (ff_ispullback F FF S (pb_ispullback P)).

  Definition ff_factorisation {a c : C} {u : hom a c} (M : RegEpiMonoFactorisation u)
    : RegEpiMonoFactorisation (fmor F u)
    := Build_RegEpiMonoFactorisation (F (fac_mid M)) (fmor F (fac_epi M)) (fmor F (fac_mono M))
         (ff_isregularepi (fac_regular M)) (ff_ismonic F FF S (fac_monic M))
         ((fmor_comp F _ _)^ @ ap (fmor F) (fac_comm M)).

  (** * 3. Regularity *)

  Theorem isregularmere_ff (R : IsRegularMere C) : IsRegularMere D.
  Proof.
    snapply Build_IsRegularMere.
    - exact (Trunc_functor _ (fun z => (F z.1; ff_isterminal F FF S z.2)) (rm_terminal R)).
    - refine (ff_surj_ind F S _ _); intro a. refine (ff_surj_ind F S _ _); intro b.
      refine (ff_surj_ind F S _ _); intro c.
      refine (ff_hom_ind F FF _ _); intro f. refine (ff_hom_ind F FF _ _); intro g.
      exact (Trunc_functor _ ff_pullbackof (rm_pullbacks R f g)).
    - refine (ff_surj_ind F S _ _); intro a. refine (ff_surj_ind F S _ _); intro c.
      refine (ff_hom_ind F FF _ _); intro u.
      exact (Trunc_functor _ ff_factorisation (rm_factorisations R u)).
    - refine (ff_surj_ind F S _ _); intro a. refine (ff_surj_ind F S _ _); intro b.
      refine (ff_surj_ind F S _ _); intro c. refine (ff_surj_ind F S _ _); intro P.
      refine (ff_hom_ind F FF _ _); intro f. refine (ff_hom_ind F FF _ _); intro g.
      refine (ff_hom_ind F FF _ _); intro p1. refine (ff_hom_ind F FF _ _); intros p2 Hp Hg.
      exact (ff_isregularepi
               (rm_stable R (ff_ispullback_reflect F FF Hp) (ff_isregularepi_reflect Hg))).
  Qed.

End Transfer.

(** * 4. Examples *)

(** The pullback in [D] is the image of the one in [C]. *)
Example ff_pullbackof_ob `{Funext} {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F)
  S {a b c : C} {f : hom a c} {g : hom b c} (P : PullbackOf f g)
  : pb_ob (ff_pullbackof F FF S P) = F (pb_ob P) := idpath.

Example ff_factorisation_mono `{Funext} {C D : PreCategory} (F : Functor C D)
  (FF : fully_faithful F) S {a c : C} {u : hom a c} (M : RegEpiMonoFactorisation u)
  : fac_mono (ff_factorisation F FF S M) = fmor F (fac_mono M) := idpath.
