(** Regular epis of R(T) are stable under pullback. For
    [{φ} : {x̄ | p} → {z̄ | r}] and a regular epi
    [{γ} : {ȳ | q} → {z̄ | r}], so [r ⊢ ∃ȳ γ], the first projection of
    the pullback [{(x̄, ȳ) | ∃z̄ (φ ∧ γ)}] is a cover: from [p(x̄)] get
    [φ(x̄, z̄)], hence [r(z̄)], hence [∃ȳ γ(ȳ, z̄)]; Frobenius moves
    [φ] under [∃ȳ], and [φ ∧ γ] gives the point [(x̄, ȳ)] over [x̄].
    The pullbacks of R(T) are built from representatives, so they exist
    only merely, and a choice of them is arbitrary; so stability is
    proved for every pullback square, by comparing it with the
    canonical one. In any precategory, a pullback square whose first
    projection is a regular epi makes that of every other pullback of
    the cospan one: the comparison map has a section, and a coequalizer
    composed with a retraction stays one.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Proposition 6.3 and
    its proof (p. 29), which interchanges [∃x̄] and [∃z̄] by Lemma 4.2;
    here [∃z̄] and then [∃ȳ] are eliminated in turn instead. The
    comparison of two pullbacks is this port's.

    Contents:
    1. Regular epis along two pullbacks of one cospan
    2. The cover of a pullback projection
    3. Stability in R(T)
    4. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus,
    RegularDerived, RegularBlock, RegularFunctional, RegularCompose,
    RegularLaws, RegularSynCat, RegularTerminal, RegularProduct,
    RegularPullback, RegularCover, RegularCoverEpi, RegularEpi,
    Subobject; Categories Category, Equalizer, Coequalizer; TypeTheory
    Binding, Substitution; Hierarchy FinSets, FinBlocks; HoTT Basics,
    Types, Truncations.Core, Colimits.Quotient, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category Equalizer Coequalizer.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularDerived RegularBlock
  RegularFunctional RegularCompose RegularLaws RegularSynCat RegularTerminal RegularProduct
  RegularPullback RegularCover RegularCoverEpi RegularEpi Subobject.

(** * 1. Regular epis along two pullbacks of one cospan *)

Section Compare.

  Context {C : PreCategory}.

  (** If [q] coequalizes [g1, g2], [m ; p = q] and [n ; m = 1], then
      [p] coequalizes [g1 ; m, g2 ; m]. *)
  Lemma iscoequalizer_retract {w Q P b : C} {g1 g2 : hom w Q} {q : hom Q b} {m : hom Q P}
    {n : hom P Q} {p : hom P b} (E : IsCoequalizer g1 g2 q) (nm : cat_comp n m = cat_id P)
    (mp : cat_comp m p = q)
    : IsCoequalizer (cat_comp g1 m) (cat_comp g2 m) p.
  Proof.
    split.
    - refine (assoc' _ _ _ @ ap (cat_comp g1) mp @ fst E @ ap (cat_comp g2) mp^ @ assoc _ _ _).
    - intros c h e.
      assert (e' : cat_comp g1 (cat_comp m h) = cat_comp g2 (cat_comp m h))
        by exact (assoc _ _ _ @ e @ assoc' _ _ _).
      pose (t := coeq_out E _ e').
      assert (pt : cat_comp p t = h).
      { refine ((id_left _)^ @ ap (fun z => cat_comp z (cat_comp p t)) nm^ @ assoc' _ _ _ @ _).
        refine (ap (cat_comp n) (assoc _ _ _ @ ap (fun z => cat_comp z t) mp
                                 @ coeq_out_comm E _ e') @ _).
        exact (assoc _ _ _ @ ap (fun z => cat_comp z h) nm @ id_left _). }
      refine (Build_Contr _ (t; pt) _).
      intros [t' r]. apply path_sigma_hprop. cbn.
      apply (coeq_hom_unique E).
      exact (coeq_out_comm E _ e' @ ap (cat_comp m) r^ @ assoc _ _ _
             @ ap (fun z => cat_comp z t') mp).
  Qed.

  (** The comparison [M : Q → P] has the section [N : P → Q]. *)
  Lemma isregularepi_pullback_compare {a b c P Q : C} {f : hom a c} {g : hom b c}
    {p1 : hom P a} {p2 : hom P b} {q1 : hom Q a} {q2 : hom Q b}
    (HP : IsPullback f g p1 p2) (HQ : IsPullback f g q1 q2)
    : IsRegularEpi q1 -> IsRegularEpi p1.
  Proof.
    pose (M := @center _ (snd HP Q q1 q2 (fst HQ))).
    pose (N := @center _ (snd HQ P p1 p2 (fst HP))).
    assert (nm : cat_comp N.1 M.1 = cat_id P).
    { refine (ap pr1 (@path_contr _ (snd HP P p1 p2 (fst HP)) (_; (_, _)) (cat_id P; (id_left _, id_left _)))).
      - exact (assoc' _ _ _ @ ap (cat_comp N.1) (fst M.2) @ fst N.2).
      - exact (assoc' _ _ _ @ ap (cat_comp N.1) (snd M.2) @ snd N.2). }
    apply Trunc_functor. intros [w [g1 [g2 E]]].
    exact (w; (cat_comp g1 M.1; (cat_comp g2 M.1; iscoequalizer_retract E nm (fst M.2)))).
  Qed.

End Compare.

(** * 2. The cover of a pullback projection *)

Section Cover.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.

  (** [P(Ȳ, X̄) ⊢ ∃w̄ (P(w̄) ∧ X̄ = π₁(w̄))], with witness [(Ȳ, X̄)]. *)
  Definition rd_proj_cover_at {k m N : nat} (P : rform Sg (k + m)%nat)
    (Y : Fin k -> term Sg N) (X : Fin m -> term Sg N)
    : rderiv T (rsubst P (fin_app k m Y X)) (rsubst (rexs (k + m) (rconv (rgraph P (ovar k m)))) X).
  Proof.
    refine (rd_cut _ _ _ _ (rd_exs_intro_at T (k + m) _ (fin_app k m Y X) X)).
    rewrite rconv_at, rgraph_at.
    refine (rd_and_intro T _ _ _ (rd_refl _) _).
    refine (transport (fun s => rderiv T _ (reqs s X)) (path_forall _ _ _)^ (rd_reqs_refl T X)).
    intro i; blk_simp.
  Defined. (* data: a derivation, which the next one uses *)

  Context {m k n : nat} {p : rform Sg m} {q : rform Sg k} {r : rform Sg n}
    {φ : rform Sg (n + m)%nat} {γ : rform Sg (n + k)%nat}.

  (** Butz's derivation: [p ⊢ ∃z̄ φ], then [φ ⊢ φ ∧ ∃ȳ γ ⊢ ∃ȳ (γ ∧ φ)],
      and [φ(x̄, z̄) ∧ γ(ȳ, z̄)] is the pullback at [(ȳ, x̄)]. *)
  Definition rd_pb_cover (fφ : RFunctional T p r φ) (cov : rderiv T r (rexs k (rconv γ)))
    : rderiv T p (rexs (k + m) (rconv (rgraph (rpb_form φ γ) (ovar k m)))).
  Proof.
    refine (rd_cut _ _ _ (rf_total T _ _ _ fφ) (rd_exs_elim T n _ _ _)).
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ (rd_cut _ _ _ (rf_dom T _ _ _ fφ) (rd_and_snd T _ _)) (rd_refl φ)) _).
    refine (rd_cut _ _ _ (rd_and_mono T (rd_subst _ _ (bvar n m) cov) (rd_refl φ)) _).
    rewrite rsubst_rexs.
    refine (rd_cut _ _ _ (rd_exs_frob T k _ _) (rd_exs_elim T k _ _ _)).
    pose (Y := bvar (Sg := Sg) k (n + m)).
    pose (Z := fun j => subst (bvar (Sg := Sg) n m j) (ovar k (n + m))).
    pose (X := fun i => subst (ovar (Sg := Sg) n m i) (ovar k (n + m))).
    refine (rd_cut _ _ _ _ (transport (rderiv T _) _ (rd_proj_cover_at (rpb_form φ γ) Y X))).
    2: { unfold rwk. symmetry. apply rsubst_rsubst_pw. intro; reflexivity. }
    refine (rd_cut _ _ _ _ (rd_rcomp_intro_at T φ (rconv γ) X Z Y)).
    refine (rd_and_intro T _ _ _ (transport (rderiv T _) _ (rd_and_snd T _ _))
              (transport (rderiv T _) _ (rd_and_fst T _ _))).
    all: apply rsubst_ext; blk_pw.
  Defined. (* data: a derivation, the cover of the projection *)

End Cover.

(** * 3. Stability in R(T) *)

Section Stable.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence}.

  (** The canonical projection, by Butz's Lemma 6.2 (ii) both ways. *)
  Theorem isregularepi_rt_pb1 {a b c : rt_ob (Sg := Sg)} (f : rfun T a c) (g : rfun T b c)
    (R : @IsRegularEpi (rt_cat T) b c (class_of _ g))
    : @IsRegularEpi (rt_cat T) _ a (rt_pb1 T f g).
  Proof.
    apply (snd (rt_regular_epi_iff T (rfun_pb1 T f g))).
    exact (Trunc_functor _ (rd_pb_cover T f.2) (fst (rt_regular_epi_iff T g) R)).
  Qed.

  (** Butz's Proposition 6.3, its second half: every pullback of a
      regular epi is one. *)
  Theorem rt_regular_epi_pullback_stable {a b c P : rt_ob (Sg := Sg)} (F : rt_hom T a c)
    (G : rt_hom T b c) (p1 : rt_hom T P a) (p2 : rt_hom T P b)
    (HP : @IsPullback (rt_cat T) a b c P F G p1 p2)
    : @IsRegularEpi (rt_cat T) b c G -> @IsRegularEpi (rt_cat T) P a p1.
  Proof.
    revert F G HP. srapply Quotient_ind_hprop. intro f. srapply Quotient_ind_hprop. intros g HP R.
    exact (isregularepi_pullback_compare HP (ispullback_rt_pb T f g) (isregularepi_rt_pb1 f g R)).
  Qed.

  (** So for any choice of pullbacks. *)
  Corollary rt_regular_epi_pullback_stable_pb (PB : Pullbacks (rt_cat T))
    : RegularEpiPullbackStable PB.
  Proof.
    intros l i j w e. exact (rt_regular_epi_pullback_stable w e _ _ (pb_ispullback (PB _ _ _ w e))).
  Qed.

End Stable.

(** * 4. Examples *)

Example rd_proj_cover_at_type `{Funext} {Sg : FolSig} (T : RegTheory Sg) {k m N : nat}
  (P : rform Sg (k + m)%nat) (Y : Fin k -> term Sg N) (X : Fin m -> term Sg N)
  : rderiv T (rsubst P (fin_app k m Y X)) (rsubst (rexs (k + m) (rconv (rgraph P (ovar k m)))) X)
  := rd_proj_cover_at T P Y X.

(** At [Ȳ, X̄ := ȳ, x̄] the premise is [P] itself. *)
Example rd_proj_cover_at_var `{Funext} {Sg : FolSig} (T : RegTheory Sg) {k m : nat}
  (P : rform Sg (k + m)%nat)
  : rsubst P (fin_app k m (bvar k m) (ovar k m)) = P := rsubst_join_var k P.

Example rd_pb_cover_type `{Funext} {Sg : FolSig} (T : RegTheory Sg) {m k n : nat}
  {p : rform Sg m} {r : rform Sg n} {φ : rform Sg (n + m)%nat} {γ : rform Sg (n + k)%nat}
  (fφ : RFunctional T p r φ) (cov : rderiv T r (rexs k (rconv γ)))
  : rderiv T p (rexs (k + m) (rconv (rgraph (rpb_form φ γ) (ovar k m))))
  := rd_pb_cover T fφ cov.

