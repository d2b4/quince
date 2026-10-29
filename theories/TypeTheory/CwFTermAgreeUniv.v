(** Agreement at members for the universe and its codes, in the term
    model at [true]. With [CwFTermAgree]'s predicates for two strict
    morphisms [G1 G2] from [term_cwf_u true] that preserve its universe
    [term_univ_str]: [U] agrees in every context, [El a] where the code
    [a] does, the code of the unit type everywhere, and the codes
    [Π̂(a, b)] and [Σ̂(a, b)] where [a] and [b] do, when the morphisms
    also preserve the codes. The classes come from [pin_tuniv],
    [pin_tel], [pin_tcpi] and [pin_tcsig]; the agreement from
    [CwFMorAgreeUniv] and [CwFMorAgreeUnivCodes]. [AgreeUnivAt G1 G2],
    at either flag, collects these closure properties, as the
    hypothesis of [CwFTermUnique] for the universe rules; at [false] it
    is never used, and at [true] [agree_univ_at] gives it.

    Original, toward the uniqueness half of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 10 (page 43), with
    the universe of Hofmann, "Syntax and semantics of dependent types"
    (1997), section 2.1.6, which that theorem does not cover.

    Contents:
    1. Closure under the universe
    2. The universe and El
    3. The codes
    4. The closure at true

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFUnit, CwFPi, CwFSigma,
    CwFUniverse, CwFUniverseCodes, CwFUniverseSigma, CwFMorphism,
    CwFMorUniv, CwFMorUnivCodes, CwFCalculus, CwFCalculusBoundary,
    CwFTermClasses, CwFTermCategory, CwFTermTypes, CwFTermTerms,
    CwFTermModel, CwFTermUnitId, CwFTermLam, CwFTermProj, CwFTermUniv,
    CwFTermUnivCodes, CwFMorAgree, CwFMorAgreeUniv,
    CwFMorAgreeUnivCodes, CwFTermAgree;
    Categories Category, Functor; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFUnit CwFPi CwFSigma CwFUniverse
  CwFUniverseCodes CwFUniverseSigma CwFMorphism CwFMorUniv CwFMorUnivCodes CwFCalculus
  CwFCalculusBoundary CwFTermClasses CwFTermCategory CwFTermTypes CwFTermTerms CwFTermModel
  CwFTermUnitId CwFTermLam CwFTermProj CwFTermUniv CwFTermUnivCodes CwFMorAgree CwFMorAgreeUniv
  CwFMorAgreeUnivCodes CwFTermAgree.

(** * 1. Closure under the universe *)

Section Closure.

  Context {u : Bool} `{Univalence} {C : PreCategory} {M : CwF C}
    (G1 G2 : CwFMor (term_cwf_u u) M).

  Local Notation AgreeTyAt := (AgreeTyAt G1 G2).
  Local Notation AgreeTmAt := (AgreeTmAt G1 G2).

  (** Agreement at members is closed under [U], [El] and the codes. *)
  Record AgreeUnivAt : Type := {
    agu_univ : forall Γ : RCtx, AgreeTyAt Γ rt_univ ;
    agu_el : forall (Γ : RCtx) (a : RTm), TmWfU u Γ a rt_univ -> AgreeTmAt Γ a rt_univ
      -> AgreeTyAt Γ (rt_el a) ;
    agu_cunit : forall Γ : RCtx, AgreeTmAt Γ rm_cunit rt_univ ;
    agu_cpi : forall (Γ : RCtx) (a b : RTm), TmWfU u Γ a rt_univ
      -> TmWfU u (rc_ext Γ (rt_el a)) b rt_univ -> AgreeTmAt Γ a rt_univ
      -> AgreeTmAt (rc_ext Γ (rt_el a)) b rt_univ -> AgreeTmAt Γ (rm_cpi a b) rt_univ ;
    agu_csig : forall (Γ : RCtx) (a b : RTm), TmWfU u Γ a rt_univ
      -> TmWfU u (rc_ext Γ (rt_el a)) b rt_univ -> AgreeTmAt Γ a rt_univ
      -> AgreeTmAt (rc_ext Γ (rt_el a)) b rt_univ -> AgreeTmAt Γ (rm_csig a b) rt_univ }.

End Closure.

Arguments agu_univ {u H C M G1 G2} a0 Γ.
Arguments agu_el {u H C M G1 G2} a0 {Γ a} _ _.
Arguments agu_cunit {u H C M G1 G2} a0 Γ.
Arguments agu_cpi {u H C M G1 G2} a0 {Γ a b} _ _ _ _.
Arguments agu_csig {u H C M G1 G2} a0 {Γ a b} _ _ _ _.


(** At [false] no rule asks for it. *)
Definition agree_univ_at_false `{Univalence} {C : PreCategory} {M : CwF C}
  (G1 G2 : CwFMor (term_cwf_u false) M)
  : false = true -> AgreeUnivAt G1 G2
  := fun e => match false_ne_true e with end.

Section AgreeUniv.

  Context `{Univalence} {C : PreCategory} {M : CwF C} `{IsHSet (cat_ob C)}
    (G1 G2 : CwFMor (term_cwf_u true) M) {V : UnivStr M}
    (hv1 : PreservesUniv G1 term_univ_str V) (hv2 : PreservesUniv G2 term_univ_str V).

  Local Notation AgreeTyAt := (AgreeTyAt G1 G2).
  Local Notation AgreeTmAt := (AgreeTmAt G1 G2).

  (** * 2. The universe and El *)

  (** [U], in any context. *)
  Lemma agree_ty_at_univ (Γ : RCtx) : AgreeTyAt Γ rt_univ.
  Proof.
    intros X T m mT. destruct (pin_path _ (pin_tuniv X) mT).
    exact (agree_univ_ty G1 G2 hv1 hv2 X).
  Qed.

  (** [El a], for [Γ ⊢ a : U]. *)
  Lemma agree_ty_at_el {Γ : RCtx} {a : RTm} (da : TmWfU true Γ a rt_univ)
    (ha : AgreeTmAt Γ a rt_univ)
    : AgreeTyAt Γ (rt_el a).
  Proof.
    intros X T m mT. pose (ma := pin_ttm_cl m (pin_tuniv X) da).
    destruct (pin_path _ (pin_tel ma) mT).
    exact (agree_univ_el G1 G2 hv1 hv2 (ha _ _ _ m (pin_tuniv X) ma)).
  Qed.

  (** * 3. The codes *)

  (** The code of the unit type, in any context. *)
  Lemma agree_tm_at_cunit {NU : UnitStr M} {c : UnivUnit V NU}
    (hu1 : PreservesUnivUnit G1 hv1 term_univ_unit c)
    (hu2 : PreservesUnivUnit G2 hv2 term_univ_unit c) (Γ : RCtx)
    : AgreeTmAt Γ rm_cunit rt_univ.
  Proof.
    intros X T t m mT mt. destruct (pin_path _ (pin_tuniv X) mT).
    destruct (pin_path _ (pin_pcl _ _ : PIn (tcunit X) rm_cunit) mt).
    exact (agree_univ_unit G1 G2 hv1 hv2 hu1 hu2 X).
  Qed.

  (** [El] of the unit code, in the empty context. *)
  Example agree_ty_at_el_cunit {NU : UnitStr M} {c : UnivUnit V NU}
    (hu1 : PreservesUnivUnit G1 hv1 term_univ_unit c)
    (hu2 : PreservesUnivUnit G2 hv2 term_univ_unit c)
    : AgreeTyAt rc_one (rt_el rm_cunit)
    := agree_ty_at_el (me_cunit idpath ce_one) (agree_tm_at_cunit hu1 hu2 rc_one).

  (** [Π̂(a, b)], for [Γ ⊢ a : U] and [Γ · El a ⊢ b : U]. *)
  Lemma agree_tm_at_cpi {P : PiStr M} {W : UnivPi V P}
    (hp1 : PreservesUnivPi G1 hv1 term_univ_pi W) (hp2 : PreservesUnivPi G2 hv2 term_univ_pi W)
    {Γ : RCtx} {a b : RTm} (da : TmWfU true Γ a rt_univ)
    (db : TmWfU true (rc_ext Γ (rt_el a)) b rt_univ) (ha : AgreeTmAt Γ a rt_univ)
    (hb : AgreeTmAt (rc_ext Γ (rt_el a)) b rt_univ)
    : AgreeTmAt Γ (rm_cpi a b) rt_univ.
  Proof.
    intros X T t m mT mt. pose (ma := pin_ttm_cl m (pin_tuniv X) da).
    pose (m' := cin_text m (pin_tel ma)). pose (mb := pin_ttm_cl m' (pin_tuniv _) db).
    destruct (pin_path _ (pin_tuniv X) mT), (pin_path _ (pin_tcpi ma mb) mt).
    exact (agree_univ_pi G1 G2 hv1 hv2 hp1 hp2 (ha _ _ _ m (pin_tuniv X) ma)
             (hb _ _ _ m' (pin_tuniv _) mb)).
  Qed.

  (** [Σ̂(a, b)], for [Γ ⊢ a : U] and [Γ · El a ⊢ b : U]. *)
  Lemma agree_tm_at_csig {S : SigmaStr M} {Y : UnivSigma V S}
    (hs1 : PreservesUnivSigma G1 hv1 term_univ_sigma Y)
    (hs2 : PreservesUnivSigma G2 hv2 term_univ_sigma Y)
    {Γ : RCtx} {a b : RTm} (da : TmWfU true Γ a rt_univ)
    (db : TmWfU true (rc_ext Γ (rt_el a)) b rt_univ) (ha : AgreeTmAt Γ a rt_univ)
    (hb : AgreeTmAt (rc_ext Γ (rt_el a)) b rt_univ)
    : AgreeTmAt Γ (rm_csig a b) rt_univ.
  Proof.
    intros X T t m mT mt. pose (ma := pin_ttm_cl m (pin_tuniv X) da).
    pose (m' := cin_text m (pin_tel ma)). pose (mb := pin_ttm_cl m' (pin_tuniv _) db).
    destruct (pin_path _ (pin_tuniv X) mT), (pin_path _ (pin_tcsig ma mb) mt).
    exact (agree_univ_sig G1 G2 hv1 hv2 hs1 hs2 (ha _ _ _ m (pin_tuniv X) ma)
             (hb _ _ _ m' (pin_tuniv _) mb)).
  Qed.

  (** * 4. The closure at true *)

  Definition agree_univ_at {NU : UnitStr M} {c : UnivUnit V NU} {P : PiStr M}
    {W : UnivPi V P} {S : SigmaStr M} {Y : UnivSigma V S}
    (hu1 : PreservesUnivUnit G1 hv1 term_univ_unit c)
    (hu2 : PreservesUnivUnit G2 hv2 term_univ_unit c)
    (hp1 : PreservesUnivPi G1 hv1 term_univ_pi W) (hp2 : PreservesUnivPi G2 hv2 term_univ_pi W)
    (hs1 : PreservesUnivSigma G1 hv1 term_univ_sigma Y)
    (hs2 : PreservesUnivSigma G2 hv2 term_univ_sigma Y)
    : AgreeUnivAt G1 G2
    := {| agu_univ := agree_ty_at_univ;
          agu_el := fun Γ a da ha => agree_ty_at_el da ha;
          agu_cunit := agree_tm_at_cunit hu1 hu2;
          agu_cpi := fun Γ a b da db ha hb => agree_tm_at_cpi hp1 hp2 da db ha hb;
          agu_csig := fun Γ a b da db ha hb => agree_tm_at_csig hs1 hs2 da db ha hb |}.

End AgreeUniv.
