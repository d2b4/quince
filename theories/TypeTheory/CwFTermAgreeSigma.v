(** Agreement at members for Σ-types. With [CwFTermAgree]'s predicates
    for two strict morphisms [G1 G2] from the term model that preserve
    its Σ-structure: [Σ(A, B)] agrees where [A] and [B] do, the pair
    [⟨a, b⟩_B] where [A], [B], [a] and [b] do, and [fst_{A,B} c] and
    [snd_{A,B} c] where [A], [B] and [c] do. The classes come from
    [pin_tsig], [pin_tsig_pair], [pin_tsig_fst] and [pin_tsig_snd], the
    type [B[⟨id, a⟩]] from [pin_tinst]; the agreement from
    [CwFMorAgreeSigma].

    Original, toward the uniqueness half of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 10 (page 43).

    Contents:
    1. Σ-types and pairs
    2. Projections

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFMorphism, CwFWeaken, CwFSigma,
    CwFMorSigma, CwFCalculus, CwFCalculusBoundary, CwFTermClasses,
    CwFTermCategory, CwFTermTypes, CwFTermTerms, CwFTermModel,
    CwFTermSigma, CwFTermProj, CwFMorAgree, CwFMorAgreeSigma,
    CwFTermAgree; Categories Category, Functor; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFMorphism CwFWeaken CwFSigma
  CwFMorSigma CwFCalculus CwFCalculusBoundary CwFTermClasses CwFTermCategory CwFTermTypes
  CwFTermTerms CwFTermModel CwFTermSigma CwFTermProj CwFMorAgree CwFMorAgreeSigma CwFTermAgree.

Section AgreeSigma.

  Context {u : Bool} `{Univalence} {C : PreCategory} {M : CwF C} `{IsHSet (cat_ob C)}
    (G1 G2 : CwFMor (term_cwf_u u) M) {S : SigmaStr M} (h1 : PreservesSigma G1 (term_sigma_str_u u) S)
    (h2 : PreservesSigma G2 (term_sigma_str_u u) S).

  Local Notation AgreeTyAt := (AgreeTyAt G1 G2).
  Local Notation AgreeTmAt := (AgreeTmAt G1 G2).

  (** * 1. Σ-types and pairs *)

  (** [Σ(A, B)], for [Γ · A ⊢ B]. *)
  Lemma agree_ty_at_sig {Γ : RCtx} {A B : RTy} (dB : TyWfU u (rc_ext Γ A) B)
    (hA : AgreeTyAt Γ A) (hB : AgreeTyAt (rc_ext Γ A) B)
    : AgreeTyAt Γ (rt_sig A B).
  Proof.
    intros X T m mT. pose (mA := pin_tty_cl m (ctx_ext_wf_ty (ty_eq_ctx dB))).
    pose (m' := cin_text m mA). pose (mB := pin_tty_cl m' dB).
    destruct (pin_path _ (pin_tsig mA mB) mT).
    exact (agree_sig_ty G1 G2 h1 h2 (hA _ _ m mA) (hB _ _ m' mB)).
  Qed.

  (** [⟨a, b⟩_B], for [Γ · A ⊢ B], [Γ ⊢ a : A] and [Γ ⊢ b : B[⟨id, a⟩]]. *)
  Lemma agree_tm_at_pair {Γ : RCtx} {A B : RTy} {a b : RTm} (dB : TyWfU u (rc_ext Γ A) B)
    (da : TmWfU u Γ a A) (db : TmWfU u Γ b (rt_sub B (rs_inst Γ a A))) (hA : AgreeTyAt Γ A)
    (hB : AgreeTyAt (rc_ext Γ A) B) (ha : AgreeTmAt Γ a A)
    (hb : AgreeTmAt Γ b (rt_sub B (rs_inst Γ a A)))
    : AgreeTmAt Γ (rm_pair B a b) (rt_sig A B).
  Proof.
    intros X T t m mT mt. pose (mA := pin_tty_cl m (ctx_ext_wf_ty (ty_eq_ctx dB))).
    pose (m' := cin_text m mA). pose (mB := pin_tty_cl m' dB).
    pose (ma := pin_ttm_cl m mA da).
    pose (mBa := pin_tty_sub mB (pin_tinst m mA ma)). pose (mb := pin_ttm_cl m mBa db).
    pose (x := (ttm_cl m mA da; ttm_cl m mBa db) : sig_tm_pairs (term_cwf_u u) _ _).
    destruct (pin_path _ (pin_tsig mA mB) mT).
    destruct (pin_path _ (pin_tsig_pair (x := x) mB ma mb) mt).
    exact (agree_pair G1 G2 h1 h2 (x := x) (hA _ _ m mA) (hB _ _ m' mB) (ha _ _ _ m mA ma)
             (hb _ _ _ m mBa mb)).
  Qed.

  (** * 2. Projections *)

  (** [fst_{A,B} c] and [snd_{A,B} c], for [Γ · A ⊢ B] and
      [Γ ⊢ c : Σ(A, B)]. *)
  Lemma agree_tm_at_fst {Γ : RCtx} {A B : RTy} {c : RTm} (dB : TyWfU u (rc_ext Γ A) B)
    (dc : TmWfU u Γ c (rt_sig A B)) (hA : AgreeTyAt Γ A) (hB : AgreeTyAt (rc_ext Γ A) B)
    (hc : AgreeTmAt Γ c (rt_sig A B))
    : AgreeTmAt Γ (rm_fst A B c) A.
  Proof.
    intros X T t m mT mt. pose (mA := pin_tty_cl m (ctx_ext_wf_ty (ty_eq_ctx dB))).
    pose (m' := cin_text m mA). pose (mB := pin_tty_cl m' dB).
    pose (mS := pin_tsig mA mB). pose (mc := pin_ttm_cl m mS dc).
    destruct (pin_path _ mA mT), (pin_path _ (pin_tsig_fst mA mB mc) mt).
    exact (fst (agree_unpair G1 G2 h1 h2 (hA _ _ m mA) (hB _ _ m' mB) (hc _ _ _ m mS mc))).
  Qed.

  Lemma agree_tm_at_snd {Γ : RCtx} {A B : RTy} {c : RTm} (dB : TyWfU u (rc_ext Γ A) B)
    (dc : TmWfU u Γ c (rt_sig A B)) (hA : AgreeTyAt Γ A) (hB : AgreeTyAt (rc_ext Γ A) B)
    (hc : AgreeTmAt Γ c (rt_sig A B))
    : AgreeTmAt Γ (rm_snd A B c) (rt_sub B (rs_inst Γ (rm_fst A B c) A)).
  Proof.
    intros X T t m mT mt. pose (mA := pin_tty_cl m (ctx_ext_wf_ty (ty_eq_ctx dB))).
    pose (m' := cin_text m mA). pose (mB := pin_tty_cl m' dB).
    pose (mS := pin_tsig mA mB). pose (mc := pin_ttm_cl m mS dc).
    destruct (pin_path _ (pin_tty_sub mB (pin_tinst m mA (pin_tsig_fst mA mB mc))) mT).
    destruct (pin_path _ (pin_tsig_snd mA mB mc) mt).
    exact (snd (agree_unpair G1 G2 h1 h2 (hA _ _ m mA) (hB _ _ m' mB) (hc _ _ _ m mS mc))).
  Qed.

End AgreeSigma.
