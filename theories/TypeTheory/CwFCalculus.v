(** The calculus of categories with families, with one base type. Raw
    contexts, substitutions, types and terms are the operations of a
    category with families written as syntax, with explicit
    substitution: [1] and [Γ · A]; [γ ∘ δ], [id_Γ], [⟨⟩_Γ], [p_A] and
    [⟨γ, a⟩_A]; the base type [o] and [A[γ]]; [a[γ]] and [q_A]; the
    unit type [N₁] and its term [tt]; the identity type [I_A(a, b)]
    and [r(a)]; [Π(A, B)], [λ_A(b)] and its inverse [λ⁻¹_B(c)];
    [Σ(A, B)], [⟨a, b⟩_B], [fst_{A,B} c] and [snd_{A,B} c]. The
    annotations make every raw term determine its type from its
    subterms in a given context, as an interpretation that infers the
    type needs: without them [λ(b)] has no domain, and [fst c] no
    [Σ(A, B)] to project from, since [Π] and [Σ] need not be injective
    in a category with families.
    Derivability is given by four partial equivalence relations, one per
    form of equality judgment, defined together:
    [Γ = Γ' ⊢], [Γ ⊢ A = A'], [Δ ⊢ γ = γ' : Γ] and [Γ ⊢ a = a' : A].
    The basic judgments are their reflexive instances, [Γ ⊢] being
    [Γ = Γ ⊢], and so on. The rules are the per rules, the preservation
    of judgments along equal contexts and types, a congruence rule for
    each operator, the conversion rules, which are the equations of a
    category with families, and the rule for the base type. Then the
    rules of the unit type and of extensional identity types: [N₁] and
    [I_A(a, b)] formed in every context and stable under substitution;
    [tt] the only term of [N₁]; [r(a)] a term of [I_A(a, a)], and a term
    [c] of [I_A(a, b)] forcing [a = b] (reflection) and [c = r(a)].
    Then those of Π: [Π(A, B)] stable under substitution, with [B]
    substituted along the weakening [γ⁺]; [λ] a bijection from terms
    of [B] in [Γ · A] to terms of [Π(A, B)], with inverse [λ⁻¹], stable
    under substitution. Application is [λ⁻¹(c)[⟨id, a⟩]], as in
    [CwFPi]. Then those of Σ: [Σ(A, B)] stable under substitution as
    [Π(A, B)] is; pairing [⟨a, b⟩] of [a : A] and [b : B[⟨id, a⟩]], the
    projections [fst] and [snd], their β and η rules, and pairing stable
    under substitution.
    The judgments take a flag [u]; at [true] they have, besides, the
    rules of a Tarski universe: [U] formed in every context and stable
    under substitution, [El a] for a term [a] of [U], stable under
    substitution, and codes [N̂₁], [Π̂(a, b)] and [Σ̂(a, b)] in [U],
    stable under substitution, with [El N̂₁ = N₁],
    [El Π̂(a, b) = Π(El a, El b)] and [El Σ̂(a, b) = Σ(El a, El b)].
    Each universe rule has the premise [u = true], so at [false]
    ([CtxEq], [TyEq], [SubEq], [TmEq]) the calculus has no universe and
    every induction over it refutes those rules.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, section 5.1.2 (pages 31-34): the raw syntax (page 32),
    the per rules (page 32), the preservation, congruence and conversion
    rules (page 33), and the base type rule (page 34), each rule a
    constructor here. Section 5.3.3 (page 43), before the paper's
    Theorem 10, adds rules for the identity, unit, Σ and Π types
    without displaying them, referring to the authors' earlier paper; the rules here are written to give the
    structures of its Definitions 24, 25, 26 and 28 (pages 35-40) on the term
    model, with premises enough to derive each judgment's presuppositions.
    The universe rules follow Hofmann, "Syntax and semantics of
    dependent types" (1997), section 2.1.6, pages 12-13 (rules U-F,
    El-F, U-Π and U-Π-Ty, and their analogues for the unit type and Σ,
    which page 13 leaves to the reader), as
    [CwFUniverse], [CwFUniverseCodes] and [CwFUniverseSigma] give them
    semantically.

    Contents:
    1. Raw syntax
    2. The judgments

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.Bool.

(** * 1. Raw syntax *)

Inductive RCtx : Type0 :=
| rc_one : RCtx
| rc_ext : RCtx -> RTy -> RCtx
with RSub : Type0 :=
| rs_comp : RSub -> RSub -> RSub
| rs_id : RCtx -> RSub
| rs_bang : RCtx -> RSub
| rs_p : RTy -> RSub
| rs_pair : RSub -> RTm -> RTy -> RSub
with RTy : Type0 :=
| rt_base : RTy
| rt_sub : RTy -> RSub -> RTy
| rt_unit : RTy
| rt_eq : RTy -> RTm -> RTm -> RTy
| rt_pi : RTy -> RTy -> RTy
| rt_sig : RTy -> RTy -> RTy
| rt_univ : RTy
| rt_el : RTm -> RTy
with RTm : Type0 :=
| rm_sub : RTm -> RSub -> RTm
| rm_q : RTy -> RTm
| rm_tt : RTm
| rm_refl : RTm -> RTm
| rm_lam : RTy -> RTm -> RTm
| rm_unlam : RTy -> RTm -> RTm
| rm_pair : RTy -> RTm -> RTm -> RTm
| rm_fst : RTy -> RTy -> RTm -> RTm
| rm_snd : RTy -> RTy -> RTm -> RTm
| rm_cunit : RTm
| rm_cpi : RTm -> RTm -> RTm
| rm_csig : RTm -> RTm -> RTm.

(** [1 · o]. *)
Definition rc_one_base : RCtx := rc_ext rc_one rt_base.

(** [p_o ∘ ⟨p_o, q_o⟩_o]; [rs_comp γ δ] is [γ ∘ δ], [δ] first. *)
Example rs_p_pair_raw : RSub
  := rs_comp (rs_p rt_base) (rs_pair (rs_p rt_base) (rm_q rt_base) rt_base).

(** [γ⁺ = ⟨γ ∘ p_{A[γ]}, q_{A[γ]}⟩_A : Δ · A[γ] -> Γ · A], for [γ : Δ -> Γ]. *)
Definition rs_weak (γ : RSub) (A : RTy) : RSub
  := rs_pair (rs_comp γ (rs_p (rt_sub A γ))) (rm_q (rt_sub A γ)) A.

Example rs_weak_unfold (γ : RSub) (A : RTy)
  : rs_weak γ A = rs_pair (rs_comp γ (rs_p (rt_sub A γ))) (rm_q (rt_sub A γ)) A
  := idpath.

(** [⟨id_Γ, a⟩_A : Γ -> Γ · A]. *)
Definition rs_inst (Γ : RCtx) (a : RTm) (A : RTy) : RSub := rs_pair (rs_id Γ) a A.

Example rs_inst_unfold (Γ : RCtx) (a : RTm) (A : RTy) : rs_inst Γ a A = rs_pair (rs_id Γ) a A
  := idpath.

(** * 2. The judgments *)

(** [CtxEqU u Γ Γ'] is [Γ = Γ' ⊢], [TyEqU u Γ A A'] is [Γ ⊢ A = A'],
    [SubEqU u Δ γ γ' Γ] is [Δ ⊢ γ = γ' : Γ] and [TmEqU u Γ a a' A] is
    [Γ ⊢ a = a' : A]. The flag [u] admits the rules of the universe:
    each has the premise [u = true], so at [false] the calculus is the
    one without a universe. *)
Section Judgments.

Context {u : Bool}.

Inductive CtxEqU : RCtx -> RCtx -> Type0 :=
| ce_trans {Γ Γ' Γ''} : CtxEqU Γ Γ' -> CtxEqU Γ' Γ'' -> CtxEqU Γ Γ''
| ce_sym {Γ Γ'} : CtxEqU Γ Γ' -> CtxEqU Γ' Γ
| ce_one : CtxEqU rc_one rc_one
| ce_ext {Γ Γ' A A'} : CtxEqU Γ Γ' -> TyEqU Γ A A' -> CtxEqU (rc_ext Γ A) (rc_ext Γ' A')
with TyEqU : RCtx -> RTy -> RTy -> Type0 :=
| te_trans {Γ A A' A''} : TyEqU Γ A A' -> TyEqU Γ A' A'' -> TyEqU Γ A A''
| te_sym {Γ A A'} : TyEqU Γ A A' -> TyEqU Γ A' A
| te_pres {Γ Γ' A A'} : CtxEqU Γ Γ' -> TyEqU Γ A A' -> TyEqU Γ' A A'
| te_sub {Γ Δ A A' γ γ'} : TyEqU Γ A A' -> SubEqU Δ γ γ' Γ -> TyEqU Δ (rt_sub A γ) (rt_sub A' γ')
| te_comp {Γ Δ Θ A γ δ} : TyEqU Γ A A -> SubEqU Δ γ γ Γ -> SubEqU Θ δ δ Δ ->
    TyEqU Θ (rt_sub A (rs_comp γ δ)) (rt_sub (rt_sub A γ) δ)
| te_id {Γ A} : TyEqU Γ A A -> TyEqU Γ (rt_sub A (rs_id Γ)) A
| te_base : TyEqU rc_one rt_base rt_base
| te_unit {Γ} : CtxEqU Γ Γ -> TyEqU Γ rt_unit rt_unit
| te_unit_sub {Δ γ Γ} : SubEqU Δ γ γ Γ -> TyEqU Δ (rt_sub rt_unit γ) rt_unit
| te_eq {Γ A A' a a' b b'} : TyEqU Γ A A' -> TmEqU Γ a a' A -> TmEqU Γ b b' A ->
    TyEqU Γ (rt_eq A a b) (rt_eq A' a' b')
| te_eq_sub {Γ Δ A a b γ} : TyEqU Γ A A -> TmEqU Γ a a A -> TmEqU Γ b b A -> SubEqU Δ γ γ Γ ->
    TyEqU Δ (rt_sub (rt_eq A a b) γ) (rt_eq (rt_sub A γ) (rm_sub a γ) (rm_sub b γ))
| te_pi {Γ A A' B B'} : TyEqU Γ A A' -> TyEqU (rc_ext Γ A) B B' -> TyEqU Γ (rt_pi A B) (rt_pi A' B')
| te_pi_sub {Γ Δ A B γ} : TyEqU (rc_ext Γ A) B B -> SubEqU Δ γ γ Γ ->
    TyEqU Δ (rt_sub (rt_pi A B) γ) (rt_pi (rt_sub A γ) (rt_sub B (rs_weak γ A)))
| te_sig {Γ A A' B B'} : TyEqU Γ A A' -> TyEqU (rc_ext Γ A) B B' ->
    TyEqU Γ (rt_sig A B) (rt_sig A' B')
| te_sig_sub {Γ Δ A B γ} : TyEqU (rc_ext Γ A) B B -> SubEqU Δ γ γ Γ ->
    TyEqU Δ (rt_sub (rt_sig A B) γ) (rt_sig (rt_sub A γ) (rt_sub B (rs_weak γ A)))
| te_univ {Γ} : u = true -> CtxEqU Γ Γ -> TyEqU Γ rt_univ rt_univ
| te_univ_sub {Δ γ Γ} : u = true -> SubEqU Δ γ γ Γ -> TyEqU Δ (rt_sub rt_univ γ) rt_univ
| te_el {Γ a a'} : u = true -> CtxEqU Γ Γ -> TmEqU Γ a a' rt_univ -> TyEqU Γ (rt_el a) (rt_el a')
| te_el_sub {Γ Δ a γ} : u = true -> TmEqU Γ a a rt_univ -> SubEqU Δ γ γ Γ ->
    TyEqU Δ (rt_sub (rt_el a) γ) (rt_el (rm_sub a γ))
| te_el_cunit {Γ} : u = true -> CtxEqU Γ Γ -> TyEqU Γ (rt_el rm_cunit) rt_unit
| te_el_cpi {Γ a b} : u = true -> CtxEqU Γ Γ -> TmEqU Γ a a rt_univ ->
    TmEqU (rc_ext Γ (rt_el a)) b b rt_univ -> TyEqU Γ (rt_el (rm_cpi a b)) (rt_pi (rt_el a) (rt_el b))
| te_el_csig {Γ a b} : u = true -> CtxEqU Γ Γ -> TmEqU Γ a a rt_univ ->
    TmEqU (rc_ext Γ (rt_el a)) b b rt_univ ->
    TyEqU Γ (rt_el (rm_csig a b)) (rt_sig (rt_el a) (rt_el b))
with SubEqU : RCtx -> RSub -> RSub -> RCtx -> Type0 :=
| se_trans {Δ Γ γ γ' γ''} : SubEqU Δ γ γ' Γ -> SubEqU Δ γ' γ'' Γ -> SubEqU Δ γ γ'' Γ
| se_sym {Δ Γ γ γ'} : SubEqU Δ γ γ' Γ -> SubEqU Δ γ' γ Γ
| se_pres {Γ Γ' Δ Δ' γ γ'} : CtxEqU Γ Γ' -> CtxEqU Δ Δ' -> SubEqU Γ γ γ' Δ -> SubEqU Γ' γ γ' Δ'
| se_id {Γ Γ'} : CtxEqU Γ Γ' -> SubEqU Γ (rs_id Γ) (rs_id Γ') Γ
| se_bang {Γ Γ'} : CtxEqU Γ Γ' -> SubEqU Γ (rs_bang Γ) (rs_bang Γ') rc_one
| se_comp {Γ Δ Θ γ γ' δ δ'} : SubEqU Γ δ δ' Δ -> SubEqU Δ γ γ' Θ ->
    SubEqU Γ (rs_comp γ δ) (rs_comp γ' δ') Θ
| se_p {Γ A A'} : TyEqU Γ A A' -> SubEqU (rc_ext Γ A) (rs_p A) (rs_p A') Γ
| se_pair {Γ Δ A A' γ γ' a a'} : TyEqU Γ A A' -> SubEqU Δ γ γ' Γ -> TmEqU Δ a a' (rt_sub A γ) ->
    SubEqU Δ (rs_pair γ a A) (rs_pair γ' a' A') (rc_ext Γ A)
| se_assoc {Γ Δ Θ Ξ θ δ γ} : SubEqU Δ θ θ Θ -> SubEqU Γ δ δ Δ -> SubEqU Ξ γ γ Γ ->
    SubEqU Ξ (rs_comp (rs_comp θ δ) γ) (rs_comp θ (rs_comp δ γ)) Θ
| se_idl {Γ Δ γ} : SubEqU Γ γ γ Δ -> SubEqU Γ γ (rs_comp (rs_id Δ) γ) Δ
| se_idr {Γ Δ γ} : SubEqU Γ γ γ Δ -> SubEqU Γ γ (rs_comp γ (rs_id Γ)) Δ
| se_bang_eta {Γ γ} : SubEqU Γ γ γ rc_one -> SubEqU Γ γ (rs_bang Γ) rc_one
| se_p_pair {Γ Δ A γ a} : TyEqU Γ A A -> SubEqU Δ γ γ Γ -> TmEqU Δ a a (rt_sub A γ) ->
    SubEqU Δ (rs_comp (rs_p A) (rs_pair γ a A)) γ Γ
| se_pair_eta {Γ Δ A γ} : SubEqU Δ γ γ (rc_ext Γ A) ->
    SubEqU Δ γ (rs_pair (rs_comp (rs_p A) γ) (rm_sub (rm_q A) γ) A) (rc_ext Γ A)
with TmEqU : RCtx -> RTm -> RTm -> RTy -> Type0 :=
| me_trans {Γ A a a' a''} : TmEqU Γ a a' A -> TmEqU Γ a' a'' A -> TmEqU Γ a a'' A
| me_sym {Γ A a a'} : TmEqU Γ a a' A -> TmEqU Γ a' a A
| me_pres {Γ Γ' A A' a a'} : CtxEqU Γ Γ' -> TyEqU Γ A A' -> TmEqU Γ a a' A -> TmEqU Γ' a a' A'
| me_sub {Γ Δ A a a' γ γ'} : TmEqU Γ a a' A -> SubEqU Δ γ γ' Γ ->
    TmEqU Δ (rm_sub a γ) (rm_sub a' γ') (rt_sub A γ)
| me_q {Γ A A'} : TyEqU Γ A A' -> TmEqU (rc_ext Γ A) (rm_q A) (rm_q A') (rt_sub A (rs_p A))
| me_comp {Γ Δ Θ A a γ δ} : TmEqU Γ a a A -> SubEqU Δ γ γ Γ -> SubEqU Θ δ δ Δ ->
    TmEqU Θ (rm_sub a (rs_comp γ δ)) (rm_sub (rm_sub a γ) δ) (rt_sub (rt_sub A γ) δ)
| me_id {Γ A a} : TmEqU Γ a a A -> TmEqU Γ (rm_sub a (rs_id Γ)) a A
| me_q_pair {Γ Δ A γ a} : TyEqU Γ A A -> SubEqU Δ γ γ Γ -> TmEqU Δ a a (rt_sub A γ) ->
    TmEqU Δ (rm_sub (rm_q A) (rs_pair γ a A)) a (rt_sub A γ)
| me_tt {Γ} : CtxEqU Γ Γ -> TmEqU Γ rm_tt rm_tt rt_unit
| me_unit_eta {Γ a} : TmEqU Γ a a rt_unit -> TmEqU Γ a rm_tt rt_unit
| me_refl {Γ A a a'} : TmEqU Γ a a' A -> TmEqU Γ (rm_refl a) (rm_refl a') (rt_eq A a a)
| me_reflect {Γ A a b c} : TmEqU Γ a a A -> TmEqU Γ b b A -> TmEqU Γ c c (rt_eq A a b) ->
    TmEqU Γ a b A
| me_eq_uip {Γ A a b c} : TmEqU Γ c c (rt_eq A a b) -> TmEqU Γ c (rm_refl a) (rt_eq A a b)
| me_lam {Γ A A' B b b'} : TyEqU Γ A A' -> TmEqU (rc_ext Γ A) b b' B ->
    TmEqU Γ (rm_lam A b) (rm_lam A' b') (rt_pi A B)
| me_unlam {Γ A B B' c c'} : TyEqU (rc_ext Γ A) B B' -> TmEqU Γ c c' (rt_pi A B) ->
    TmEqU (rc_ext Γ A) (rm_unlam B c) (rm_unlam B' c') B
| me_pi_beta {Γ A B b} : TmEqU (rc_ext Γ A) b b B ->
    TmEqU (rc_ext Γ A) (rm_unlam B (rm_lam A b)) b B
| me_pi_eta {Γ A B c} : TmEqU Γ c c (rt_pi A B) ->
    TmEqU Γ (rm_lam A (rm_unlam B c)) c (rt_pi A B)
| me_lam_sub {Γ Δ A B b γ} : TyEqU Γ A A -> TmEqU (rc_ext Γ A) b b B -> SubEqU Δ γ γ Γ ->
    TmEqU Δ (rm_sub (rm_lam A b) γ) (rm_lam (rt_sub A γ) (rm_sub b (rs_weak γ A)))
      (rt_sub (rt_pi A B) γ)
| me_pair {Γ A B B' a a' b b'} : TyEqU (rc_ext Γ A) B B' -> TmEqU Γ a a' A ->
    TmEqU Γ b b' (rt_sub B (rs_inst Γ a A)) ->
    TmEqU Γ (rm_pair B a b) (rm_pair B' a' b') (rt_sig A B)
| me_fst {Γ A A' B B' c c'} : TyEqU Γ A A' -> TyEqU (rc_ext Γ A) B B' ->
    TmEqU Γ c c' (rt_sig A B) -> TmEqU Γ (rm_fst A B c) (rm_fst A' B' c') A
| me_snd {Γ A A' B B' c c'} : TyEqU Γ A A' -> TyEqU (rc_ext Γ A) B B' ->
    TmEqU Γ c c' (rt_sig A B) ->
    TmEqU Γ (rm_snd A B c) (rm_snd A' B' c') (rt_sub B (rs_inst Γ (rm_fst A B c) A))
| me_sig_fst_beta {Γ A B a b} : TyEqU (rc_ext Γ A) B B -> TmEqU Γ a a A ->
    TmEqU Γ b b (rt_sub B (rs_inst Γ a A)) -> TmEqU Γ (rm_fst A B (rm_pair B a b)) a A
| me_sig_snd_beta {Γ A B a b} : TyEqU (rc_ext Γ A) B B -> TmEqU Γ a a A ->
    TmEqU Γ b b (rt_sub B (rs_inst Γ a A)) ->
    TmEqU Γ (rm_snd A B (rm_pair B a b)) b (rt_sub B (rs_inst Γ a A))
| me_sig_eta {Γ A B c} : TyEqU (rc_ext Γ A) B B -> TmEqU Γ c c (rt_sig A B) ->
    TmEqU Γ (rm_pair B (rm_fst A B c) (rm_snd A B c)) c (rt_sig A B)
| me_pair_sub {Γ Δ A B a b γ} : TyEqU (rc_ext Γ A) B B -> TmEqU Γ a a A ->
    TmEqU Γ b b (rt_sub B (rs_inst Γ a A)) -> SubEqU Δ γ γ Γ ->
    TmEqU Δ (rm_sub (rm_pair B a b) γ)
      (rm_pair (rt_sub B (rs_weak γ A)) (rm_sub a γ) (rm_sub b γ)) (rt_sub (rt_sig A B) γ)
| me_cunit {Γ} : u = true -> CtxEqU Γ Γ -> TmEqU Γ rm_cunit rm_cunit rt_univ
| me_cunit_sub {Δ γ Γ} : u = true -> SubEqU Δ γ γ Γ ->
    TmEqU Δ (rm_sub rm_cunit γ) rm_cunit rt_univ
| me_cpi {Γ a a' b b'} : u = true -> TmEqU Γ a a' rt_univ ->
    TmEqU (rc_ext Γ (rt_el a)) b b' rt_univ -> TmEqU Γ (rm_cpi a b) (rm_cpi a' b') rt_univ
| me_cpi_sub {Γ Δ a b γ} : u = true -> TmEqU Γ a a rt_univ ->
    TmEqU (rc_ext Γ (rt_el a)) b b rt_univ -> SubEqU Δ γ γ Γ ->
    TmEqU Δ (rm_sub (rm_cpi a b) γ) (rm_cpi (rm_sub a γ) (rm_sub b (rs_weak γ (rt_el a)))) rt_univ
| me_csig {Γ a a' b b'} : u = true -> TmEqU Γ a a' rt_univ ->
    TmEqU (rc_ext Γ (rt_el a)) b b' rt_univ -> TmEqU Γ (rm_csig a b) (rm_csig a' b') rt_univ
| me_csig_sub {Γ Δ a b γ} : u = true -> TmEqU Γ a a rt_univ ->
    TmEqU (rc_ext Γ (rt_el a)) b b rt_univ -> SubEqU Δ γ γ Γ ->
    TmEqU Δ (rm_sub (rm_csig a b) γ) (rm_csig (rm_sub a γ) (rm_sub b (rs_weak γ (rt_el a))))
      rt_univ.

End Judgments.

Arguments CtxEqU u _ _ : clear implicits.
Arguments TyEqU u _ _ _ : clear implicits.
Arguments SubEqU u _ _ _ _ : clear implicits.
Arguments TmEqU u _ _ _ _ : clear implicits.

(** The calculus without a universe. *)
Notation CtxEq := (CtxEqU false).
Notation TyEq := (TyEqU false).
Notation SubEq := (SubEqU false).
Notation TmEq := (TmEqU false).



(** The basic judgments. *)
Definition CtxWfU (u : Bool) (Γ : RCtx) : Type0 := CtxEqU u Γ Γ.
Definition TyWfU (u : Bool) (Γ : RCtx) (A : RTy) : Type0 := TyEqU u Γ A A.
Definition SubWfU (u : Bool) (Δ : RCtx) (γ : RSub) (Γ : RCtx) : Type0 := SubEqU u Δ γ γ Γ.
Definition TmWfU (u : Bool) (Γ : RCtx) (a : RTm) (A : RTy) : Type0 := TmEqU u Γ a a A.

Notation CtxWf := (CtxWfU false).
Notation TyWf := (TyWfU false).
Notation SubWf := (SubWfU false).
Notation TmWf := (TmWfU false).

Example ctx_wf_one_base : CtxWf rc_one_base := ce_ext ce_one te_base.

Example rc_one_base_unfold : rc_one_base = rc_ext rc_one rt_base := idpath.

(** [1 · o ⊢ q_o : o[p_o]]. *)
Example tm_wf_q_base : TmWf rc_one_base (rm_q rt_base) (rt_sub rt_base (rs_p rt_base))
  := me_q te_base.

(** [1 · o ⊢ p_o ∘ ⟨p_o, q_o⟩_o = p_o : 1]. *)
Example sub_eq_p_pair_base
  : SubEq rc_one_base (rs_comp (rs_p rt_base) (rs_pair (rs_p rt_base) (rm_q rt_base) rt_base))
      (rs_p rt_base) rc_one
  := se_p_pair te_base (se_p te_base) (me_q te_base).

(** [1 ⊢ tt : N₁]. *)
Example tm_wf_tt_one : TmEq rc_one rm_tt rm_tt rt_unit := me_tt ce_one.

(** [1 ⊢ r(tt) : I_{N₁}(tt, tt)]. *)
Example tm_wf_refl_tt
  : TmEq rc_one (rm_refl rm_tt) (rm_refl rm_tt) (rt_eq rt_unit rm_tt rm_tt)
  := me_refl (me_tt ce_one).

(** [1 ⊢ λ_o(q_o) : Π(o, o[p_o])]. *)
Example tm_wf_lam_q
  : TmEq rc_one (rm_lam rt_base (rm_q rt_base)) (rm_lam rt_base (rm_q rt_base))
      (rt_pi rt_base (rt_sub rt_base (rs_p rt_base)))
  := me_lam te_base (me_q te_base).

(** [1 ⊢ El(N̂₁) = N₁], with the universe. *)
Example ty_eq_el_cunit_one : TyEqU true rc_one (rt_el rm_cunit) rt_unit
  := te_el_cunit idpath ce_one.

(** [1 ⊢ Π̂(N̂₁, N̂₁) : U]. *)
Example tm_wf_cpi_cunit
  : TmWfU true rc_one (rm_cpi rm_cunit rm_cunit) rt_univ
  := me_cpi idpath (me_cunit idpath ce_one)
       (me_cunit idpath (ce_ext ce_one (te_el idpath ce_one (me_cunit idpath ce_one)))).
