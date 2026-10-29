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

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, section 5.1.2 (pages 31-34): the raw syntax (page 32),
    the per rules (page 32), the preservation, congruence and conversion
    rules (page 33), and the base type rule (page 34), each rule a
    constructor here. The paper's Theorem 10 (page 43) adds rules for
    the unit and identity types without displaying them, referring to
    the authors' earlier paper; the rules here are written to give the
    structures of its Definitions 24, 25, 26 and 28 (pages 35-40) on the term
    model, with premises enough to derive each judgment's presuppositions.

    Contents:
    1. Raw syntax
    2. The judgments
    3. Reflexive instances

    Layer: TypeTheory.
    Dependencies: HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.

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
with RTm : Type0 :=
| rm_sub : RTm -> RSub -> RTm
| rm_q : RTy -> RTm
| rm_tt : RTm
| rm_refl : RTm -> RTm
| rm_lam : RTy -> RTm -> RTm
| rm_unlam : RTy -> RTm -> RTm
| rm_pair : RTy -> RTm -> RTm -> RTm
| rm_fst : RTy -> RTy -> RTm -> RTm
| rm_snd : RTy -> RTy -> RTm -> RTm.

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

(** [CtxEq Γ Γ'] is [Γ = Γ' ⊢], [TyEq Γ A A'] is [Γ ⊢ A = A'],
    [SubEq Δ γ γ' Γ] is [Δ ⊢ γ = γ' : Γ] and [TmEq Γ a a' A] is
    [Γ ⊢ a = a' : A]. *)
Inductive CtxEq : RCtx -> RCtx -> Type0 :=
| ce_trans {Γ Γ' Γ''} : CtxEq Γ Γ' -> CtxEq Γ' Γ'' -> CtxEq Γ Γ''
| ce_sym {Γ Γ'} : CtxEq Γ Γ' -> CtxEq Γ' Γ
| ce_one : CtxEq rc_one rc_one
| ce_ext {Γ Γ' A A'} : CtxEq Γ Γ' -> TyEq Γ A A' -> CtxEq (rc_ext Γ A) (rc_ext Γ' A')
with TyEq : RCtx -> RTy -> RTy -> Type0 :=
| te_trans {Γ A A' A''} : TyEq Γ A A' -> TyEq Γ A' A'' -> TyEq Γ A A''
| te_sym {Γ A A'} : TyEq Γ A A' -> TyEq Γ A' A
| te_pres {Γ Γ' A A'} : CtxEq Γ Γ' -> TyEq Γ A A' -> TyEq Γ' A A'
| te_sub {Γ Δ A A' γ γ'} : TyEq Γ A A' -> SubEq Δ γ γ' Γ -> TyEq Δ (rt_sub A γ) (rt_sub A' γ')
| te_comp {Γ Δ Θ A γ δ} : TyEq Γ A A -> SubEq Δ γ γ Γ -> SubEq Θ δ δ Δ ->
    TyEq Θ (rt_sub A (rs_comp γ δ)) (rt_sub (rt_sub A γ) δ)
| te_id {Γ A} : TyEq Γ A A -> TyEq Γ (rt_sub A (rs_id Γ)) A
| te_base : TyEq rc_one rt_base rt_base
| te_unit {Γ} : CtxEq Γ Γ -> TyEq Γ rt_unit rt_unit
| te_unit_sub {Δ γ Γ} : SubEq Δ γ γ Γ -> TyEq Δ (rt_sub rt_unit γ) rt_unit
| te_eq {Γ A A' a a' b b'} : TyEq Γ A A' -> TmEq Γ a a' A -> TmEq Γ b b' A ->
    TyEq Γ (rt_eq A a b) (rt_eq A' a' b')
| te_eq_sub {Γ Δ A a b γ} : TyEq Γ A A -> TmEq Γ a a A -> TmEq Γ b b A -> SubEq Δ γ γ Γ ->
    TyEq Δ (rt_sub (rt_eq A a b) γ) (rt_eq (rt_sub A γ) (rm_sub a γ) (rm_sub b γ))
| te_pi {Γ A A' B B'} : TyEq Γ A A' -> TyEq (rc_ext Γ A) B B' -> TyEq Γ (rt_pi A B) (rt_pi A' B')
| te_pi_sub {Γ Δ A B γ} : TyEq (rc_ext Γ A) B B -> SubEq Δ γ γ Γ ->
    TyEq Δ (rt_sub (rt_pi A B) γ) (rt_pi (rt_sub A γ) (rt_sub B (rs_weak γ A)))
| te_sig {Γ A A' B B'} : TyEq Γ A A' -> TyEq (rc_ext Γ A) B B' ->
    TyEq Γ (rt_sig A B) (rt_sig A' B')
| te_sig_sub {Γ Δ A B γ} : TyEq (rc_ext Γ A) B B -> SubEq Δ γ γ Γ ->
    TyEq Δ (rt_sub (rt_sig A B) γ) (rt_sig (rt_sub A γ) (rt_sub B (rs_weak γ A)))
with SubEq : RCtx -> RSub -> RSub -> RCtx -> Type0 :=
| se_trans {Δ Γ γ γ' γ''} : SubEq Δ γ γ' Γ -> SubEq Δ γ' γ'' Γ -> SubEq Δ γ γ'' Γ
| se_sym {Δ Γ γ γ'} : SubEq Δ γ γ' Γ -> SubEq Δ γ' γ Γ
| se_pres {Γ Γ' Δ Δ' γ γ'} : CtxEq Γ Γ' -> CtxEq Δ Δ' -> SubEq Γ γ γ' Δ -> SubEq Γ' γ γ' Δ'
| se_id {Γ Γ'} : CtxEq Γ Γ' -> SubEq Γ (rs_id Γ) (rs_id Γ') Γ
| se_bang {Γ Γ'} : CtxEq Γ Γ' -> SubEq Γ (rs_bang Γ) (rs_bang Γ') rc_one
| se_comp {Γ Δ Θ γ γ' δ δ'} : SubEq Γ δ δ' Δ -> SubEq Δ γ γ' Θ ->
    SubEq Γ (rs_comp γ δ) (rs_comp γ' δ') Θ
| se_p {Γ A A'} : TyEq Γ A A' -> SubEq (rc_ext Γ A) (rs_p A) (rs_p A') Γ
| se_pair {Γ Δ A A' γ γ' a a'} : TyEq Γ A A' -> SubEq Δ γ γ' Γ -> TmEq Δ a a' (rt_sub A γ) ->
    SubEq Δ (rs_pair γ a A) (rs_pair γ' a' A') (rc_ext Γ A)
| se_assoc {Γ Δ Θ Ξ θ δ γ} : SubEq Δ θ θ Θ -> SubEq Γ δ δ Δ -> SubEq Ξ γ γ Γ ->
    SubEq Ξ (rs_comp (rs_comp θ δ) γ) (rs_comp θ (rs_comp δ γ)) Θ
| se_idl {Γ Δ γ} : SubEq Γ γ γ Δ -> SubEq Γ γ (rs_comp (rs_id Δ) γ) Δ
| se_idr {Γ Δ γ} : SubEq Γ γ γ Δ -> SubEq Γ γ (rs_comp γ (rs_id Γ)) Δ
| se_bang_eta {Γ γ} : SubEq Γ γ γ rc_one -> SubEq Γ γ (rs_bang Γ) rc_one
| se_p_pair {Γ Δ A γ a} : TyEq Γ A A -> SubEq Δ γ γ Γ -> TmEq Δ a a (rt_sub A γ) ->
    SubEq Δ (rs_comp (rs_p A) (rs_pair γ a A)) γ Γ
| se_pair_eta {Γ Δ A γ} : SubEq Δ γ γ (rc_ext Γ A) ->
    SubEq Δ γ (rs_pair (rs_comp (rs_p A) γ) (rm_sub (rm_q A) γ) A) (rc_ext Γ A)
with TmEq : RCtx -> RTm -> RTm -> RTy -> Type0 :=
| me_trans {Γ A a a' a''} : TmEq Γ a a' A -> TmEq Γ a' a'' A -> TmEq Γ a a'' A
| me_sym {Γ A a a'} : TmEq Γ a a' A -> TmEq Γ a' a A
| me_pres {Γ Γ' A A' a a'} : CtxEq Γ Γ' -> TyEq Γ A A' -> TmEq Γ a a' A -> TmEq Γ' a a' A'
| me_sub {Γ Δ A a a' γ γ'} : TmEq Γ a a' A -> SubEq Δ γ γ' Γ ->
    TmEq Δ (rm_sub a γ) (rm_sub a' γ') (rt_sub A γ)
| me_q {Γ A A'} : TyEq Γ A A' -> TmEq (rc_ext Γ A) (rm_q A) (rm_q A') (rt_sub A (rs_p A))
| me_comp {Γ Δ Θ A a γ δ} : TmEq Γ a a A -> SubEq Δ γ γ Γ -> SubEq Θ δ δ Δ ->
    TmEq Θ (rm_sub a (rs_comp γ δ)) (rm_sub (rm_sub a γ) δ) (rt_sub (rt_sub A γ) δ)
| me_id {Γ A a} : TmEq Γ a a A -> TmEq Γ (rm_sub a (rs_id Γ)) a A
| me_q_pair {Γ Δ A γ a} : TyEq Γ A A -> SubEq Δ γ γ Γ -> TmEq Δ a a (rt_sub A γ) ->
    TmEq Δ (rm_sub (rm_q A) (rs_pair γ a A)) a (rt_sub A γ)
| me_tt {Γ} : CtxEq Γ Γ -> TmEq Γ rm_tt rm_tt rt_unit
| me_unit_eta {Γ a} : TmEq Γ a a rt_unit -> TmEq Γ a rm_tt rt_unit
| me_refl {Γ A a a'} : TmEq Γ a a' A -> TmEq Γ (rm_refl a) (rm_refl a') (rt_eq A a a)
| me_reflect {Γ A a b c} : TmEq Γ a a A -> TmEq Γ b b A -> TmEq Γ c c (rt_eq A a b) ->
    TmEq Γ a b A
| me_eq_uip {Γ A a b c} : TmEq Γ c c (rt_eq A a b) -> TmEq Γ c (rm_refl a) (rt_eq A a b)
| me_lam {Γ A A' B b b'} : TyEq Γ A A' -> TmEq (rc_ext Γ A) b b' B ->
    TmEq Γ (rm_lam A b) (rm_lam A' b') (rt_pi A B)
| me_unlam {Γ A B B' c c'} : TyEq (rc_ext Γ A) B B' -> TmEq Γ c c' (rt_pi A B) ->
    TmEq (rc_ext Γ A) (rm_unlam B c) (rm_unlam B' c') B
| me_pi_beta {Γ A B b} : TmEq (rc_ext Γ A) b b B ->
    TmEq (rc_ext Γ A) (rm_unlam B (rm_lam A b)) b B
| me_pi_eta {Γ A B c} : TmEq Γ c c (rt_pi A B) ->
    TmEq Γ (rm_lam A (rm_unlam B c)) c (rt_pi A B)
| me_lam_sub {Γ Δ A B b γ} : TyEq Γ A A -> TmEq (rc_ext Γ A) b b B -> SubEq Δ γ γ Γ ->
    TmEq Δ (rm_sub (rm_lam A b) γ) (rm_lam (rt_sub A γ) (rm_sub b (rs_weak γ A)))
      (rt_sub (rt_pi A B) γ)
| me_pair {Γ A B B' a a' b b'} : TyEq (rc_ext Γ A) B B' -> TmEq Γ a a' A ->
    TmEq Γ b b' (rt_sub B (rs_inst Γ a A)) ->
    TmEq Γ (rm_pair B a b) (rm_pair B' a' b') (rt_sig A B)
| me_fst {Γ A A' B B' c c'} : TyEq Γ A A' -> TyEq (rc_ext Γ A) B B' ->
    TmEq Γ c c' (rt_sig A B) -> TmEq Γ (rm_fst A B c) (rm_fst A' B' c') A
| me_snd {Γ A A' B B' c c'} : TyEq Γ A A' -> TyEq (rc_ext Γ A) B B' ->
    TmEq Γ c c' (rt_sig A B) ->
    TmEq Γ (rm_snd A B c) (rm_snd A' B' c') (rt_sub B (rs_inst Γ (rm_fst A B c) A))
| me_sig_fst_beta {Γ A B a b} : TyEq (rc_ext Γ A) B B -> TmEq Γ a a A ->
    TmEq Γ b b (rt_sub B (rs_inst Γ a A)) -> TmEq Γ (rm_fst A B (rm_pair B a b)) a A
| me_sig_snd_beta {Γ A B a b} : TyEq (rc_ext Γ A) B B -> TmEq Γ a a A ->
    TmEq Γ b b (rt_sub B (rs_inst Γ a A)) ->
    TmEq Γ (rm_snd A B (rm_pair B a b)) b (rt_sub B (rs_inst Γ a A))
| me_sig_eta {Γ A B c} : TyEq (rc_ext Γ A) B B -> TmEq Γ c c (rt_sig A B) ->
    TmEq Γ (rm_pair B (rm_fst A B c) (rm_snd A B c)) c (rt_sig A B)
| me_pair_sub {Γ Δ A B a b γ} : TyEq (rc_ext Γ A) B B -> TmEq Γ a a A ->
    TmEq Γ b b (rt_sub B (rs_inst Γ a A)) -> SubEq Δ γ γ Γ ->
    TmEq Δ (rm_sub (rm_pair B a b) γ)
      (rm_pair (rt_sub B (rs_weak γ A)) (rm_sub a γ) (rm_sub b γ)) (rt_sub (rt_sig A B) γ).

(** The basic judgments. *)
Definition CtxWf (Γ : RCtx) : Type0 := CtxEq Γ Γ.
Definition TyWf (Γ : RCtx) (A : RTy) : Type0 := TyEq Γ A A.
Definition SubWf (Δ : RCtx) (γ : RSub) (Γ : RCtx) : Type0 := SubEq Δ γ γ Γ.
Definition TmWf (Γ : RCtx) (a : RTm) (A : RTy) : Type0 := TmEq Γ a a A.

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

(** * 3. Reflexive instances *)

(** Each side of a derivable equality is well formed. *)
Definition ctx_eq_wf_l {Γ Γ' : RCtx} (h : CtxEq Γ Γ') : CtxWf Γ := ce_trans h (ce_sym h).
Definition ctx_eq_wf_r {Γ Γ' : RCtx} (h : CtxEq Γ Γ') : CtxWf Γ' := ce_trans (ce_sym h) h.
Definition ty_eq_wf_l {Γ A A'} (h : TyEq Γ A A') : TyWf Γ A := te_trans h (te_sym h).
Definition ty_eq_wf_r {Γ A A'} (h : TyEq Γ A A') : TyWf Γ A' := te_trans (te_sym h) h.
Definition sub_eq_wf_l {Δ γ γ' Γ} (h : SubEq Δ γ γ' Γ) : SubWf Δ γ Γ := se_trans h (se_sym h).
Definition sub_eq_wf_r {Δ γ γ' Γ} (h : SubEq Δ γ γ' Γ) : SubWf Δ γ' Γ := se_trans (se_sym h) h.
Definition tm_eq_wf_l {Γ a a' A} (h : TmEq Γ a a' A) : TmWf Γ a A := me_trans h (me_sym h).
Definition tm_eq_wf_r {Γ a a' A} (h : TmEq Γ a a' A) : TmWf Γ a' A := me_trans (me_sym h) h.

Example ctx_eq_wf_l_one : ctx_eq_wf_l ce_one = ce_trans ce_one (ce_sym ce_one) := idpath.

(** [Γ ⊢ A[id] = A[id]] from [Γ ⊢ A]. *)
Example ty_wf_sub_id {Γ : RCtx} {A : RTy} (h : TyWf Γ A) : TyWf Γ (rt_sub A (rs_id Γ))
  := ty_eq_wf_l (te_id h).
