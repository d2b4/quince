(** The partial interpretation of the raw syntax of [CwFCalculus] in a
    category with families [M] with a base type [o] in [1], a unit
    type, identity types, Π-types and Σ-types. Raw types, substitutions
    and terms are interpreted at a semantic context [t], a telescope of
    [CwFTelescope], by one recursion on raw syntax: a type as a partial
    type in [tobj t]; a substitution as a partial target telescope [u]
    with a morphism [tobj t -> tobj u]; a term as a partial type in
    [tobj t] with a term of it, its type inferred. The annotations of
    [id_Γ], [⟨⟩_Γ], [p_A] and [q_A] are not read, as the telescope
    supplies them: [p] and [q] are defined only at extended telescopes,
    and [o] only at the empty one. A value is defined where the types
    of its subterms are the ones its formation asks for: [⟨γ, a⟩_A]
    asks that [a] has type [A[γ]], [I_A(a, b)] that [a] and [b] have
    type [A], [λ⁻¹_B(c)] that [c] has type [Π(A, B)] for the last type
    [A] of the telescope, and so on. The universe [U], [El a] and the
    codes are read from a universe with codes of [CwFUniverseStr],
    given as a partial value [V]: defined where [V] is, and [El a],
    [Π̂(a, b)] and [Σ̂(a, b)] where [a] and [b] have type [U]. At [V]
    the value defined nowhere, the model has no universe; [int_ty] and
    the other old names are notations at it. Raw contexts are
    interpreted after, as telescopes, by recursion on [RCtx].

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), Theorem 3.35, as the section 17 map row cites it: a
    partial interpretation by recursion on raw syntax, defined where
    the types of the parts match. Its interpretation is of raw
    contexts in a category; this one is at telescopes, and infers the
    types of terms, which [CwFCalculus]'s annotations allow.

    Contents:
    1. Checking a term's type
    2. Types, substitutions and terms
    3. Contexts
    4. The universe

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, CwFUnit, CwFIdentity, CwFPi, CwFSigma,
    CwFUniverse, CwFUniverseCodes, CwFUniverseSigma, CwFUniverseStr,
    CwFCalculus, CwFTelescope; Categories Category, Functor, Elements;
    HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFUnit CwFIdentity CwFPi CwFSigma
  CwFUniverse CwFUniverseCodes CwFUniverseSigma CwFUniverseStr CwFCalculus CwFTelescope.

Section Interp.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M))
    (V : Partial (UnivCodesStr N1 P S)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** * 1. Checking a term's type *)

  (** A term together with its type. *)
  Definition TmOf (t : SCtx M) : Type := {A : Ty (sobj t) & Tm (sobj t; A)}.

  (** The term of [x] as a term of [A], defined where [x] has type [A]. *)
  Definition pcheck {t : SCtx M} (x : TmOf t) (A : Ty (sobj t)) : Partial (Tm (sobj t; A))
    := pbind (pguard (x.1 = A)) (fun e => pret (transport (fun B => Tm (sobj t; B)) e x.2)).

  Example pdef_pcheck {t : SCtx M} (A : Ty (sobj t)) (a : Tm (sobj t; A))
    : PDef (pcheck (A; a) A) a
    := pdef_pbind (pdef_pguard _ idpath) (pdef_pret a).

  (** The morphisms out of [tobj t], with their target telescopes. *)
  Definition SubOf (t : SCtx M) : Type := {u : SCtx M & hom (sobj t) (sobj u)}.

  (** * 2. Types, substitutions and terms *)

  Fixpoint int_ty_u (A : RTy) (t : SCtx M) {struct A} : Partial (Ty (sobj t))
    := match A with
       | rt_base => on_empty (M := M) (Y := fun t : SCtx M => Ty (sobj t)) ob t
       | rt_sub A γ =>
           pbind (int_sub_u γ t) (fun s => pbind (int_ty_u A s.1) (fun A' => pret (ty_subst Ty s.2 A')))
       | rt_unit => pret (unit_ty N1 (sobj t))
       | rt_eq A a b =>
           pbind (int_ty_u A t) (fun A' =>
           pbind (int_tm_u a t) (fun x => pbind (pcheck x A') (fun a' =>
           pbind (int_tm_u b t) (fun y => pbind (pcheck y A') (fun b' =>
           pret (id_ty I A' a' b'))))))
       | rt_pi A B =>
           pbind (int_ty_u A t) (fun A' => pbind (int_ty_u B (sext t A')) (fun B' => pret (pi_ty P A' B')))
       | rt_sig A B =>
           pbind (int_ty_u A t) (fun A' => pbind (int_ty_u B (sext t A')) (fun B' => pret (sig_ty S A' B')))
       | rt_univ => pbind V (fun U => pret (univ_ty (ucs_univ U) (sobj t)))
       | rt_el a =>
           pbind V (fun U => pbind (int_tm_u a t) (fun x =>
           pbind (pcheck x (univ_ty (ucs_univ U) (sobj t))) (fun a' => pret (univ_el (ucs_univ U) a'))))
       end
  with int_sub_u (γ : RSub) (t : SCtx M) {struct γ} : Partial (SubOf t)
    := match γ with
       | rs_comp γ δ =>
           pbind (int_sub_u δ t) (fun s => pbind (int_sub_u γ s.1) (fun s' => pret (s'.1; cat_comp s.2 s'.2)))
       | rs_id _ => pret (t; cat_id (sobj t))
       | rs_bang _ => pret (sempty M; cwf_bang M (sobj t))
       | rs_p _ => on_ext (M := M) (Y := SubOf) (fun t0 A0 => pret (t0; cwf_p M (sobj t0) A0)) t
       | rs_pair γ a A =>
           pbind (int_sub_u γ t) (fun s => pbind (int_ty_u A s.1) (fun A' =>
           pbind (int_tm_u a t) (fun x => pbind (pcheck x (ty_subst Ty s.2 A')) (fun a' =>
           pret (sext s.1 A'; cwf_pair M s.2 a')))))
       end
  with int_tm_u (a : RTm) (t : SCtx M) {struct a} : Partial (TmOf t)
    := match a with
       | rm_sub a γ =>
           pbind (int_sub_u γ t) (fun s => pbind (int_tm_u a s.1) (fun x =>
           pret (ty_subst Ty s.2 x.1; tm_subst Ty Tm s.2 x.2)))
       | rm_q _ =>
           on_ext (M := M) (Y := TmOf)
             (fun t0 A0 => pret (ty_subst Ty (cwf_p M (sobj t0) A0) A0; cwf_q M (sobj t0) A0)) t
       | rm_tt => pret (unit_ty N1 (sobj t); unit_tt N1 (sobj t))
       | rm_refl a => pbind (int_tm_u a t) (fun x => pret (id_ty I x.1 x.2 x.2; id_refl I x.2))
       | rm_lam A b =>
           pbind (int_ty_u A t) (fun A' => pbind (int_tm_u b (sext t A')) (fun y =>
           pret (pi_ty P A' y.1; pi_lam P y.2)))
       | rm_unlam B c =>
           on_ext (M := M) (Y := TmOf) (fun t0 A0 =>
             pbind (int_ty_u B (sext t0 A0)) (fun B' =>
             pbind (int_tm_u c t0) (fun x => pbind (pcheck x (pi_ty P A0 B')) (fun c' =>
             pret (B'; pi_unlam M P c'))))) t
       | rm_pair B a b =>
           pbind (int_tm_u a t) (fun x => pbind (int_ty_u B (sext t x.1)) (fun B' =>
           pbind (int_tm_u b t) (fun y => pbind (pcheck y (ty_subst Ty (cwf_inst M x.2) B')) (fun b' =>
           pret (sig_ty S x.1 B'; sig_pair S ((x.2; b') : sig_tm_pairs M x.1 B'))))))
       | rm_fst A B c =>
           pbind (int_ty_u A t) (fun A' => pbind (int_ty_u B (sext t A')) (fun B' =>
           pbind (int_tm_u c t) (fun x => pbind (pcheck x (sig_ty S A' B')) (fun c' =>
           pret (A'; sig_fst S c')))))
       | rm_snd A B c =>
           pbind (int_ty_u A t) (fun A' => pbind (int_ty_u B (sext t A')) (fun B' =>
           pbind (int_tm_u c t) (fun x => pbind (pcheck x (sig_ty S A' B')) (fun c' =>
           pret (ty_subst Ty (cwf_inst M (sig_fst S c')) B'; sig_snd S c')))))
       | rm_cunit =>
           pbind V (fun U => pret (univ_ty (ucs_univ U) (sobj t); univ_unit_code (ucs_unit U) (sobj t)))
       | rm_cpi a b =>
           pbind V (fun U => pbind (int_tm_u a t) (fun x =>
           pbind (pcheck x (univ_ty (ucs_univ U) (sobj t))) (fun a' =>
           pbind (int_tm_u b (sext t (univ_el (ucs_univ U) a'))) (fun y =>
           pbind (pcheck y (univ_ty (ucs_univ U) (sobj (sext t (univ_el (ucs_univ U) a'))))) (fun b' =>
           pret (univ_ty (ucs_univ U) (sobj t); univ_pi (ucs_pi U) a' b'))))))
       | rm_csig a b =>
           pbind V (fun U => pbind (int_tm_u a t) (fun x =>
           pbind (pcheck x (univ_ty (ucs_univ U) (sobj t))) (fun a' =>
           pbind (int_tm_u b (sext t (univ_el (ucs_univ U) a'))) (fun y =>
           pbind (pcheck y (univ_ty (ucs_univ U) (sobj (sext t (univ_el (ucs_univ U) a'))))) (fun b' =>
           pret (univ_ty (ucs_univ U) (sobj t); univ_sig (ucs_sigma U) a' b'))))))
       end.

  (** [o] at [1]. *)
  Example pdef_int_ty_base : PDef (int_ty_u rt_base (sempty M)) ob := pdef_pret ob.

  (** [N₁[⟨⟩]] at [1], defined: [N₁] substituted along the empty substitution. *)
  Example pdef_int_ty_unit_bang (t : SCtx M)
    : PDef (int_ty_u (rt_sub rt_unit (rs_bang rc_one)) t)
        (ty_subst Ty (cwf_bang M (sobj t)) (unit_ty N1 (sobj (sempty M))))
    := pdef_pbind (pdef_pret _) (pdef_pbind (pdef_pret _) (pdef_pret _)).

  (** [q_o] at [1 · o], of type [o[p_o]]. *)
  Example pdef_int_tm_q_base
    : PDef (int_tm_u (rm_q rt_base) (sext (sempty M) ob))
        (ty_subst Ty (cwf_p M (cwf_empty M) ob) ob; cwf_q M (cwf_empty M) ob)
    := pdef_pret _.

  (** [λ_o(q_o)] at [1], the abstraction of [q_o]. *)
  Example pdef_int_tm_lam_q
    : PDef (int_tm_u (rm_lam rt_base (rm_q rt_base)) (sempty M))
        (pi_ty P ob (ty_subst Ty (cwf_p M (cwf_empty M) ob) ob); pi_lam P (cwf_q M (cwf_empty M) ob))
    := pdef_pbind pdef_int_ty_base (pdef_pbind (pdef_pret _) (pdef_pret _)).

  (** [p_o] at [1 · o], with target [1]. *)
  Example pdef_int_sub_p_base
    : PDef (int_sub_u (rs_p rt_base) (sext (sempty M) ob))
        ((sempty M; cwf_p M (cwf_empty M) ob) : SubOf (sext (sempty M) ob))
    := pdef_pret _.

  (** [⟨⟩ ∘ id] at [t], the empty substitution after the identity. *)
  Example pdef_int_sub_bang_id (t : SCtx M)
    : PDef (int_sub_u (rs_comp (rs_bang rc_one) (rs_id rc_one)) t)
        ((sempty M; cat_comp (cat_id (sobj t)) (cwf_bang M (sobj t))) : SubOf t)
    := ((tt; (tt; tt)); idpath).

  (** [q] is not defined at [1]. *)
  Example int_tm_q_sempty_dom (A : RTy) : pdom (int_tm_u (rm_q A) (sempty M)) = Empty := idpath.

  (** [o] is not defined at an extended telescope. *)
  Example int_ty_base_sext_dom (t : SCtx M) (A : Ty (sobj t))
    : pdom (int_ty_u rt_base (sext t A)) = Empty
    := idpath.

  (** * 3. Contexts *)

  Fixpoint int_ctx_u (Γ : RCtx) : Partial (SCtx M)
    := match Γ with
       | rc_one => pret (sempty M)
       | rc_ext Γ A => pbind (int_ctx_u Γ) (fun t => pbind (int_ty_u A t) (fun A' => pret (sext t A')))
       end.

  (** [1 · o] is [1] extended by [o]. *)
  Example pdef_int_ctx_one_base : PDef (int_ctx_u rc_one_base) (sext (sempty M) ob)
    := pdef_pbind (pdef_pret (sempty M))
         (pdef_pbind pdef_int_ty_base (pdef_pret (sext (sempty M) ob))).

End Interp.

(** The interpretation in a model with no universe. *)
Notation int_ty M N1 I P S ob := (int_ty_u M N1 I P S ob pnone).
Notation int_sub M N1 I P S ob := (int_sub_u M N1 I P S ob pnone).
Notation int_tm M N1 I P S ob := (int_tm_u M N1 I P S ob pnone).
Notation int_ctx M N1 I P S ob := (int_ctx_u M N1 I P S ob pnone).

(** * 4. The universe *)

Section InterpUniv.

  Context `{Funext} {C : PreCategory} (M : CwF C) (N1 : UnitStr M) (I : IdStr M)
    (P : PiStr M) (S : SigmaStr M) (ob : cwf_ty M (cwf_empty M)) (U : UnivCodesStr N1 P S).

  (** [U] at [t], in a model with the universe [U]. *)
  Example pdef_int_ty_univ (t : SCtx M)
    : PDef (int_ty_u M N1 I P S ob (pret U) rt_univ t) (univ_ty (ucs_univ U) (sobj t))
    := ((tt; tt); idpath).

  (** [El N̂₁] at [t], the decoding of the code of the unit type. *)
  Example pdef_int_ty_el_cunit (t : SCtx M)
    : PDef (int_ty_u M N1 I P S ob (pret U) (rt_el rm_cunit) t)
        (univ_el (ucs_univ U) (univ_unit_code (ucs_unit U) (sobj t)))
    := ((tt; ((tt; tt); ((idpath; tt); tt))); idpath).

  (** [U] is undefined in a model with no universe. *)
  Example int_ty_univ_none (t : SCtx M) : pdom (int_ty M N1 I P S ob rt_univ t) -> Empty
    := fun d => d.1.

End InterpUniv.
