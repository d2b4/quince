(** Π-types in the presheaf model of dependent type theory: the
    Π-structure. Abstraction is stable under substitution: [λ(b)[s]],
    moved along [Π(A, B)[s] = Π(A[s], B[s⁺])], is [λ(b[s⁺])], because
    both are at [δ] the restriction of [b] along the Yoneda image of
    [s δ]. With the type former, its substitution law and the
    equivalence of abstraction, the presheaf model has a Π-structure.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, section 4.2 (page 46): the
    presheaf model has Π-types.

    Contents:
    1. Stability under substitution
    2. The Π-structure

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, CwFPi, PresheafTypes, PresheafTerms,
    PresheafCwF, PresheafLift, PresheafPiData, PresheafPi,
    PresheafPiSubst, PresheafPiLam; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF CwFWeaken CwFPi PresheafTypes PresheafTerms
  PresheafCwF PresheafLift PresheafPiData PresheafPi PresheafPiSubst PresheafPiLam.

Section PresheafPiStr.

  Context `{Funext} (U : HSet) (El : U -> HSet) (K : PreCategory)
    (pshpic : forall I : K, PiData U El K (yoneda_obj K I) -> U)
    (El_pshpic : forall (I : K) (W : PiData U El K (yoneda_obj K I)),
        El (pshpic I W) <~> PiTm U El K W).

  Local Notation PSh := (presheaf_precategory K).
  Local Notation M := (psh_cwf U El K).
  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation ext_el := (psh_ext_el U El K).
  Local Notation PiTm := (PiTm U El K).
  Local Notation PiTy := (psh_pi_ty U El K pshpic El_pshpic).
  Local Notation restr := (psh_pi_restr U El K).
  Local Notation yel := (psh_yel K).

  (** * 1. Stability under substitution *)

  Lemma psh_pi_lam_subst {Γ Δ : PSh} (s : hom Δ Γ) (A : Ty Γ) (B : Ty (cwf_ext M Γ A))
    (t : Tm (cwf_ext M Γ A; B))
    : transport (fun B' => Tm (Δ; B')) (psh_pi_ty_subst U El K pshpic El_pshpic s A B)
        (tm_subst Ty Tm s (psh_pi_lam U El K pshpic El_pshpic A B t))
      = psh_pi_lam U El K pshpic El_pshpic (ty_subst Ty s A) (ty_subst Ty (cwf_weaken M s A) B)
          (tm_subst Ty Tm (cwf_weaken M s A) t).
  Proof.
    apply path_pshtm; intros [I δ].
    pose (D := psh_pi_subst_data U El K s A B (I; δ)
               @ ap (fun k => pd_at U El K (ty_subst Ty s A) (ty_subst Ty k B) (yel (I; δ)))
                    (psh_weaken_eq U El K s A)^).
    refine (pshtm_transport_value U El K (fun B' : Ty Δ => B')
              (psh_pi_ty_subst U El K pshpic El_pshpic s A B)
              (tm_subst Ty Tm s (psh_pi_lam U El K pshpic El_pshpic A B t)) (I; δ) (ap (pshpic I) D) @ _).
    refine (transport_El_pshpic U El K pshpic El_pshpic D _ @ _).
    apply (ap (El_pshpic _ _)^-1).
    refine (ap (transport PiTm D) (eisretr _ _) @ _).
    apply path_pshtm; intros [L [k x]].
    pose (n := ap10 (nt_natural s k) δ).
    assert (P : ext_el A (L; fmor Γ k (s I δ)) (transport El (ap (fun r => cpsh_ob A (L; r)) n) x)
                = ((L; cwf_weaken M s A L (fmor Δ k δ; x)) : elements (cwf_ext M Γ A))).
    { snapply path_ext_el; [exact n^ | exact (ap (fun r => cpsh_ob A (L; r)) n^) |]. cbn.
      match goal with
      | |- _ = (transport _ ?p ?N).1 ?b =>
          refine (_ @ (pshtm_transport_value U El K idmap p N b idpath)^)
      end.
      exact ((transport_pp El _ _ x)^ @ transport_El_loop U El _ x). }
    refine (pitm_transport_value U El K D _ L k _ x _ (transport_Vp El _ x) (ap (cpsh_ob B) P)
            @ _).
    exact (pshtm_value_path U El K t P _).
  Qed.

  (** * 2. The Π-structure *)

  Definition psh_pi_str : PiStr M
    := @Build_PiStr _ _ M (fun Γ A B => PiTy A B) (fun Γ A B => psh_pi_lam U El K pshpic El_pshpic A B)
         (fun Γ A B => isequiv_psh_pi_lam U El K pshpic El_pshpic A B)
         (fun Γ Δ s A B => psh_pi_ty_subst U El K pshpic El_pshpic s A B)
         (fun Γ Δ s A B t => psh_pi_lam_subst s A B t).

  Example psh_pi_str_ty {Γ : PSh} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)) (I : K) (γ : Γ I)
    : cpsh_ob (pi_ty psh_pi_str A B) (I; γ) = pshpic I (pd_at U El K A B (yoneda_inv K Γ I γ))
    := idpath.

  (** Application at [a] evaluates the decoded term at [(id, a γ)]. *)
  Example psh_pi_str_unlam {Γ : PSh} (A : Ty Γ) (B : Ty (cwf_ext M Γ A))
    (c : Tm (Γ; pi_ty psh_pi_str A B)) (z : elements (cwf_ext M Γ A))
    : (@pi_unlam _ _ M psh_pi_str _ _ _ c).1 z = psh_pi_unlam_val U El K pshpic El_pshpic A B c z
    := idpath.

End PresheafPiStr.
