(** Π-types in the presheaf model of dependent type theory: stability
    under substitution. Along [s : Δ -> Γ], the datum of [Π(A, B)] at
    [s δ] and that of [Π(A[s], B[s⁺])] at [δ] are equal, because
    [s · δ = s δ] for the Yoneda image of [δ]; their codes are equal by
    that path, and restriction of fibres commutes with it. So
    [Π(A, B)[s] = Π(A[s], B[s⁺])], first with the computing weakening
    [(δ, x) ↦ (s δ, x)], then with the general [s⁺].

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, section 4.2 (page 46).

    Contents:
    1. Moving codes along paths of data
    2. Restriction along substitution
    3. The substitution law

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, PresheafTypes, PresheafTerms,
    PresheafCwF, PresheafLift, PresheafPiData, PresheafPi; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements,
    Yoneda; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF CwFWeaken PresheafTypes PresheafTerms PresheafCwF
  PresheafLift PresheafPiData PresheafPi.

Section PresheafPiSubst.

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
  Local Notation data := (psh_pi_data U El K).

  (** * 1. Moving codes along paths of data *)

  (** Moving a code of a datum along a path of data. *)
  Lemma transport_El_pshpic {I : K} {W W' : PiData U El K (yoneda_obj K I)} (D : W = W')
    (z : El (pshpic I W))
    : transport El (ap (pshpic I) D) z
      = (El_pshpic I W')^-1 (transport PiTm D (El_pshpic I W z)).
  Proof. destruct D. exact (eissect _ z)^. Qed.

  (** * 2. Restriction along substitution *)

  (** [s · δ = s δ] for [δ : y I -> Δ]. *)
  Lemma psh_yel_subst {Γ Δ : PSh} (s : hom Δ Γ) (a : elements Δ)
    : cat_comp (A := PSh) (yel a) s = yel (elements_on_nattrans s a).
  Proof.
    apply path_nattrans; intro L. apply path_forall; intro g. exact (ap10 (nt_natural s g) a.2).
  Qed.

  Definition psh_pi_subst_data {Γ Δ : PSh} (s : hom Δ Γ) (A : Ty Γ) (B : Ty (cwf_ext M Γ A))
    (a : elements Δ)
    : data A B (elements_on_nattrans s a)
      = data (ty_subst Ty s A) (ty_subst Ty (psh_wk U El K s A) B) a
    := path_pd_at U El K A B s (yel a) _ (psh_yel_subst s a).

  Lemma psh_pi_restr_subst {Γ Δ : PSh} (s : hom Δ Γ) (A : Ty Γ) (B : Ty (cwf_ext M Γ A))
    {a b : elements Δ} (f : hom a b) (t : PiTm (data A B (elements_on_nattrans s a)))
    : transport PiTm (psh_pi_subst_data s A B b)
        (restr A B (fmor (elements_on_nattrans s) f) t)
      = restr (ty_subst Ty s A) (ty_subst Ty (psh_wk U El K s A) B) f
          (transport PiTm (psh_pi_subst_data s A B a) t).
  Proof.
    apply path_pshtm; intros [L [k x]].
    pose (n := ap10 (nt_natural s k) b.2).
    pose (n' := ap10 (nt_natural s (cat_comp k (f.1 : @hom K _ b.1 a.1))) a.2).
    refine (pitm_transport_value U El K (psh_pi_subst_data s A B b)
              (restr A B (fmor (elements_on_nattrans s) f) t) L k
              (transport El (ap (fun r => cpsh_ob A (L; r)) n) x) x
              (ap (fun r => cpsh_ob A (L; r)) n)^ (transport_Vp El _ x)
              (ap (cpsh_ob B) (path_ext_el U El K A n^ (ap (fun r => cpsh_ob A (L; r)) n^)
                                 ((transport_pp El _ _ x)^ @ transport_El_loop U El _ x)))
            @ _).
    refine (ap (transport El _) (psh_pi_restr_value U El K A B _ t L k _) @ _).
    refine (_ @ (psh_pi_restr_value U El K (ty_subst Ty s A) (ty_subst Ty (psh_wk U El K s A) B) f _
                   L k x)^).
    refine (_ @ ap (transport El _)
                  (pitm_transport_value U El K (psh_pi_subst_data s A B a) t L _
                     (transport El (ap (fun r => cpsh_ob A (L; r)) n') _) _
                     (ap (fun r => cpsh_ob A (L; r)) n')^ (transport_Vp El _ _)
                     (ap (cpsh_ob B) (path_ext_el U El K A n'^ (ap (fun r => cpsh_ob A (L; r)) n'^)
                                        ((transport_pp El _ _ _)^
                                         @ transport_El_loop U El _ _))))^).
    refine (_ @ transport_pp El _ _ _).
    refine ((transport_pp El _ _ _)^ @ _).
    match goal with
    | |- transport _ ?l1 (t.1 ?z1) = transport _ ?l2 (t.1 ?z2) =>
        refine (pitm_values_agree U El K t (z1 := z1) (z2 := z2) _ l1 l2)
    end.
    snapply path_ext_el; [reflexivity | exact idpath |]. cbn.
    rewrite <- !(transport_pp El). apply transport_El_any.
  Qed.

  (** * 3. The substitution law *)

  (** [Π(A, B)[s] = Π(A[s], B[(δ, x) ↦ (s δ, x)])]. *)
  Lemma psh_pi_ty_subst_wk {Γ Δ : PSh} (s : hom Δ Γ) (A : Ty Γ) (B : Ty (cwf_ext M Γ A))
    : ty_subst Ty s (PiTy A B)
      = PiTy (ty_subst Ty s A) (ty_subst Ty (psh_wk U El K s A) B).
  Proof.
    unshelve refine (path_codepsh U El _ _ _ _).
    { apply path_forall; intro a. exact (ap (pshpic a.1) (psh_pi_subst_data s A B a)). }
    intros a b f z.
    refine (transport_compose El (fun h => h b) _ _ @ _).
    refine (transport_El_any U El _ (ap (pshpic b.1) (psh_pi_subst_data s A B b)) _ @ _).
    refine (transport_El_pshpic _ _ @ _).
    refine (_ @ ap (fun z' => (El_pshpic _ _)^-1 (restr _ _ f (El_pshpic _ _ z')))
                  (transport_compose El (fun h => h a) _ _
                   @ transport_El_any U El _ (ap (pshpic a.1) (psh_pi_subst_data s A B a)) _
                   @ transport_El_pshpic _ _)^).
    apply ap. refine (ap _ (eisretr _ _) @ _).
    refine (psh_pi_restr_subst s A B f _ @ _).
    exact (ap (restr _ _ f) (eisretr _ _))^.
  Qed.

  Definition psh_pi_ty_subst {Γ Δ : PSh} (s : hom Δ Γ) (A : Ty Γ) (B : Ty (cwf_ext M Γ A))
    : ty_subst Ty s (PiTy A B)
      = PiTy (ty_subst Ty s A) (ty_subst Ty (cwf_weaken M s A) B)
    := psh_pi_ty_subst_wk s A B
       @ ap (fun k => PiTy (ty_subst Ty s A) (ty_subst Ty k B)) (psh_weaken_eq U El K s A)^.

End PresheafPiSubst.
