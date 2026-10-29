(** Π-types in the presheaf model of dependent type theory: abstraction
    and the Π-structure. The abstraction of a term [b] of [B] over
    [Γ.A] is the section [γ ↦ b[γ⁺]] of [Π(A, B)], each value decoded
    from a term over the representable. Its inverse reads a section [c]
    at [(γ, x)] as the term [c γ] at [(id, x)]. Both are natural and
    inverse to each other.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, section 4.2 (page 46): [λ(M)]
    at [γ] is the family [(f, x) ↦ M(γ f, x)], and application
    evaluates a family at the identity.

    Contents:
    1. Abstraction
    2. Its inverse
    3. Abstraction an equivalence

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
From Quince.TypeTheory Require Import CwF CwFWeaken PresheafTypes PresheafTerms
  PresheafCwF PresheafLift PresheafPiData PresheafPi.

Section PresheafPiLam.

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

  Section Abstraction.

    Context {Γ : PSh} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)).

    Local Notation data := (psh_pi_data U El K A B).

    (** * 1. Abstraction *)

    Lemma psh_pi_restr_lam {a b : elements Γ} (f : hom a b) (t : Tm (cwf_ext M Γ A; B))
      : restr A B f (pd_restr U El K (W := (A; B)) t (yel a))
        = pd_restr U El K (W := (A; B)) t (yel b).
    Proof.
      apply path_pshtm; intros [L [k x]].
      refine (psh_pi_restr_value U El K A B f _ L k x @ _).
      exact (pshtm_value_path U El K t
               (path_ext_el U El K A (psh_yel_pt K f L k) (psh_pi_lA U El K A f L k)
                  (transport_pV El _ x)) _).
    Qed.

    (** [λ(b)], at [γ] the restriction [b[γ⁺]]. *)
    Definition psh_pi_lam (t : Tm (cwf_ext M Γ A; B)) : Tm (Γ; PiTy A B).
    Proof.
      exists (fun a => (El_pshpic _ _)^-1 (pd_restr U El K (W := (A; B)) t (yel a))).
      intros a b f. apply (ap (El_pshpic _ _)^-1).
      refine (ap (restr A B f) (eisretr _ _) @ _).
      exact (psh_pi_restr_lam f t).
    Defined. (* data: Π-introduction of the presheaf model *)

    Example psh_pi_lam_value (t : Tm (cwf_ext M Γ A; B)) (a : elements Γ)
      : (psh_pi_lam t).1 a = (El_pshpic _ _)^-1 (pd_restr U El K (W := (A; B)) t (yel a))
      := idpath.

    (** * 2. Its inverse *)

    (** [γ · id = γ], on the codes of [A]. *)
    Definition psh_pi_lI (L : K) (γ : Γ L)
      : cpsh_ob A (L; fmor Γ (cat_id L) γ) = cpsh_ob A (L; γ)
      := ap (fun r => cpsh_ob A (L; r)) (ap10 (fmor_id Γ L) γ).

    Definition psh_pi_lIB (L : K) (γ : Γ L) (x : El (cpsh_ob A (L; γ)))
      : cpsh_ob B (ext_el A (L; fmor Γ (cat_id L) γ) (transport El (psh_pi_lI L γ)^ x))
        = cpsh_ob B (ext_el A (L; γ) x)
      := ap (cpsh_ob B) (path_ext_el U El K A (ap10 (fmor_id Γ L) γ) (psh_pi_lI L γ)
                           (transport_pV El _ x)).

    (** The value of [λ⁻¹(c)] at [(γ, x)]: the term [c γ] at [(id, x)]. *)
    Definition psh_pi_unlam_val (c : Tm (Γ; PiTy A B)) (z : elements (cwf_ext M Γ A))
      : El (cpsh_ob B z)
      := transport El (psh_pi_lIB z.1 z.2.1 z.2.2)
           ((El_pshpic _ _ (c.1 (z.1; z.2.1))).1
              (ext_el (data (z.1; z.2.1)).1 (z.1; cat_id z.1)
                 (transport El (psh_pi_lI z.1 z.2.1)^ z.2.2))).

    (** The naturality of a section of [Π(A, B)], on decoded terms. *)
    Definition psh_pi_nat (c : Tm (Γ; PiTy A B)) {a b : elements Γ} (f : hom a b)
      : restr A B f (El_pshpic _ _ (c.1 a)) = El_pshpic _ _ (c.1 b)
      := (eisretr _ _)^ @ ap (El_pshpic _ _) (c.2 a b f).

    Lemma psh_pi_unlam_nat (c : Tm (Γ; PiTy A B)) (z z' : elements (cwf_ext M Γ A))
      (m : hom z z')
      : cpsh_mor B m (psh_pi_unlam_val c z) = psh_pi_unlam_val c z'.
    Proof.
      destruct z as [L [γ x]], z' as [L' w], m as [u e]. cbn in u, e. destruct e.
      pose (mG := elem_mor K (Θ := Γ) (u : @hom (opposite K) _ L L') γ).
      pose (iL := @cat_id K _ _ L).
      pose (nY := elem_mor K (Θ := yoneda_obj K L) (u : @hom (opposite K) _ L L') iL).
      unfold psh_pi_unlam_val; cbn.
      refine (_ @ ap (fun T : PiTm (data (L'; fmor Γ u γ)) =>
                        transport El (psh_pi_lIB L' (fmor Γ u γ) (cpsh_mor A mG x))
                          (T.1 (ext_el (psh_ty_mor U El K (yel (L'; fmor Γ u γ)) A)
                                  (L'; cat_id L')
                                  (transport El (psh_pi_lI L' (fmor Γ u γ))^ (cpsh_mor A mG x)))))
                    (psh_pi_nat c mG)).
      refine (_ @ (ap (transport El _) (psh_pi_restr_value U El K A B mG _ L' _ _))^).
      refine (_ @ transport_pp El _ _ _).
      (* the action of [A] along [y u], against that along [u] *)
      assert (hA : forall l : cpsh_ob A (L'; fmor Γ u γ)
                              = cpsh_ob A (L'; fmor Γ (cat_comp u iL) γ),
                 cpsh_mor A (fmor (elements_on_nattrans (yel (L; γ))) nY)
                   (transport El (psh_pi_lI L γ)^ x)
                 = transport El l (cpsh_mor A mG x)).
      { intro l.
        refine (cpsh_mor_transport_El U El K A (ap10 (fmor_id Γ L) γ)^
                  (ap (fun k => fmor Γ k γ) (id_right u)^) _ mG _ _
                  (ap (fun r => cpsh_ob A (L'; r)) (ap (fun k => fmor Γ k γ) (id_right u)^)) x
                @ transport_El_any U El _ _ _).
        reflexivity. }
      pose (x0 := transport El (psh_pi_lI L γ)^ x).
      pose (n := psh_lift U El K (data (L; γ)).1 nY x0).
      assert (P2 : (((fmor Γ (cat_comp u iL) γ;
                      cpsh_mor A (fmor (elements_on_nattrans (yel (L; γ))) nY) x0)
                     : psh_ext_ob U El K Γ A L')
                    = (fmor Γ u γ; cpsh_mor A mG x))).
      { snapply path_sigma'; [exact (ap (fun k => fmor Γ k γ) (id_right u)) |].
        refine (transport_compose El (fun r => cpsh_ob A (L'; r)) _ _ @ _).
        refine (ap (transport El _) (hA (ap (fun k => cpsh_ob A (L'; fmor Γ k γ))
                                           (id_right u)^)) @ _).
        exact ((transport_pp El _ _ _)^ @ transport_El_loop U El _ _). }
      refine (cpsh_mor_transport_El U El K B
                (path_sigma' _ (ap10 (fmor_id Γ L) γ)
                   ((transport_compose El (fun r => cpsh_ob A (L; r)) _ _)
                    @ transport_pV El _ x))
                P2 _ (fmor (elements_on_nattrans (psh_wk U El K (yel (L; γ)) A)) n) _
                _ (ap (fun v => cpsh_ob B (L'; v)) P2) _ @ _); [reflexivity |].
      refine (ap (transport El _) ((El_pshpic _ _ (c.1 (L; γ))).2 _ _ n) @ _).
      match goal with
      | |- transport _ ?l1 (?T.1 ?z1) = transport _ ?l2 (?T'.1 ?z2) =>
          refine (pitm_values_agree U El K T (z1 := z1) (z2 := z2) _ l1 l2)
      end.
      snapply path_ext_el;
        [exact (id_right u @ (id_left u)^)
        | exact (ap (fun k => cpsh_ob A (L'; fmor Γ k γ)) (id_right u @ (id_left u)^)) |].
      refine (ap (transport El _) (hA (ap (fun k => cpsh_ob A (L'; fmor Γ k γ))
                                         (id_right u)^)) @ _).
      rewrite <- !(transport_pp El). apply transport_El_any.
    Qed.

    Definition psh_pi_unlam (c : Tm (Γ; PiTy A B)) : Tm (cwf_ext M Γ A; B)
      := (psh_pi_unlam_val c; psh_pi_unlam_nat c).

    (** * 3. Abstraction an equivalence *)

    Lemma psh_pi_unlam_lam (t : Tm (cwf_ext M Γ A; B)) : psh_pi_unlam (psh_pi_lam t) = t.
    Proof.
      apply path_pshtm; intros [L [γ x]]. unfold psh_pi_unlam; cbn.
      unfold psh_pi_unlam_val; cbn.
      refine (ap (fun T : PiTm (data (L; γ)) => transport El (psh_pi_lIB L γ x)
                            (T.1 (ext_el (data (L; γ)).1 (L; cat_id L)
                                    (transport El (psh_pi_lI L γ)^ x))))
                (eisretr (El_pshpic L (data (L; γ))) (pd_restr U El K (W := (A; B)) t (yel (L; γ))))
              @ _).
      exact (pshtm_value_path U El K t
               (path_ext_el U El K A (ap10 (fmor_id Γ L) γ) (psh_pi_lI L γ)
                  (transport_pV El _ x)) _).
    Qed.

    Lemma psh_pi_lam_unlam (c : Tm (Γ; PiTy A B)) : psh_pi_lam (psh_pi_unlam c) = c.
    Proof.
      apply path_pshtm; intros [I γ].
      change ((El_pshpic I (data (I; γ)))^-1
                (pd_restr U El K (W := (A; B)) (psh_pi_unlam c) (yel (I; γ))) = c.1 (I; γ)).
      refine (_ @ eissect (El_pshpic _ _) (c.1 (I; γ))). apply ap.
      apply path_pshtm; intros [L [g x]].
      pose (f0 := elem_mor K (Θ := Γ) (g : @hom (opposite K) _ I L) γ).
      unfold psh_pi_unlam, psh_pi_unlam_val; cbn.
      refine (ap (fun T : PiTm (data (L; fmor Γ g γ)) =>
                    transport El (psh_pi_lIB L (fmor Γ g γ) x)
                      (T.1 (ext_el (data (L; fmor Γ g γ)).1 (L; cat_id L)
                              (transport El (psh_pi_lI L (fmor Γ g γ))^ x))))
                (psh_pi_nat c f0)^ @ _).
      refine (ap (transport El _) (psh_pi_restr_value U El K A B f0 _ L _ _) @ _).
      refine ((transport_pp El _ _ _)^ @ _).
      match goal with
      | |- transport _ ?l (?T.1 ?z1) = _ =>
          refine (pshtm_value_path U El K T (z1 := z1) (z2 := ext_el (data (I; γ)).1 (L; g) x) _ l)
      end.
      snapply path_ext_el;
        [exact (id_left g) | exact (ap (fun m => cpsh_ob A (L; fmor Γ m γ)) (id_left g)) |].
      rewrite <- !(transport_pp El). apply transport_El_loop.
    Qed.

    Lemma isequiv_psh_pi_lam : IsEquiv psh_pi_lam.
    Proof.
      exact (isequiv_adjointify psh_pi_lam psh_pi_unlam psh_pi_lam_unlam psh_pi_unlam_lam).
    Defined. (* computes: its inverse is psh_pi_unlam *)

  End Abstraction.

End PresheafPiLam.
