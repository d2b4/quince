(** Π-types in the presheaf model of dependent type theory: the type
    former. Over a universe [(U, El)] of sets with a code
    [pshpic I (X, Y)] for each Π-datum over a representable [y I],
    decoded as the terms of [Y] over [y I . X], the type [Π(A, B)] in a
    presheaf [Γ] has at an element [(I, γ)] the code of the datum
    [(A[γ], B[γ⁺])], where [γ : y I -> Γ] is the Yoneda image of [γ].
    It acts along [f : (I, γ) -> (J, γ')] by restricting terms along
    [y f : y J -> y I]. Its stability under substitution is in
    [PresheafPiSubst].

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, section 4.2 (page 46): the
    fibre of [Π(σ, τ)] at [γ] is the families over the restrictions of
    [γ], acted on by composition. The codes enter as hypotheses on the
    universe, indexed by the representable so that substitution is a
    path of data, as [pic] enters [CwFFamiliesPi].

    Contents:
    1. Yoneda images of elements
    2. Restriction of fibres
    3. The presheaf of codes

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, PresheafTypes, PresheafTerms,
    PresheafCwF, PresheafLift, PresheafPiData; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, Yoneda;
    Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF CwFWeaken PresheafTypes PresheafTerms PresheafCwF
  PresheafLift PresheafPiData.

Section PresheafPi.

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

  (** * 1. Yoneda images of elements *)

  (** [γ : y I -> Γ]. *)
  Definition psh_yel {Γ : PSh} (a : elements Γ) : hom (yoneda_obj K a.1) Γ
    := yoneda_inv K Γ a.1 a.2.

  Example psh_yel_component {Γ : PSh} (a : elements Γ) (L : K) (g : hom L a.1)
    : psh_yel a L g = fmor Γ g a.2 := idpath.

  (** [γ · g = γ'] for [f : (I, γ) -> (J, γ')] and [g : L -> J]. *)
  Definition psh_yel_pt {Γ : PSh} {a b : elements Γ} (f : hom a b) (L : K) (g : hom L b.1)
    : fmor Γ (cat_comp g (f.1 : @hom K _ b.1 a.1)) a.2 = fmor Γ g b.2
    := ap10 (fmor_comp Γ _ _) a.2 @ ap (fmor Γ g) f.2.

  Lemma psh_yel_mor {Γ : PSh} {a b : elements Γ} (f : hom a b)
    : cat_comp (A := PSh) (yoneda_mor K (f.1 : @hom K _ b.1 a.1)) (psh_yel a) = psh_yel b.
  Proof.
    apply path_nattrans; intro L. apply path_forall; intro g. exact (psh_yel_pt f L g).
  Qed.

  Section Fibres.

    Context {Γ : PSh} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)).

    Definition psh_pi_data (a : elements Γ) : PiData U El K (yoneda_obj K a.1)
      := pd_at U El K A B (psh_yel a).

    Definition psh_pi_code (a : elements Γ) : U := pshpic a.1 (psh_pi_data a).

    (** * 2. Restriction of fibres *)

    Definition psh_pi_path {a b : elements Γ} (f : hom a b)
      : pd_at U El K (psh_pi_data a).1 (psh_pi_data a).2 (yoneda_mor K (f.1 : @hom K _ b.1 a.1))
        = psh_pi_data b
      := (path_pd_at U El K A B (psh_yel a) _ (psh_yel b) (psh_yel_mor f))^.

    Definition psh_pi_restr {a b : elements Γ} (f : hom a b) (t : PiTm (psh_pi_data a))
      : PiTm (psh_pi_data b)
      := transport PiTm (psh_pi_path f) (pd_restr U El K t _).

    (** The codes of [A] along [γ · g = γ'], and of [B] along the induced path of
        points. *)
    Definition psh_pi_lA {a b : elements Γ} (f : hom a b) (L : K) (g : hom L b.1)
      : cpsh_ob A (L; fmor Γ (cat_comp g (f.1 : @hom K _ b.1 a.1)) a.2)
        = cpsh_ob A (L; fmor Γ g b.2)
      := ap (fun r => cpsh_ob A (L; r)) (psh_yel_pt f L g).

    Definition psh_pi_lB {a b : elements Γ} (f : hom a b) (L : K) (g : hom L b.1)
      (x : El (cpsh_ob A (L; fmor Γ g b.2)))
      : cpsh_ob B (ext_el A (L; fmor Γ (cat_comp g (f.1 : @hom K _ b.1 a.1)) a.2)
                     (transport El (psh_pi_lA f L g)^ x))
        = cpsh_ob B (ext_el A (L; fmor Γ g b.2) x)
      := ap (cpsh_ob B) (path_ext_el U El K A (psh_yel_pt f L g) (psh_pi_lA f L g)
                           (transport_pV El _ x)).

    (** A restricted term at [(g, x)] is the term at [(g · f, x)]. *)
    Lemma psh_pi_restr_value {a b : elements Γ} (f : hom a b) (t : PiTm (psh_pi_data a))
      (L : K) (g : hom L b.1) (x : El (cpsh_ob A (L; fmor Γ g b.2)))
      : (psh_pi_restr f t).1 (ext_el (psh_pi_data b).1 (L; g) x)
        = transport El (psh_pi_lB f L g x)
            (t.1 (ext_el (psh_pi_data a).1 (L; cat_comp g (f.1 : @hom K _ b.1 a.1))
                    (transport El (psh_pi_lA f L g)^ x))).
    Proof.
      exact (pd_restr_transport_value U El K _ (psh_pi_path f) t L g x _ idpath _ _ idpath _).
    Qed.

    (** Two values of a term, moved to the same code, agree at equal points. *)
    Lemma pitm_values_agree {Θ : PSh} {Y : Ty Θ} (t : PshTm U El K Θ Y) {z1 z2 : elements Θ}
      (P : z1 = z2) {c : U} (l1 : cpsh_ob Y z1 = c) (l2 : cpsh_ob Y z2 = c)
      : transport El l1 (t.1 z1) = transport El l2 (t.1 z2).
    Proof. destruct P. exact (transport_El_any U El l1 l2 _). Qed.

    Lemma psh_pi_restr_id (a : elements Γ) (t : PiTm (psh_pi_data a))
      : psh_pi_restr (cat_id a) t = t.
    Proof.
      apply path_pshtm; intros [L [g x]].
      refine (psh_pi_restr_value _ t L g x @ _).
      match goal with
      | |- transport _ ?l (t.1 ?z1) = t.1 ?z2 =>
          refine (pshtm_value_path U El K t (z1 := z1) (z2 := z2) _ l)
      end.
      snapply path_ext_el;
        [exact (id_right g) | exact (ap (fun m => cpsh_ob A (L; fmor Γ m a.2)) (id_right g)) |].
      exact (transport_El_twice U El _ _ idpath x).
    Qed.

    Lemma psh_pi_restr_comp {a b c : elements Γ} (f : hom a b) (g : hom b c)
      (t : PiTm (psh_pi_data a))
      : psh_pi_restr (cat_comp f g) t = psh_pi_restr g (psh_pi_restr f t).
    Proof.
      apply path_pshtm; intros [L [k x]].
      refine (psh_pi_restr_value _ t L k x @ _).
      refine (_ @ (psh_pi_restr_value g _ L k x)^).
      refine (_ @ ap (transport El _) (psh_pi_restr_value f t L _ _)^).
      refine (_ @ transport_pp El _ _ _).
      match goal with
      | |- transport _ ?l1 (t.1 ?z1) = transport _ ?l2 (t.1 ?z2) =>
          refine (pitm_values_agree t (z1 := z1) (z2 := z2) _ l1 l2)
      end.
      snapply path_ext_el;
        [exact (assoc (A := K) k g.1 f.1)
        | exact (ap (fun m => cpsh_ob A (L; fmor Γ m a.2)) (assoc (A := K) k g.1 f.1)) |].
      refine (transport_El_twice U El _ _ ((psh_pi_lA g L k)^ @ (psh_pi_lA f L _)^) x @ _).
      exact (transport_El_twice U El _ _ _ x)^.
    Qed.

  End Fibres.

  (** * 3. The presheaf of codes *)

  Definition psh_pi_ty {Γ : PSh} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)) : Ty Γ.
  Proof.
    refine (Build_CodePsh U El (elements Γ) (psh_pi_code A B)
              (fun a b f z => (El_pshpic _ _)^-1 (psh_pi_restr A B f (El_pshpic _ _ z))) _ _).
    - intros e z. exact (ap _ (psh_pi_restr_id A B e _) @ eissect _ z).
    - intros a0 b c f g z.
      refine (ap _ (psh_pi_restr_comp A B f g _) @ _).
      exact (ap (fun t => (El_pshpic _ _)^-1 (psh_pi_restr A B g t)) (eisretr _ _)^).
  Defined. (* data: the Π-type of the presheaf model *)

  Example psh_pi_ty_ob {Γ : PSh} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)) (I : K) (γ : Γ I)
    : cpsh_ob (psh_pi_ty A B) (I; γ) = pshpic I (pd_at U El K A B (yoneda_inv K Γ I γ))
    := idpath.

End PresheafPi.
