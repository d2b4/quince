(** A family of Glue elements on the sieve where [φ] holds along a
    natural generalised element [x] gives, at each point [x f], a partial
    element of [[φ] → T]: its value at [g] with [φ] at [x f g] is the
    family's value at [g f], read in [T]. Weak glueing puts it in the
    glued pair where [φ] fails at [x f]. Between two points where [φ]
    holds, Glue's action is [T]'s.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    8.2, Definition 15, page 20 (a glued element [glue(φρ, t, a)] has
    [t ∈ Ter(y I, φρ; Tρ)], and its restriction where [φρf = 1] is
    [t_f]).

    Contents:
    1. The action where φ holds
    2. A family as a partial element

    Layer: TypeTheory.
    Dependencies: GlueUnglueNat, PresheafGlueAction, PresheafGlueFibre,
    PresheafPartialMap, PresheafCofType, KanFamily, KanPiApp, CubeSieve,
    CartesianCube, PresheafPi, PresheafPiData, PresheafCwF, PresheafTerms, PresheafTypes,
    CwF; Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafTerms PresheafCwF PresheafPiData
  PresheafPi CartesianCube CubeSieve KanFamily KanPiApp PresheafCofType PresheafPartialMap
  PresheafGlueFibre PresheafGlueAction GlueUnglueNat.

Section GlueFamPartial.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U El cart_cube (yoneda_obj cart_cube I) -> U)
    (El_pshpic : forall (I : cart_cube) (W : PiData U El cart_cube (yoneda_obj cart_cube I)),
        El (pshpic I W) <~> PiTm U El cart_cube W)
    (sigc : forall u : U, (El u -> U) -> U)
    (El_sigc : forall (u : U) (b : El u -> U), El (sigc u b) <~> {x : El u & El (b x)})
    (idc : forall u : U, El u -> El u -> U)
    (El_idc : forall (u : U) (x y : El u), El (idc u x y) <~> x = y).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation M := (psh_cwf U El cart_cube).
  Local Notation Ty := (cwf_ty M).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation PartTy := (psh_partial_ty U El cofc El_cofc pshpic El_pshpic).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation partial_eval := (partial_eval U El cofc El_cofc pshpic El_pshpic).
  Local Notation glue_code_at := (glue_code_at U El cofc El_cofc pshpic El_pshpic sigc idc).
  Local Notation unglue_at := (unglue_at U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc).
  Local Notation unglue := (unglue U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc).
  Local Notation glue_mor_at
    := (glue_mor_at U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation CofTy := (psh_cof_ty U El cofc El_cofc).
  Local Notation glue_code_at_true
    := (glue_code_at_true U El cofc El_cofc pshpic El_pshpic sigc idc).

  (** * 1. The action where φ holds *)

  (** Between points where [φ] holds, Glue's action is [T]'s. *)
  Lemma glue_mor_at_true {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) {a b : elements Γ} (f : hom a b) (b1 : Bool)
    (e1 : cof_at φ a = b1) (b2 : Bool) (e2 : cof_at φ b = b2) (p1 : cof_at φ a = true)
    (p2 : cof_at φ b = true) (u : El (glue_code_at w a b1 e1))
    : elv (glue_mor_at w f b1 e1 b2 e2 u)
      = elv (cpsh_mor T (restr_lift U El cofc El_cofc φ f ((El_cofc _)^-1 p1)
                           ((El_cofc _)^-1 p2))
               (transport El (glue_code_at_true w a b1 e1 p1) u)).
  Proof.
    destruct b1; [| destruct (false_ne_true (e1^ @ p1))].
    destruct b2; [| destruct (false_ne_true (e2^ @ p2))].
    destruct (path_ishprop e1 p1), (path_ishprop e2 p2).
    exact (elv_cpsh_mor T idpath idpath _ _ idpath (elv_transport_El _ _)^).
  Qed.

  (** * 2. A family as a partial element *)

  Section FamPartial.

    Context {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
      (w : PshPartialMap φ T A) {c : cart_cube} {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x)
      (t : PFam (glue_ty w) x (cof_sieve φ xn)).

    (** [φ] at [x (g f)], from [φ] at [g] of [x f]. *)
    Definition fam_cof {m L : cart_cube} (f : hom m c) (g : hom L m)
      (y : El (cpsh_ob (CofTy φ) (L; fmor Γ g (x m f))))
      : ds_holds (cof_sieve φ xn) (cat_comp g f)
      := transport (fun r => cof_at φ (L; r) = true) (xn m L g f) (El_cofc _ y).

    Example fam_cof_value {m L : cart_cube} (f : hom m c) (g : hom L m)
      (y : El (cpsh_ob (CofTy φ) (L; fmor Γ g (x m f))))
      : fam_cof f g y = transport (fun r => cof_at φ (L; r) = true) (xn m L g f) (El_cofc _ y)
      := idpath.

    (** The point [(x (g f), _)] of [Γ, φ] is [(x f g, y)]. *)
    Definition fam_pt {m L : cart_cube} (f : hom m c) (g : hom L m)
      (y : El (cpsh_ob (CofTy φ) (L; fmor Γ g (x m f))))
      : ((x L (cat_comp g f); (El_cofc _)^-1 (fam_cof f g y))
          : psh_ext_ob U El cart_cube Γ (CofTy φ) L)
        = (fmor Γ g (x m f); y)
      := path_ext_pt (CofTy φ) (xn m L g f)^
           (elv_cof U El cofc El_cofc (ap (fun r => cof_at φ (L; r)) (xn m L g f)^) _ _).

    (** The partial element at [x f], as a Π-term over [y (x f)]. *)
    Definition glue_fam_tm {m : cart_cube} (f : hom m c)
      : PiTm U El cart_cube (psh_pi_data U El cart_cube (CofTy φ) T (m; x m f)).
    Proof.
      unshelve eexists.
      - intros [L [g y]].
        exact (transport (fun r => El (cpsh_ob T (L; r))) (fam_pt f g y)
                 (glue_fam_val w xn t (cat_comp g f) (fam_cof f g y) (fam_cof f g y))).
      - intros [L1 [g1 y1]] [L2 [g2 y2]] [h e].
        pose (q := assoc (A := cart_cube) (h : hom L2 L1) (g1 : hom L1 m) f
                   @ ap (fun z => cat_comp z f) (ap pr1 e)
                   : cat_comp (h : hom L2 L1) (cat_comp (g1 : hom L1 m) f)
                     = cat_comp (g2 : hom L2 m) f).
        pose (k := exist (fun g => fmor Γ g (x L1 (cat_comp g1 f)) = x L2 (cat_comp g2 f)) h
                     (xn L1 L2 h (cat_comp g1 f) @ ap (x L2) q)
                   : hom (A := elements Γ) (L1; x L1 (cat_comp g1 f)) (L2; x L2 (cat_comp g2 f))).
        apply elv_inj.
        refine (elv_cpsh_mor T (fam_pt f g1 y1)^ (fam_pt f g2 y2)^ _
                  (restr_lift U El cofc El_cofc φ k _ _) ?[ef]
                  (elv_transport (fun r => cpsh_ob T (L1; r)) _ _) @ _).
        [ef]: reflexivity.
        refine ((glue_mor_at_true w k _ idpath _ idpath _ _ _)^ @ _).
        refine (ap elv (t.2 L1 L2 h _ _ _ _ _ q) @ _).
        refine (_ @ (elv_transport (fun r => cpsh_ob T (L2; r)) _ _)^).
        exact (elv_transport_El _ _)^.
    Defined. (* data: the partial element is computed with *)

    Example glue_fam_tm_value {m : cart_cube} (f : hom m c) (L : cart_cube) (g : hom L m)
      (y : El (cpsh_ob (CofTy φ) (L; fmor Γ g (x m f))))
      : (glue_fam_tm f).1 (L; (g; y))
        = transport (fun r => El (cpsh_ob T (L; r))) (fam_pt f g y)
            (glue_fam_val w xn t (cat_comp g f) (fam_cof f g y) (fam_cof f g y))
      := idpath.

    Definition glue_fam_partial {m : cart_cube} (f : hom m c)
      : El (cpsh_ob (PartTy φ T) (m; x m f))
      := (El_pshpic m (psh_pi_data U El cart_cube (CofTy φ) T (m; x m f)))^-1 (glue_fam_tm f).

    Example glue_fam_partial_tm {m : cart_cube} (f : hom m c)
      : El_pshpic _ _ (glue_fam_partial f) = glue_fam_tm f
      := eisretr _ _.

    (** At the identity the partial element is the family's value. *)
    Lemma glue_fam_partial_eval {m : cart_cube} (f : hom m c)
      (y : El (cpsh_ob (CofTy φ) (m; x m f))) (p : ds_holds (cof_sieve φ xn) f)
      : elv (partial_eval φ T y (glue_fam_partial f)) = elv (glue_fam_val w xn t f p p).
    Proof.
      unfold PresheafPartialMap.partial_eval, psh_pi_app, glue_fam_partial.
      refine (elv_transport_El _ _ @ _). rewrite (eisretr (El_pshpic _ _) (glue_fam_tm f)).
      cbn.
      refine (elv_transport (fun r => cpsh_ob T (m; r)) _ _ @ _).
      refine (elv_transport_El _ _ @ _ @ (elv_transport_El _ _)^).
      exact (elv_pfam t (id_left f) _ _).
    Qed.

    (** Restricted along [g], the partial element at [x f] is the one at [x (g f)]. *)
    Lemma glue_fam_partial_mor {m k : cart_cube} (g : hom k m) (f : hom m c) (f' : hom k c)
      (e : fmor Γ g (x m f) = x k f') (qf : cat_comp g f = f')
      : cpsh_mor (PartTy φ T) ((g; e) : hom (A := elements Γ) (m; x m f) (k; x k f'))
          (glue_fam_partial f)
        = glue_fam_partial f'.
    Proof.
      apply (equiv_inj (El_pshpic _ _)).
      refine (ap (El_pshpic _ _)
                (idpath : _ = (El_pshpic _ _)^-1
                                (psh_pi_restr U El cart_cube (CofTy φ) T
                                   ((g; e) : hom (A := elements Γ) (m; x m f) (k; x k f'))
                                   (El_pshpic _ _ (glue_fam_partial f))))
              @ eisretr _ _ @ _).
      refine (_ @ (eisretr _ (glue_fam_tm f'))^).
      refine (ap (psh_pi_restr U El cart_cube (CofTy φ) T _) (eisretr _ (glue_fam_tm f)) @ _).
      apply path_pshtm; intros [L [g0 y]].
      refine (psh_pi_restr_value U El cart_cube (CofTy φ) T _ (glue_fam_tm f) L g0 y @ _).
      apply elv_inj. refine (elv_transport_El _ _ @ _).
      refine (elv_transport (fun r => cpsh_ob T (L; r)) _ _ @ _).
      refine (_ @ (elv_transport (fun r => cpsh_ob T (L; r)) _ _)^).
      refine (elv_transport_El _ _ @ _ @ (elv_transport_El _ _)^).
      exact (elv_pfam t ((assoc (A := cart_cube) (g0 : hom L k) g f)^
                         @ ap (cat_comp (g0 : hom L k)) qf) _ _).
    Qed.


  End FamPartial.

End GlueFamPartial.

Arguments glue_mor_at_true {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w {a b} f b1 e1 b2 e2 p1 p2 u.
Arguments fam_cof {_ U El cofc El_cofc Γ φ c x} xn {m L} f g y.
Arguments fam_pt {_ U El cofc El_cofc Γ φ c x} xn {m L} f g y.
Arguments glue_fam_tm {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w {c x} xn t {m} f.
Arguments glue_fam_partial {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w {c x} xn t {m} f.
Arguments glue_fam_partial_eval
  {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w {c x} xn t {m} f y p.
Arguments glue_fam_partial_mor
  {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w {c x} xn t {m k}
  g f f' e qf.
