(** Glue stable under substitution, in the presheaf model over the
    Cartesian cubes: [Glue(φ, T, A, w)σ = Glue(φσ, Tσ, Aσ, wσ)], with
    [Tσ] the restriction along [σ⁺ : Δ, φσ → Γ, φ]. Where [φσ] holds at
    [a] both fibres are [T]'s fibre over [σ a], by computation; elsewhere
    the glued pairs' codes agree through the law of PresheafPartialSubst
    for their partial elements, with [app(w, t)] and [aι] carried along
    it by PresheafPartialMapSubst. The actions agree by cases on [φ], as
    in PresheafGlueAction.

    Original over PresheafGlueAction, PresheafPartialSubst and
    PresheafPartialMapSubst, following Cohen, Coquand, Huber and
    Mörtberg, "Cubical type theory: a constructive interpretation of
    the univalence axiom", TYPES 2015, arXiv 1611.02108v1, section 8.2,
    "Semantic glueing", equations (3), p. 20: "[(Glue_Γ(φ, T, A, w))σ =
    Glue_Δ(φσ, Tσ, Aσ, wσ)] for [σ : Δ → Γ]".

    Contents:
    1. Codes of glued pairs along paths
    2. The Glue fibres under substitution
    3. The substitution law

    Layer: TypeTheory.
    Dependencies: CwF, PresheafTypes, PresheafCwF, PresheafPiData,
    CartesianCube, CubeSieve, KanPiApp, PresheafUniverse,
    PresheafCofType, PresheafPartialMap, PresheafGlueFibre,
    PresheafGlueAction, PresheafPartialSubst, PresheafPartialMapSubst;
    Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData CartesianCube
  CubeSieve KanPiApp PresheafUniverse PresheafCofType PresheafPartialMap PresheafGlueFibre
  PresheafGlueAction PresheafPartialSubst PresheafPartialMapSubst.

Section GlueSubst.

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
  Local Notation rmor := (psh_restrict_mor U El cofc El_cofc).
  Local Notation PartTy := (psh_partial_ty U El cofc El_cofc pshpic El_pshpic).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation partial_eval := (partial_eval U El cofc El_cofc pshpic El_pshpic).
  Local Notation glue_code_at := (glue_code_at U El cofc El_cofc pshpic El_pshpic sigc idc).
  Local Notation glue_mor_at :=
    (glue_mor_at U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation partial_code_subst := (partial_code_subst U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_code_subst_incl :=
    (partial_code_subst_incl U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_map_subst := (partial_map_subst U El cofc El_cofc).

  #[local] Instance ishprop_El_cofc_gsubst (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 1. Codes of glued pairs along paths *)

  (** The code of the pairs [(t, y)] with [m t = r y], as [glue_pairs] is. *)
  Definition gp_code (uP uA uQ : U) (m : El uP -> El uQ) (r : El uA -> El uQ) : U
    := sigc uP (fun t => sigc uA (fun y => idc uQ (m t) (r y))).

  Example glue_pairs_gp_code {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) (a : elements Γ)
    : glue_pairs U El cofc El_cofc pshpic El_pshpic sigc idc w a
      = gp_code _ _ _ (partial_map_at U El cofc El_cofc pshpic El_pshpic w a)
          (partial_of_el U El cofc El_cofc pshpic El_pshpic φ a)
    := idpath.

  Definition gpc_in {uP uA uQ : U} {m : El uP -> El uQ} {r : El uA -> El uQ} (t : El uP)
    (y : El uA) (q : m t = r y) : El (gp_code uP uA uQ m r)
    := (El_sigc _ _)^-1 (t; (El_sigc _ _)^-1 (y; (El_idc _ _ _)^-1 q)).

  Definition gpc_t {uP uA uQ : U} {m : El uP -> El uQ} {r : El uA -> El uQ}
    (u : El (gp_code uP uA uQ m r)) : El uP
    := (El_sigc _ _ u).1.

  Definition gpc_y {uP uA uQ : U} {m : El uP -> El uQ} {r : El uA -> El uQ}
    (u : El (gp_code uP uA uQ m r)) : El uA
    := (El_sigc _ _ (El_sigc _ _ u).2).1.

  Definition gpc_q {uP uA uQ : U} {m : El uP -> El uQ} {r : El uA -> El uQ}
    (u : El (gp_code uP uA uQ m r)) : m (gpc_t u) = r (gpc_y u)
    := El_idc _ _ _ (El_sigc _ _ (El_sigc _ _ u).2).2.

  Example gp_in_gpc_in {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (t : El (cpsh_ob (PartTy φ T) a))
    (y : El (cpsh_ob A a))
    (q : partial_map_at U El cofc El_cofc pshpic El_pshpic w a t
         = partial_of_el U El cofc El_cofc pshpic El_pshpic φ a y)
    : gp_in U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc w a t y q = gpc_in t y q
    := idpath.

  Example gpc_t_unfold {uP uA uQ : U} {m : El uP -> El uQ} {r : El uA -> El uQ}
    (u : El (gp_code uP uA uQ m r))
    : (gpc_t u, gpc_y u) = ((El_sigc _ _ u).1, (El_sigc _ _ (El_sigc _ _ u).2).1) := idpath.

  Lemma gpc_eta {uP uA uQ : U} {m : El uP -> El uQ} {r : El uA -> El uQ}
    (u : El (gp_code uP uA uQ m r))
    : gpc_in (gpc_t u) (gpc_y u) (gpc_q u) = u.
  Proof. unfold gpc_in, gpc_t, gpc_y, gpc_q. rewrite !eissect. reflexivity. Qed.

  Lemma gpc_t_in {uP uA uQ : U} {m : El uP -> El uQ} {r : El uA -> El uQ} (t : El uP)
    (y : El uA) (q : m t = r y)
    : gpc_t (gpc_in t y q) = t.
  Proof. unfold gpc_t, gpc_in. rewrite eisretr. reflexivity. Qed.

  Lemma gpc_y_in {uP uA uQ : U} {m : El uP -> El uQ} {r : El uA -> El uQ} (t : El uP)
    (y : El uA) (q : m t = r y)
    : gpc_y (gpc_in t y q) = y.
  Proof. unfold gpc_y, gpc_in. rewrite !eisretr. reflexivity. Qed.

  Lemma path_gpc_in {uP uA uQ : U} {m : El uP -> El uQ} {r : El uA -> El uQ}
    {t t' : El uP} {y y' : El uA} (pt : t = t') (py : y = y') (q : m t = r y)
    (q' : m t' = r y')
    : gpc_in t y q = gpc_in t' y' q'.
  Proof. destruct pt, py. exact (ap (gpc_in t y) (path_ishprop q q')). Qed.

  (** Codes of pairs agree when their parts agree along paths. *)
  Lemma gp_code_path {uP uP' uA uQ uQ' : U} {m : El uP -> El uQ} {r : El uA -> El uQ}
    {m' : El uP' -> El uQ'} {r' : El uA -> El uQ'} (pP : uP = uP') (pQ : uQ = uQ')
    (hm : forall t, m' (transport El pP t) = transport El pQ (m t))
    (ho : forall y, r' y = transport El pQ (r y))
    : gp_code uP uA uQ m r = gp_code uP' uA uQ' m' r'.
  Proof.
    destruct pP, pQ.
    assert (Pm : m = m') by (apply path_forall; intro t; exact (hm t)^).
    assert (Po : r = r') by (apply path_forall; intro y; exact (ho y)^).
    destruct Pm, Po. reflexivity.
  Qed.

  (** Along any such path, a pair moves componentwise. *)
  Lemma transport_gpc_in {uP uP' uA uQ uQ' : U} {m : El uP -> El uQ} {r : El uA -> El uQ}
    {m' : El uP' -> El uQ'} {r' : El uA -> El uQ'} (pP : uP = uP') (pQ : uQ = uQ')
    (hm : forall t, m' (transport El pP t) = transport El pQ (m t))
    (ho : forall y, r' y = transport El pQ (r y))
    (P : gp_code uP uA uQ m r = gp_code uP' uA uQ' m' r')
    (t : El uP) (y : El uA) (q : m t = r y)
    : transport El P (gpc_in t y q)
      = gpc_in (transport El pP t) y (hm t @ ap (transport El pQ) q @ (ho y)^).
  Proof.
    destruct pP, pQ.
    assert (Pm : m = m') by (apply path_forall; intro t'; exact (hm t')^).
    assert (Po : r = r') by (apply path_forall; intro y'; exact (ho y')^).
    destruct Pm, Po.
    destruct (path_ishprop idpath P). exact (ap (gpc_in t y) (path_ishprop _ _)).
  Qed.

  Lemma gpc_t_transport {uP uP' uA uQ uQ' : U} {m : El uP -> El uQ} {r : El uA -> El uQ}
    {m' : El uP' -> El uQ'} {r' : El uA -> El uQ'} (pP : uP = uP') (pQ : uQ = uQ')
    (hm : forall t, m' (transport El pP t) = transport El pQ (m t))
    (ho : forall y, r' y = transport El pQ (r y))
    (P : gp_code uP uA uQ m r = gp_code uP' uA uQ' m' r') (u : El (gp_code uP uA uQ m r))
    : (gpc_t (transport El P u) = transport El pP (gpc_t u))
      * (gpc_y (transport El P u) = gpc_y u).
  Proof.
    rewrite <- (gpc_eta u).
    rewrite (transport_gpc_in pP pQ hm ho P).
    rewrite gpc_t_in, gpc_y_in, gpc_t_in, gpc_y_in. exact (idpath, idpath).
  Qed.

  (** * 2. The Glue fibres under substitution *)

  (** The fibre of [Glue(φ, T, A, w)] at [σ a] and of [Glue(φσ, Tσ, Aσ, wσ)]
      at [a], for every value [b] of [φσ] at [a]. *)
  Definition glue_code_subst_at {Γ Δ : Psh} (s : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (a : elements Δ) (b : Bool)
    (e : cof_at φ (elements_on_nattrans s a) = b)
    : glue_code_at w (elements_on_nattrans s a) b e = glue_code_at (partial_map_subst s w) a b e.
  Proof.
    destruct b.
    - reflexivity.
    - exact (gp_code_path (partial_code_subst s φ T a) (partial_code_subst_incl s φ A a)
               (partial_map_at_subst U El cofc El_cofc pshpic El_pshpic s w a)
               (partial_of_el_subst U El cofc El_cofc pshpic El_pshpic s φ a)).
  Defined. (* data: [idpath] where [φσ] holds *)

  Example glue_code_subst_at_true {Γ Δ : Psh} (s : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (a : elements Δ)
    (e : cof_at φ (elements_on_nattrans s a) = true)
    : glue_code_subst_at s w a true e = idpath := idpath.

  (** A glued pair moved to [Δ]: its partial element along the law, its
      element of [A] unchanged. *)
  Lemma gp_subst_transport {Γ Δ : Psh} (s : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (a : elements Δ)
    (e : cof_at φ (elements_on_nattrans s a) = false)
    (u : El (glue_code_at w (elements_on_nattrans s a) false e))
    : (gpc_t (transport El (glue_code_subst_at s w a false e) u)
       = transport El (partial_code_subst s φ T a) (gpc_t u))
      * (gpc_y (transport El (glue_code_subst_at s w a false e) u) = gpc_y u).
  Proof.
    exact (gpc_t_transport (partial_code_subst s φ T a) (partial_code_subst_incl s φ A a)
             (partial_map_at_subst U El cofc El_cofc pshpic El_pshpic s w a)
             (partial_of_el_subst U El cofc El_cofc pshpic El_pshpic s φ (A := A) a) _ u).
  Qed.

  (** The actions agree along the fibres' paths, by cases on [φ] at both ends. *)
  Lemma glue_mor_subst_at {Γ Δ : Psh} (s : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) {a b : elements Δ}
    (f : hom a b) (b1 : Bool) (e1 : cof_at φ (elements_on_nattrans s a) = b1) (b2 : Bool)
    (e2 : cof_at φ (elements_on_nattrans s b) = b2)
    (u : El (glue_code_at w (elements_on_nattrans s a) b1 e1))
    : transport El (glue_code_subst_at s w b b2 e2)
        (glue_mor_at w (fmor (elements_on_nattrans s) f) b1 e1 b2 e2 u)
      = glue_mor_at (partial_map_subst s w) f b1 e1 b2 e2
          (transport El (glue_code_subst_at s w a b1 e1) u).
  Proof.
    destruct b1, b2.
    - apply (ap (fun m => cpsh_mor T m u)). apply path_elem_mor. reflexivity.
    - destruct (false_ne_true (e2^ @ cof_at_mor φ (fmor (elements_on_nattrans s) f) e1)).
    - apply elv_inj. cbn [transport glue_mor_at].
      refine (elv_transport_El _ _ @ _).
      refine (_ @ ap (fun v => elv (partial_eval (nattrans_comp s φ)
                                    (psh_ty_mor U El cart_cube (rmor s φ) T) ((El_cofc _)^-1 e2)
                                    (cpsh_mor (PartTy (nattrans_comp s φ)
                                                 (psh_ty_mor U El cart_cube (rmor s φ) T)) f v)))
                    (fst (gp_subst_transport s w a e1 u))^).
      refine (_ @ ap (fun v => elv (partial_eval (nattrans_comp s φ)
                                    (psh_ty_mor U El cart_cube (rmor s φ) T) ((El_cofc _)^-1 e2) v))
                    (transport_cpsh_mor_ty U El
                       (psh_partial_ty_subst_restr U El cofc El_cofc pshpic El_pshpic s φ T) f _)).
      exact (partial_eval_subst U El cofc El_cofc pshpic El_pshpic s φ T b _ _)^.
    - cbn [glue_mor_at].
      refine (transport_gpc_in (partial_code_subst s φ T b) (partial_code_subst_incl s φ A b)
                (partial_map_at_subst U El cofc El_cofc pshpic El_pshpic s w b)
                (partial_of_el_subst U El cofc El_cofc pshpic El_pshpic s φ (A := A) b) _ _ _ _
              @ _).
      apply path_gpc_in.
      + refine (transport_cpsh_mor_ty U El
                  (psh_partial_ty_subst_restr U El cofc El_cofc pshpic El_pshpic s φ T) f _ @ _).
        exact (ap _ (fst (gp_subst_transport s w a e1 u))^).
      + exact (ap _ (snd (gp_subst_transport s w a e1 u))^).
  Qed.

  (** * 3. The substitution law *)

  (** [Glue(φ, T, A, w)σ = Glue(φσ, Tσ, Aσ, wσ)]. *)
  Theorem glue_ty_subst {Γ Δ : Psh} (s : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A)
    : psh_ty_mor U El cart_cube s (glue_ty w) = glue_ty (partial_map_subst s w).
  Proof.
    refine (path_codepsh_pointwise U El (psh_ty_mor U El cart_cube s (glue_ty w))
              (glue_ty (partial_map_subst s w)) (fun a => glue_code_subst_at s w a _ idpath) _).
    intros a b f u. exact (glue_mor_subst_at s w f _ idpath _ idpath u).
  Qed.

End GlueSubst.
