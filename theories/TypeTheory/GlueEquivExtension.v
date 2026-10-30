(** Corollary 10 of Cohen et al. in the form of their Lemma 5: a
    partial element of [(X : U) × Equiv X A] extends, by Glue, to a
    total one. An element of that type over [Γ] is read by its parts
    ([EqvPart A]): a type [X] over [Γ] with a Kan structure, a map [u :
    X → A] and an equivalence structure on [u]. A partial element on
    [φ] is such a triple over [Γ, φ] for [A] restricted, that is [T],
    [KT], a partial map [w] and [E]. Its extension [glue_part] is the
    Glue type of [w] with the aligned Kan structure
    ([GlueAligned.glue_kan_aligned]), the map [unglue] and Theorem 9's
    structure [UnglueEquiv.unglue_eqv]. Restricted to [Γ, φ] it is the
    partial element ([glue_part_restrict], from [GlueRestrict],
    [GlueAligned], [UnglueRestrict] and [UnglueEquivRestrict]), and the
    construction commutes with every substitution ([glue_part_subst],
    from [PresheafGlueSubst], [GlueAlignedSubst], [UnglueSubst] and
    [UnglueEquivSubst]), so it is uniform. Read in the fibrant universe,
    the extension's code restricts on [φ] to the code of [(T, KT)]
    ([glue_fib_code_restrict]) and is stable along [σ]
    ([glue_fib_code_subst]).

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1: Corollary
    10, page 16 ("any partial element [φ ⊢ (T, f) : C] is path equal to
    the restriction of a total element. The map [unglue] extends [f] and
    is an equivalence by the previous theorem"), and Lemma 5 with its
    footnote 3, page 12 (a type is contractible when every partial
    element extends to a total one). The source makes the extension
    path equal to the partial element, using that [isEquiv X A f.1] is a
    proposition; here, as its footnote 11 (page 32) allows, the proof of
    Theorem 9 extends [f.2] itself, so the extension restricts to the
    partial element by a path of triples.

    Contents:
    1. Kan types with an equivalence to [A]
    2. The extension by Glue
    3. Its code in the fibrant universe

    Layer: TypeTheory.
    Dependencies: UnglueEquivSubst, UnglueEquivRestrict, UnglueEquiv,
    UnglueSubst, UnglueRestrict, GlueAlignedSubst, GlueAligned,
    GlueRestrict, GlueDataSubst, PresheafGlueSubst, PresheafGlueAction,
    GlueUnglueNat, PresheafPartialMapSubst, EquivStrTransport,
    CpshMapJoin, GlueEquivSubst, GlueEquivStr, FibCodeSubst, FibCode,
    FibUniverse, KanSubst, KanStructure, PresheafCofType,
    PresheafPartialMap, CubeSieve, CartesianCube, PresheafPiData,
    PresheafCwF, PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData CartesianCube
  CubeSieve KanStructure KanSubst PresheafCofType PresheafPartialMap PresheafPartialMapSubst
  CpshMapJoin GlueEquivStr GlueEquivSubst EquivStrTransport PresheafGlueAction PresheafGlueSubst
  GlueUnglueNat GlueDataSubst GlueRestrict GlueAligned GlueAlignedSubst FibUniverse FibCode
  FibCodeSubst UnglueRestrict UnglueSubst UnglueEquiv UnglueEquivRestrict UnglueEquivSubst.

Section GlueEquivExtension.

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
  Local Notation restr_mor := (psh_restrict_mor U El cofc El_cofc).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation partial_map_subst := (partial_map_subst U El cofc El_cofc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation glue_ty_subst :=
    (glue_ty_subst U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation ungl := (unglue_map (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
                            (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. Kan types with an equivalence to [A] *)

  (** An element of [(X : U) × Equiv X A] over [Γ], by its parts: a
      type with a Kan structure, a map to [A], and an equivalence
      structure on the map. *)
  Definition EqvPart {Γ : Psh} (A : Ty Γ) : Type
    := {B : {X : Ty Γ & KanStr X} & {u : CpshMap U El B.1 A & EquivStr u}}.

  (** Its restriction along [σ : Δ → Γ]. *)
  Definition eqv_part_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {A : Ty Γ} (P : EqvPart A)
    : EqvPart (psh_ty_mor U El cart_cube σ A)
    := ((psh_ty_mor U El cart_cube σ P.1.1; kan_subst σ P.1.1 P.1.2);
        (cpshmap_pre U El (elements_on_nattrans σ) P.2.1; eqv_subst σ P.2.2)).

  (** The restricted type is the type along [σ]. *)
  Example eqv_part_subst_ty {Γ Δ : Psh} (σ : NatTrans Δ Γ) {A : Ty Γ} (P : EqvPart A)
    : (eqv_part_subst σ P).1.1 = psh_ty_mor U El cart_cube σ P.1.1
    := idpath.

  (** Two triples are equal when their types are, and then their Kan
      structures, maps and equivalence structures carried along. *)
  Lemma path_eqv_part {Γ : Psh} {A : Ty Γ} (P Q : EqvPart A) (p : P.1.1 = Q.1.1)
    (q : transport KanStr p P.1.2 = Q.1.2)
    (r : cpshmap_transport U El p idpath P.2.1 = Q.2.1)
    (s : transport EquivStr r (equivstr_transport U El p idpath P.2.2) = Q.2.2)
    : P = Q.
  Proof.
    destruct P as [[X KX] [u Eu]], Q as [[X' KX'] [u' Eu']]; cbn in *.
    destruct p, q, r, s. reflexivity.
  Qed.

  (** * 2. The extension by Glue *)

  (** The total element: the Glue type of [w] with the aligned Kan
      structure, [unglue], and Theorem 9's structure on it. *)
  Definition glue_part {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    (KT : KanStr T)
    : EqvPart A
    := ((glue_ty w; glue_kan_aligned w K E KT); (ungl w; unglue_eqv w K E)).

  (** Its map is [unglue]. *)
  Example glue_part_map {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    (KT : KanStr T)
    : (glue_part w K E KT).2.1 = ungl w
    := idpath.

  (** On [φ] the extension is the partial element [(T, KT, w, E)]. *)
  Theorem glue_part_restrict {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    (KT : KanStr T)
    : eqv_part_subst (incl Γ φ) (glue_part w K E KT)
      = ((T; KT); ((w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)); E)).
  Proof.
    simple refine (path_eqv_part _ _ _ _ _ _).
    - exact (glue_restrict w).
    - exact (glue_kan_aligned_restrict w K E KT).
    - exact (unglue_restrict w).
    - exact (unglue_eqv_restrict w K E).
  Qed.

  (** Along [σ : Δ → Γ] the extension is the extension of the
      substituted partial element: the construction is uniform. *)
  Theorem glue_part_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    (KT : KanStr T)
    : eqv_part_subst σ (glue_part w K E KT)
      = glue_part (partial_map_subst σ w) (kan_subst σ A K) (glue_eqv_subst σ w E)
          (kan_subst (restr_mor σ φ) T KT).
  Proof.
    simple refine (path_eqv_part _ _ _ _ _ _).
    - exact (glue_ty_subst σ w).
    - exact (glue_kan_aligned_subst σ w K E KT).
    - exact (unglue_subst σ w).
    - exact (unglue_eqv_subst σ w K E).
  Qed.

  (** * 3. Its code in the fibrant universe *)

  (** The code of the extension's type. *)
  Definition glue_fib_code {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    (KT : KanStr T)
    : NatTrans Γ (fib_presheaf U El)
    := fib_code U El (glue_part w K E KT).1.1 (glue_part w K E KT).1.2.

  (** At [ρ : Γ c] and [f : m → c], the code's type is the Glue type at
      [f ρ]. *)
  Example glue_fib_code_ob {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    (KT : KanStr T) (c : cart_cube) (ρ : Γ c) (m : cart_cube) (f : hom m c)
    : cpsh_ob (glue_fib_code w K E KT c ρ).1 (m; f) = cpsh_ob (glue_ty w) (m; fmor Γ f ρ)
    := idpath.

  (** On [φ] the code is the code of [(T, KT)]. *)
  Theorem glue_fib_code_restrict {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    (KT : KanStr T)
    : nattrans_comp (incl Γ φ) (glue_fib_code w K E KT) = fib_code U El T KT.
  Proof.
    refine ((fib_code_subst _ _ _)^ @ _).
    exact (ap (fun P : EqvPart _ => fib_code U El P.1.1 P.1.2) (glue_part_restrict w K E KT)).
  Qed.

  (** Along [σ : Δ → Γ] the code is the code of the substituted
      extension. *)
  Theorem glue_fib_code_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (K : KanStr A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    (KT : KanStr T)
    : nattrans_comp σ (glue_fib_code w K E KT)
      = glue_fib_code (partial_map_subst σ w) (kan_subst σ A K) (glue_eqv_subst σ w E)
          (kan_subst (restr_mor σ φ) T KT).
  Proof.
    refine ((fib_code_subst _ _ _)^ @ _).
    exact (ap (fun P : EqvPart _ => fib_code U El P.1.1 P.1.2) (glue_part_subst σ w K E KT)).
  Qed.

End GlueEquivExtension.
