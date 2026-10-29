(** Codes of small fibrant types. A small type [A] over [Γ] with a Kan
    structure [K] has a code [⌜A⌝ : Γ → U] into the presheaf of small
    fibrant types: at [ρ : Γ c] it is [A] read along the map [ŷρ : y c
    → Γ] that [ρ] names, with [K] substituted along the same map. It is
    natural because the substitutions compose, [hs_char_natural] for the
    types and [KanCwF]'s functor law [kan_psh_comp] for the Kan
    structures. Decoding the code gives [A] back: [El ⌜A⌝ = A] as types,
    through [hs_unchar_char], and with Kan structures, since the
    composite of the generic family along [⌜A⌝ ∘ x] is [K]'s composite
    along [ŷ(x id) ∘ ι], the line [x] itself. The comparison is by
    values ([elv]), as in [FibDecode].

    Original over FibDecode, FibDecodeComp and FibUniverse, following
    Cohen, Coquand, Huber and Mörtberg, "Cubical type theory", TYPES
    2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section 8.2, page 21
    ("For [A ∈ FTy₀(Γ)] we get its code [⌜A⌝ ∈ Ter(Γ; U)] by setting
    [⌜A⌝ρ ∈ FTy₀(y I)] to be given by the sets [(⌜A⌝ρ)f = A(ρf)] and
    likewise for restrictions and composition structure. These
    operations satisfy [El⌜A⌝ = A] and [⌜El T⌝ = T]"). The source's
    equalities are strict; here they are paths.

    Contents:
    1. Codes
    2. Decoding a code, as a type
    3. Decoding a code, with its Kan structure

    Layer: TypeTheory.
    Dependencies: FibDecode, FibDecodeComp, FibUniverse, KanPiApp,
    KanCwF, KanSubst, KanStructure, KanFamily, PresheafUniverseClassify,
    PresheafUniverse, PresheafTypes, CubeSieve, CartesianCube;
    Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve PresheafTypes PresheafUniverse
  PresheafUniverseClassify KanFamily KanStructure KanSubst KanCwF KanPiApp FibUniverse
  FibDecodeComp FibDecode.

Section FibCode.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation Ty := (psh_ty U0 El0 cart_cube).
  Local Notation y := (yoneda_obj cart_cube).
  Local Notation F := (fib_presheaf U0 El0).
  Local Notation E := (fib_el U0 El0).
  Local Notation hs_char_at := (hs_char_at U0 El0 cart_cube).

  (** A Kan structure moved along [e] composes as before, for the tube
      and cap moved back along [e]. *)
  Lemma kan_transport_elv_fwd {Θ : Psh} {C C' : CodePsh U0 El0 (elements Θ)} (e : C = C')
    (K' : KanStr C) {k : nat} (x : GenEl (Γ := Θ) (cube (S k))) (xn : IsNaturalEl x)
    (r r' : dim_term k) (φ : DSieve (cube k)) (t : Tube C' x φ) (b : Cap C' x r)
    (a : PAgree (A := C') t b)
    (a' : PAgree (A := C) (transport (fun B => Tube B x φ) e^ t)
            (transport (fun B => Cap B x r) e^ b))
    (m : cart_cube) (f : hom m (cube (S k))) (h : ds_holds (cap_sieve k r') f)
    : elv ((kan_comp (transport KanStr e K') x xn r r' φ t b a).1 m f h)
      = elv ((kan_comp K' x xn r r' φ _ _ a').1 m f h).
  Proof.
    destruct e.
    exact (ap (fun z => elv (z.1 m f h)) (kan_comp_congr K' x xn xn r r' φ idpath idpath a a')).
  Qed.

  Context {Γ : Psh} (A : CodePsh U0 El0 (elements Γ)) (K : KanStr A).

  (** The map [y c → Γ] that [ρ] names. *)
  Local Notation pt ρ := (yoneda_inv cart_cube Γ _ ρ).

  (** * 1. Codes *)

  (** [(ŷρ; 1) : (Γ; A) → (y c; A[ŷρ])], a morphism of elements of the
      presheaf of types. *)
  Definition code_elem_mor (c : cart_cube) (ρ : Γ c)
    : hom ((Γ; A) : elements Ty) ((y c; hs_char_at Γ A c ρ) : elements Ty)
    := (pt ρ; idpath).

  Example code_elem_mor_kan (c : cart_cube) (ρ : Γ c)
    : kan_psh_mor U0 El0 (code_elem_mor c ρ) K = kan_subst (pt ρ) A K := idpath.

  (** [⌜A⌝ρ := (A[ŷρ]; K[ŷρ])]. *)
  Definition fib_code_at (c : cart_cube) (ρ : Γ c) : fib_ob U0 El0 c
    := (hs_char_at Γ A c ρ; kan_subst (pt ρ) A K).

  Example fib_code_at_ob (c : cart_cube) (ρ : Γ c) (m : cart_cube) (f : hom m c)
    : cpsh_ob (fib_code_at c ρ).1 (m; f) = cpsh_ob A (m; fmor Γ f ρ) := idpath.

  Lemma fib_code_natural {c d : cart_cube} (u : hom d c) (ρ : Γ c)
    : fib_mor U0 El0 u (fib_code_at c ρ) = fib_code_at d (fmor Γ u ρ).
  Proof.
    unshelve refine (path_sigma' _ (hs_char_natural U0 El0 cart_cube Γ A u ρ)^ _).
    change (kan_psh_mor U0 El0
              ((yoneda_mor cart_cube u; (hs_char_natural U0 El0 cart_cube Γ A u ρ)^)
                : hom ((y c; hs_char_at Γ A c ρ) : elements Ty)
                    ((y d; hs_char_at Γ A d (fmor Γ u ρ)) : elements Ty))
              (kan_psh_mor U0 El0 (code_elem_mor c ρ) K)
            = kan_psh_mor U0 El0 (code_elem_mor d (fmor Γ u ρ)) K).
    refine ((kan_psh_comp U0 El0 (code_elem_mor c ρ) _ K)^ @ _).
    apply (ap (fun s : hom ((Γ; A) : elements Ty)
                       ((y d; hs_char_at Γ A d (fmor Γ u ρ)) : elements Ty)
               => kan_psh_mor U0 El0 s K)).
    apply path_elem_mor. apply path_nattrans; intro e. apply path_forall; intro g.
    exact (ap10 (fmor_comp Γ u g) ρ).
  Qed.

  (** [⌜A⌝ : Γ → U]. *)
  Definition fib_code : NatTrans Γ F
    := Build_NatTrans _ _ Γ F fib_code_at
         (fun c d u => path_forall _ _ (fun ρ => (fib_code_natural u ρ)^)).

  Example fib_code_value (c : cart_cube) (ρ : Γ c)
    : fib_code c ρ = (hs_char_at Γ A c ρ; kan_subst (pt ρ) A K) := idpath.

  (** * 2. Decoding a code, as a type *)

  (** [El ⌜A⌝ = A]. *)
  Lemma fib_code_el : psh_ty_mor U0 El0 cart_cube fib_code E = A.
  Proof.
    refine (_ @ hs_unchar_char U0 El0 cart_cube Γ A).
    unshelve refine (path_codepsh U0 El0 (psh_ty_mor U0 El0 cart_cube fib_code E)
      (hs_unchar U0 El0 cart_cube Γ (hs_char U0 El0 cart_cube Γ A)) idpath _).
    intros a b f z. cbn [transport psh_ty_mor codepsh_pre cpsh_mor hs_unchar fib_el].
    match goal with |- transport _ _ (cpsh_mor _ ?f1 _) = cpsh_mor _ ?f2 _ =>
      exact (ap10 (ap (cpsh_mor (hs_el U0 El0 cart_cube)) (path_elem_mor _ f1 f2 idpath)) z) end.
  Qed.

  (** * 3. Decoding a code, with its Kan structure *)

  (** The decoding's Kan structure, moved along [El ⌜A⌝ = A], is [K]:
      along a line [x] of [Γ] it composes in [K] along [ŷ(x id) ∘ ι],
      which is [x]. *)
  Lemma fib_code_el_kan : transport KanStr fib_code_el (fib_decode_kan U0 El0 fib_code) = K.
  Proof.
    apply path_kanstr. intros n x xn r r' φ t b a m f h. apply elv_inj.
    unshelve refine (kan_transport_elv_fwd fib_code_el _ x xn r r' φ t b a _ m f h @ _).
    { exact (pagree_code U0 El0 fib_code_el^ a). }
    cbn [kan_comp kan_subst fib_decode_kan fib_el_kan pfam_pull pr1]. unfold fib_comp.
    match goal with |- elv ((transport _ ?P ?w).1 m f h) = _ =>
      refine (elv_pfam_line U0 El0 (C := E) P w m f h @ _) end.
    cbn [pfam_push pr1]. unfold fib_comp_point, fib_point_kan.
    match goal with
    | |- elv ((kan_comp (transport KanStr ?e^ ?K0) ?l ?ln ?r1 ?r2 ?φ1 ?t1 ?b1 ?a1).1 m f h) = _ =>
      unshelve refine (kan_transport_elv U0 El0 e K0 l ln r1 r2 φ1 t1 b1 a1 _ m f h @ _)
    end.
    { apply (pagree_code U0 El0). intros m0 f0 h0 h0'.
      exact (pagree_line U0 El0 (C := E)
               (fib_line_point U0 El0 (genel_push fib_code x) (isnaturalel_push fib_code xn))^
               (pagree_code U0 El0 fib_code_el^ a
                 : PAgree (A := E) (pfam_push fib_code E xn _) (pfam_push fib_code E xn _))
               m0 f0 h0 h0'). }
    unshelve refine (kan_comp_elv K (x := x) xn
                       (isnaturalel_push (pt (x (cube (S n)) (cat_id _))) (isnaturalel_id_line _))
                       (fun m0 f0 => (xn _ m0 f0 (cat_id _) @ ap (x m0) (id_right f0))^)
                       idpath idpath idpath t b a _ _ _ _ _ m f h h).
    all: intros m0 f0 h0 h'; cbn [pfam_push pfam_pull pr1];
      match goal with |- elv ((transport _ ?e ?w).1 m0 f0 h') = _ =>
        refine (elv_pfam_code U0 El0 e w m0 f0 h' @ _) end;
      cbn [pfam_pull pr1];
      match goal with |- elv ((transport _ ?P ?w).1 m0 f0 h') = _ =>
        refine (elv_pfam_line U0 El0 (C := E) P w m0 f0 h' @ _) end;
      cbn [pfam_push pr1];
      match goal with |- elv ((transport _ ?e ?w).1 m0 f0 h') = _ =>
        refine (elv_pfam_code U0 El0 e w m0 f0 h' @ _) end;
      exact (ap (fun z => elv (_ z)) (path_ishprop h' h0)).
  Qed.

  (** [El ⌜A⌝ = A] as small fibrant types over [Γ]. *)
  Theorem fib_el_code
    : ((psh_ty_mor U0 El0 cart_cube fib_code E; fib_decode_kan U0 El0 fib_code)
        : {B : CodePsh U0 El0 (elements Γ) & KanStr B})
      = (A; K).
  Proof. exact (path_sigma' _ fib_code_el fib_code_el_kan). Qed.

End FibCode.
