(** The code of a decoding. For [T : Γ → U] into the presheaf of small
    fibrant types, decoding [El T] with its Kan structure and coding
    the result gives [T] back, [⌜El T⌝ = T]. At [ρ : Γ c] the type of
    [⌜El T⌝ρ] is [El T] read along the map [ŷρ : y c → Γ], which is
    [(Tρ).1] by [hs_char_unchar_at], since [El T] is the generic small
    family along [T] with its Kan structure forgotten. Its Kan structure
    composes along a line [x] of [y c] in the point [T(ρ · x id)], which
    is [(Tρ)] restricted along [x id] by [T]'s naturality, so in [(Tρ).2]
    along [y (x id) ∘ ι], the line [x] itself. The comparison is by
    values, as in [FibCode].

    Original over FibCode, FibDecode, FibDecodeComp and FibUniverse,
    following Cohen, Coquand, Huber and Mörtberg, "Cubical type theory",
    TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section 8.2, page
    21 ("These operations satisfy [El⌜A⌝ = A] and [⌜El T⌝ = T]"). The
    source's equality is strict; here it is a path.

    Contents:
    1. The type of the code
    2. The Kan structure of the code
    3. The code of a decoding

    Layer: TypeTheory.
    Dependencies: FibCode, FibDecode, FibDecodeComp, FibUniverse,
    KanPiApp, KanSubst, KanStructure, KanFamily,
    PresheafUniverseClassify, PresheafUniverse, PresheafTypes,
    CubeSieve, CartesianCube; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve PresheafTypes PresheafUniverse
  PresheafUniverseClassify KanFamily KanStructure KanSubst KanPiApp FibUniverse FibDecodeComp
  FibDecode FibCode.

Section FibCodeDecode.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).
  Local Notation F := (fib_presheaf U0 El0).
  Local Notation E := (fib_el U0 El0).
  Local Notation hs_char_at := (hs_char_at U0 El0 cart_cube).

  Context {Γ : Psh} (T : NatTrans Γ F).

  (** [El T], and [T] with its Kan structures forgotten. *)
  Local Notation ET := (psh_ty_mor U0 El0 cart_cube T E).
  Local Notation τ := (nattrans_comp T (fib_fst U0 El0)).

  (** The map [y c → Γ] that [ρ] names. *)
  Local Notation pt ρ := (yoneda_inv cart_cube Γ _ ρ).

  (** * 1. The type of the code *)

  (** [El T] is the generic small family along [T] with its Kan
      structures forgotten. *)
  Lemma fib_decode_unchar : ET = hs_unchar U0 El0 cart_cube Γ τ.
  Proof.
    unshelve refine (path_codepsh U0 El0 ET (hs_unchar U0 El0 cart_cube Γ τ) idpath _).
    intros a b f z. cbn [transport psh_ty_mor codepsh_pre cpsh_mor hs_unchar fib_el].
    match goal with |- transport _ _ (cpsh_mor _ ?f1 _) = cpsh_mor _ ?f2 _ =>
      exact (ap10 (ap (cpsh_mor (hs_el U0 El0 cart_cube)) (path_elem_mor _ f1 f2 idpath)) z) end.
  Qed.

  (** [(El T)[ŷρ] = (Tρ).1]. *)
  Definition fib_decode_point_ty (c : cart_cube) (ρ : Γ c) : hs_char_at Γ ET c ρ = (T c ρ).1
    := ap (fun B => hs_char_at Γ B c ρ) fib_decode_unchar
       @ hs_char_unchar_at U0 El0 cart_cube Γ τ c ρ.

  Example fib_decode_point_ty_def (c : cart_cube) (ρ : Γ c)
    : fib_decode_point_ty c ρ
      = ap (fun B => hs_char_at Γ B c ρ) fib_decode_unchar
        @ hs_char_unchar_at U0 El0 cart_cube Γ τ c ρ
    := idpath.

  (** * 2. The Kan structure of the code *)

  (** The decoding's Kan structure read along [ŷρ], moved along
      [fib_decode_point_ty], is [(Tρ).2]. *)
  Lemma fib_decode_point_kan (c : cart_cube) (ρ : Γ c)
    : transport KanStr (fib_decode_point_ty c ρ) (kan_subst (pt ρ) ET (fib_decode_kan U0 El0 T))
      = (T c ρ).2.
  Proof.
    apply path_kanstr. intros n x xn r r' φ t b a m f h. apply elv_inj.
    unshelve refine (kan_transport_elv_fwd U0 El0 (fib_decode_point_ty c ρ) _ x xn r r' φ t b a
                       _ m f h @ _).
    { exact (pagree_code U0 El0 (fib_decode_point_ty c ρ)^ a). }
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
               (fib_line_point U0 El0 _ (isnaturalel_push T (isnaturalel_push (pt ρ) xn)))^
               (pagree_code U0 El0 (fib_decode_point_ty c ρ)^ a
                 : PAgree (A := E) (pfam_push T E _ (pfam_push _ ET xn _))
                     (pfam_push T E _ (pfam_push _ ET xn _)))
               m0 f0 h0 h0'). }
    (* The point of the line is [Tρ] restricted along [x id]. *)
    pose (u := x (cube (S n)) (cat_id (cube (S n)))).
    assert (Q : fib_mor U0 El0 u (T c ρ) = T (cube (S n)) (fmor Γ u ρ))
      by exact (ap10 (nt_natural T u) ρ)^.
    match goal with |- elv ((kan_comp _ _ _ _ _ _ ?t2 ?b2 ?a2).1 m f h) = _ =>
      unshelve refine (fib_point_comp_elv U0 El0 Q r r' φ
                         (transport (fun B => Tube B (id_line _) φ) (ap pr1 Q)^ t2)
                         (transport (fun B => Cap B (id_line _) r) (ap pr1 Q)^ b2)
                         (pagree_code U0 El0 (ap pr1 Q)^ a2) t2 b2 a2 _ _ m f h @ _) end.
    1, 2: intros m0 f0 h0 h'; refine (_ @ (elv_pfam_code U0 El0 _ _ m0 f0 h0)^);
      exact (ap (fun z => elv (_ z)) (path_ishprop _ _)).
    unshelve refine (kan_comp_elv (T c ρ).2 (x := x) xn
                       (isnaturalel_push (yoneda_mor cart_cube u) (isnaturalel_id_line _))
                       (fun m0 f0 => (xn _ m0 f0 (cat_id _) @ ap (x m0) (id_right f0))^)
                       idpath idpath idpath t b a _ _ _ _ _ m f h h).
    all: intros m0 f0 h0 h';
      repeat (cbn [pfam_push pfam_pull pr1]; first
        [ match goal with |- elv ((transport _ ?e ?w).1 m0 f0 h') = _ =>
            refine (elv_pfam_code U0 El0 e w m0 f0 h' @ _) end
        | match goal with |- elv ((transport _ ?P ?w).1 m0 f0 h') = _ =>
            refine (elv_pfam_line U0 El0 (C := E) P w m0 f0 h' @ _) end ]);
      exact (ap (fun z => elv (_ z)) (path_ishprop h' h0)).
  Qed.

  (** * 3. The code of a decoding *)

  (** [⌜El T⌝ = T]. *)
  Theorem fib_code_decode : fib_code U0 El0 ET (fib_decode_kan U0 El0 T) = T.
  Proof.
    apply path_nattrans; intro c. apply path_forall; intro ρ.
    exact (path_sigma' _ (fib_decode_point_ty c ρ) (fib_decode_point_kan c ρ)).
  Qed.

End FibCodeDecode.
