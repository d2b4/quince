(** Decoding in the universe of small fibrant types. The composite of
    [FibDecodeComp] is uniform: restricting a problem over a line [x]
    along [h] moves its point [X] to [X] restricted along [h ⊕ 1], whose
    Kan structure is [X]'s substituted along [y (h ⊕ 1)], so both
    composites are [X]'s on the identity line restricted along [h ⊕ 1],
    by [X]'s own uniformity; they are compared by their values. The
    generic family is then fibrant, and so is [El T] for every
    [T : Γ → U], by substitution.

    Original over FibDecodeComp, following Cohen, Coquand, Huber and
    Mörtberg, "Cubical type theory", TYPES 2015 (LIPIcs 69, 2018),
    arXiv 1611.02108v1, section 8.2, page 21: "For [T ∈ Ter(Γ; U)] we
    can define decoding [El T ∈ FTy₀(Γ)] by [(El T)ρ = (Tρ) id_I] and
    likewise for the composition structure."

    Contents:
    1. Uniformity
    2. The Kan structure of the generic family

    Layer: TypeTheory.
    Dependencies: FibDecodeComp, FibUniverse, KanPiApp, KanSubst,
    KanStructure, KanFamily, PresheafTypes, CubeCofibration, CubeSieve,
    CartesianCube; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanSubst KanPiApp FibUniverse FibDecodeComp.

Section FibDecode.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).
  Local Notation F := (fib_presheaf U0 El0).
  Local Notation E := (fib_el U0 El0).
  Local Notation pt Y := (yoneda_inv cart_cube F _ Y).
  Local Notation fib_el_point := (FibDecodeComp.fib_el_point U0 El0).
  Local Notation fib_point_kan := (FibDecodeComp.fib_point_kan U0 El0).
  Local Notation fib_line_point := (FibDecodeComp.fib_line_point U0 El0).
  Local Notation pagree_line := (FibDecodeComp.pagree_line U0 El0).
  Local Notation elv_pfam_line := (FibDecodeComp.elv_pfam_line U0 El0).
  Local Notation elv_pfam_code := (FibDecodeComp.elv_pfam_code U0 El0).
  Local Notation pagree_code := (FibDecodeComp.pagree_code U0 El0).
  Local Notation elv_pull_moved := (FibDecodeComp.elv_pull_moved U0 El0).
  Local Notation kan_transport_elv := (FibDecodeComp.kan_transport_elv U0 El0).
  Local Notation fib_point_comp_elv := (FibDecodeComp.fib_point_comp_elv U0 El0).
  Local Notation fib_comp := (FibDecodeComp.fib_comp U0 El0).
  Local Notation fib_comp_point := (FibDecodeComp.fib_comp_point U0 El0).
  Local Notation fib_comp_tube := (FibDecodeComp.fib_comp_tube U0 El0).
  Local Notation fib_comp_cap := (FibDecodeComp.fib_comp_cap U0 El0).

  (** * 1. Uniformity *)

  Lemma fib_comp_uniform (j n : nat) (h : hom (cube j) (cube n)) (x : GenEl (Γ := F) (cube (S n)))
    (xn : IsNaturalEl x) (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube E x φ)
    (b : Cap E x r) (a : PAgree (A := E) t b)
    : fib_comp (genel_restrict (cube_lift h) x) (isnaturalel_restrict _ xn)
        (dim_subst r h) (dim_subst r' h) (ds_pull φ h) (tube_restrict h t) (cap_restrict h b)
        (pagree_tube_cap h a)
      = cap_restrict h (fib_comp x xn r r' φ t b a).
  Proof.
    apply path_pfam; intros m f p. apply elv_inj.
    unfold fib_comp at 1. refine (elv_pfam_line _ _ m f p @ _).
    cbn [pfam_push pr1]. unfold fib_comp_point, fib_point_kan.
    unshelve refine (kan_transport_elv (fib_el_point _) _ (id_line (cube (S j)))
                       (isnaturalel_id_line _) _ _ _ _ _ _ _ m f p @ _).
    { apply pagree_code. intros m0 f0 h0 h0'.
      exact (pagree_line (fib_line_point (genel_restrict (cube_lift h) x)
               (isnaturalel_restrict _ xn))^ (pagree_tube_cap h a) m0 f0 h0 h0'). }
    pose (Xn := x (cube (S n)) (cat_id (cube (S n)))).
    pose (tPn := pfam_pull (pt Xn) E (transport (fun z => Tube E z φ) (fib_line_point x xn)^ t)).
    pose (bPn := pfam_pull (pt Xn) E (transport (fun z => Cap E z r) (fib_line_point x xn)^ b)).
    pose (aPn := pagree_line (fib_line_point x xn)^ a
                 : PAgree (A := psh_ty_mor U0 El0 cart_cube (pt Xn) E) tPn bPn).
    pose (T1 := pfam_pull (yoneda_mor cart_cube (cube_lift h)) Xn.1
                  (transport (fun B => Tube B (genel_restrict (cube_lift h) (id_line (cube (S n))))
                                         (ds_pull φ h))
                     (fib_el_point Xn) (tube_restrict h tPn))).
    pose (B1 := pfam_pull (yoneda_mor cart_cube (cube_lift h)) Xn.1
                  (transport (fun B => Cap B (genel_restrict (cube_lift h) (id_line (cube (S n))))
                                         (dim_subst r h))
                     (fib_el_point Xn) (cap_restrict h bPn))).
    pose (A1 := pagree_code (fib_el_point Xn) (pagree_tube_cap h aPn)
                : PAgree (A := (fib_mor U0 El0 (cube_lift h) Xn).1) T1 B1).
    assert (Q : fib_mor U0 El0 (cube_lift h) Xn
                = x (cube (S j)) (cat_comp (cat_id (cube (S j))) (cube_lift h))).
    { exact (xn _ _ (cube_lift h) _ @ ap (x _) (id_right _ @ (id_left _)^)). }
    unshelve refine (fib_point_comp_elv Q _ _ _ T1 B1 A1 _ _ _ _ _ m f p @ _).
    1: { intros m0 f0 h0 h'. refine (elv_pull_moved _ _ _ _ m0 f0 h' @ _).
         subst T1. cbn [pfam_pull pr1].
         refine (_ @ (elv_pfam_code (fib_el_point Xn) (tube_restrict h tPn) m0 f0 h0)^).
         refine (ap (fun z => elv ((tube_restrict h t).1 m0 f0 z)) (path_ishprop h' h0) @ _).
         exact (elv_pfam_line (fib_line_point x xn)^ t m0 _ _)^. }
    1: { intros m0 f0 h0 h'. refine (elv_pull_moved _ _ _ _ m0 f0 h' @ _).
         subst B1. cbn [pfam_pull pr1].
         refine (_ @ (elv_pfam_code (fib_el_point Xn) (cap_restrict h bPn) m0 f0 h0)^).
         refine (ap (fun z => elv ((cap_restrict h b).1 m0 f0 z)) (path_ishprop h' h0) @ _).
         exact (elv_pfam_line (fib_line_point x xn)^ b m0 _ _)^. }
    pose (A2 := pagree_code (fib_el_point Xn) (pagree_tube_cap h aPn)
                : PAgree (A := Xn.1) (transport (fun B => Tube B _ (ds_pull φ h)) (fib_el_point Xn)
                                        (tube_restrict h tPn))
                    (transport (fun B => Cap B _ (dim_subst r h)) (fib_el_point Xn)
                       (cap_restrict h bPn))).
    refine (_ @ (kan_transport_elv (fib_el_point Xn) Xn.2 _
                   (isnaturalel_restrict (cube_lift h) (isnaturalel_id_line _)) _ _ _
                   (tube_restrict h tPn) (cap_restrict h bPn) (pagree_tube_cap h aPn) A2 m f p)^
              @ ap (fun c => elv (c.1 m f p))
                  (kan_comp_uniform (fib_point_kan Xn) h (id_line _) (isnaturalel_id_line _)
                     r r' φ tPn bPn aPn)
              @ (elv_pfam_line (fib_line_point x xn)
                   (pfam_push (pt Xn) E (isnaturalel_id_line _) (fib_comp_point x xn r r' φ t b a))
                   m (cat_comp f (cube_lift h)) _)^).
    unshelve refine (kan_comp_elv Xn.2 _ _ (fun _ _ => idpath) idpath idpath idpath _ _ A2 _ _ _
                       _ _ m f p p).
    - intros m0 f0 h0 h'. exact (ap (fun z => elv (T1.1 m0 f0 z)) (path_ishprop h' h0)).
    - intros m0 f0 h0 h'. exact (ap (fun z => elv (B1.1 m0 f0 z)) (path_ishprop h' h0)).
  Qed.

  (** * 2. The Kan structure of the generic family *)

  Definition fib_el_kan : KanStr E
    := Build_KanStr (fun n => @FibDecodeComp.fib_comp _ U0 El0 n)
         (fun n => @FibDecodeComp.fib_comp_tube _ U0 El0 n)
         (fun n => @FibDecodeComp.fib_comp_cap _ U0 El0 n) fib_comp_uniform.

  Example fib_el_kan_value {n : nat} (x : GenEl (Γ := F) (cube (S n))) (xn : IsNaturalEl x)
    (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube E x φ) (b : Cap E x r)
    (a : PAgree (A := E) t b)
    : kan_comp fib_el_kan x xn r r' φ t b a = fib_comp x xn r r' φ t b a := idpath.

  (** [El T], the generic family along [T : Γ → U], is fibrant. *)
  Definition fib_decode_kan {Γ : Psh} (T : NatTrans Γ F)
    : KanStr (psh_ty_mor U0 El0 cart_cube T E)
    := kan_subst T E fib_el_kan.

  Example fib_decode_ob {Γ : Psh} (T : NatTrans Γ F) (c : cart_cube) (ρ : Γ c)
    : cpsh_ob (psh_ty_mor U0 El0 cart_cube T E) (c; ρ) = cpsh_ob (T c ρ).1 (c; cat_id c)
    := idpath.

End FibDecode.
