(** Kan structures are closed under Σ-types in the presheaf model of
    codes over cubical sets. A family of pairs over a line splits into its
    first components, a family of [A], and, once these agree with a family
    [F] of [A] defined everywhere, its second components, a family of [B]
    over the line [(x, F)] of the comprehension. The composite of a
    problem in [Σ(A, B)] pairs the filler [F] of the first components with
    the composite in [B] of the second components over [(x, F)]; it
    agrees with the tube and the cap because the filler does, and it is
    uniform because the filler and [B]'s composite are.

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Theorem 5.11, page 12 (the composite (5.19) composes the second
    components over the line [⟨p, fill e α₁ p φ f₁ a₁⟩]); Bezem, Coquand
    and Huber, "A model of type theory in cubical sets", TYPES 2013
    (LIPIcs 26, 2014), Theorem 6, page 120 (first fill in [A], then
    compose in [B] over the filler). Here the first component of the
    composite is the filler restricted to the face [z = r'].

    Contents:
    1. Lines of the comprehension
    2. Families of pairs
    3. The Kan structure on Σ

    Layer: TypeTheory.
    Dependencies: KanFill, KanSubst, KanStructure, KanFamily,
    PresheafSigma, PresheafLift, PresheafCwF, PresheafTypes,
    CubeCofibration, CubeSieve, CartesianCube; Categories Category,
    Functor, Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCwF PresheafLift PresheafSigma KanFamily KanStructure KanSubst KanFill.

Section KanSigma.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (sigc : forall u : U, (El u -> U) -> U)
    (El_sigc : forall (u : U) (b : El u -> U), El (sigc u b) <~> {x : El u & El (b x)}).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Context {Γ : Psh} (A : CodePsh U El (elements Γ))
    (B : CodePsh U El (elements (psh_ext U El cart_cube Γ A))).

  Local Notation Ext := (psh_ext U El cart_cube Γ A).
  Local Notation SAB := (psh_sig_ty U El cart_cube sigc El_sigc A B).

  (** * 1. Lines of the comprehension *)

  (** [f ↦ (x f, F f)], for a family [F] defined everywhere. *)
  Definition ext_line {c : cart_cube} {x : GenEl c} (F : PFam A x (ds_top c))
    : GenEl (Γ := Ext) c
    := fun m f => (x m f; F.1 m f idpath).

  Example ext_line_value {c : cart_cube} {x : GenEl c} (F : PFam A x (ds_top c))
    (m : cart_cube) (f : hom m c) : (ext_line F m f).1 = x m f := idpath.

  Lemma isnaturalel_ext {c : cart_cube} {x : GenEl c} (xn : IsNaturalEl x)
    (F : PFam A x (ds_top c)) : IsNaturalEl (ext_line F).
  Proof.
    intros m k g f. snapply path_sigma; [exact (xn m k g f) |].
    refine (cpsh_mor_along U El cart_cube A g (x m f) (xn m k g f) _ @ _).
    exact (F.2 m k g f _ idpath idpath _ idpath).
  Qed.

  (** * 2. Families of pairs *)

  (** [Σ(A, B)] acts on pairs by [(y, z) ↦ (A f y, B (f, y) z)]. *)
  Lemma el_sigc_mor (a b : elements Γ) (f : hom a b) (w : El (cpsh_ob SAB a))
    : El_sigc _ _ (cpsh_mor SAB f w) = psh_sig_act U El cart_cube A B f (El_sigc _ _ w).
  Proof. exact (eisretr (El_sigc _ _) _). Qed.

  Lemma sig_snd_path {X : Type} {P : X -> Type} {u v : sig P} (p : u = v)
    : u.2 = transport P (ap pr1 p)^ v.2.
  Proof. destruct p. reflexivity. Qed.

  Definition pfam_fst {c : cart_cube} {x : GenEl c} {S : DSieve c} (s : PFam SAB x S)
    : PFam A x S.
  Proof.
    exists (fun m f h => (El_sigc _ _ (s.1 m f h)).1).
    intros m k g f f' h h' e q.
    refine (_ @ ap (fun w => (El_sigc _ _ w).1) (s.2 m k g f f' h h' e q)).
    exact (ap pr1 (el_sigc_mor (m; x m f) (k; x k f') (g; e) (s.1 m f h)))^.
  Defined. (* data: the first components *)

  Example pfam_fst_value {c : cart_cube} {x : GenEl c} {S : DSieve c} (s : PFam SAB x S)
    (m : cart_cube) (f : hom m c) (h : ds_holds S f)
    : (pfam_fst s).1 m f h = (El_sigc _ _ (s.1 m f h)).1 := idpath.

  Lemma pagree_fst {c : cart_cube} {x : GenEl c} {S S' : DSieve c} {s : PFam SAB x S}
    {s' : PFam SAB x S'} (a : PAgree (A := SAB) s s')
    : PAgree (A := A) (pfam_fst s) (pfam_fst s').
  Proof. intros m f h h'. exact (ap (fun w => (El_sigc _ _ w).1) (a m f h h')). Qed.

  (** The second components of [s], over [(x, F)] where [F] agrees with
      the first components. *)
  Definition pfam_snd {c : cart_cube} {x : GenEl c} {S : DSieve c} (s : PFam SAB x S)
    {F : PFam A x (ds_top c)} (ag : PAgree (A := A) (pfam_fst s) F)
    : PFam B (ext_line F) S.
  Proof.
    exists (fun m f h => transport (fun y => El (cpsh_ob B (m; (x m f; y)))) (ag m f h idpath)
                           (El_sigc _ _ (s.1 m f h)).2).
    intros m k g f f' h h' e q.
    pose (y1 := (El_sigc _ _ (s.1 m f h)).1). pose (e1 := ap pr1 e).
    pose (P0 := (ap (El_sigc _ _) (s.2 m k g f f' h h' e1 q))^
                @ el_sigc_mor (m; x m f) (k; x k f') (g; e1) (s.1 m f h)).
    refine (_ @ ap (transport _ (ag k f' h' 1)) (sig_snd_path P0)^).
    refine (ap (cpsh_mor B _)
              (transport_compose (fun d => El (cpsh_ob B (m; d))) (fun y => (x m f; y)) _ _)
            @ _).
    refine (cpsh_mor_transport B g _ (ap (fun y => (x k f'; y)) ((ap pr1 P0)^ @ ag k f' h' 1))
              (psh_lift U El cart_cube A ((g; e1) : hom (m; x m f) (k; x k f')) y1).2 e _
            @ _).
    refine (_ @ (transport_compose (fun d => El (cpsh_ob B (k; d))) (fun y => (x k f'; y))
                   (ag k f' h' 1) _)^).
    refine (_ @ ap (transport (fun d : Ext k => El (cpsh_ob B (k; d)))
                      (ap (fun y => (x k f'; y)) (ag k f' h' 1)))
                  (transport_compose (fun d => El (cpsh_ob B (k; d))) (fun y => (x k f'; y))
                     _ _)^).
    exact (transport_point_any B idpath _ _ _ _).
  Defined. (* data: the second components *)

  Example pfam_snd_value {c : cart_cube} {x : GenEl c} {S : DSieve c} (s : PFam SAB x S)
    {F : PFam A x (ds_top c)} (ag : PAgree (A := A) (pfam_fst s) F) (m : cart_cube)
    (f : hom m c) (h : ds_holds S f)
    : (pfam_snd s ag).1 m f h
      = transport (fun y => El (cpsh_ob B (m; (x m f; y)))) (ag m f h idpath)
          (El_sigc _ _ (s.1 m f h)).2
    := idpath.

  (** [(F, c)]. *)
  Definition pfam_pair {c0 : cart_cube} {x : GenEl c0} {S : DSieve c0} (F : PFam A x (ds_top c0))
    (c : PFam B (ext_line F) S) : PFam SAB x S.
  Proof.
    exists (fun m f h => (El_sigc _ _)^-1 (F.1 m f idpath; c.1 m f h)).
    intros m k g f f' h h' e q.
    refine (ap (El_sigc _ _)^-1
              (ap (psh_sig_act U El cart_cube A B ((g; e) : hom (m; x m f) (k; x k f')))
                  (eisretr _ _) @ _)).
    pose (P1 := F.2 m k g f f' idpath idpath e q).
    snapply path_sigma; [exact P1 |].
    refine (transport_compose (fun d => El (cpsh_ob B (k; d))) (fun y => (x k f'; y)) _ _ @ _).
    refine (_ @ c.2 m k g f f' h h'
                  ((psh_lift U El cart_cube A ((g; e) : hom (m; x m f) (k; x k f'))
                      (F.1 m f idpath)).2 @ ap (fun y => (x k f'; y)) P1) q).
    exact (cpsh_mor_transport B g idpath _ _ _ _)^.
  Defined. (* data: the pairs *)

  Example pfam_pair_value {c0 : cart_cube} {x : GenEl c0} {S : DSieve c0}
    (F : PFam A x (ds_top c0)) (c : PFam B (ext_line F) S) (m : cart_cube) (f : hom m c0)
    (h : ds_holds S f)
    : El_sigc _ _ ((pfam_pair F c).1 m f h) = (F.1 m f idpath; c.1 m f h)
    := eisretr _ _.

  Lemma pagree_pair {c0 : cart_cube} {x : GenEl c0} {S S' : DSieve c0} (s : PFam SAB x S)
    {F : PFam A x (ds_top c0)} (ag : PAgree (A := A) (pfam_fst s) F)
    (c : PFam B (ext_line F) S') (ag2 : PAgree (A := B) (pfam_snd s ag) c)
    : PAgree (A := SAB) s (pfam_pair F c).
  Proof.
    intros m f h h'. refine ((eissect (El_sigc _ _) _)^ @ ap (El_sigc _ _)^-1 _).
    snapply path_sigma; [exact (ag m f h idpath) | exact (ag2 m f h h')].
  Qed.

  (** Second components of two pairs equal to one another, moved to a point. *)
  Lemma transport_snd_any {m : cart_cube} {γ : Γ m} {w w' : El (cpsh_ob SAB (m; γ))}
    (ew : w = w') {y y' : El (cpsh_ob A (m; γ))} (p : (El_sigc _ _ w).1 = y)
    (p' : (El_sigc _ _ w').1 = y') (p'' : y' = y)
    : transport (fun z => El (cpsh_ob B (m; (γ; z)))) p (El_sigc _ _ w).2
      = transport (fun d : Ext m => El (cpsh_ob B (m; d))) (ap (fun z => (γ; z)) p'')
          (transport (fun z => El (cpsh_ob B (m; (γ; z)))) p' (El_sigc _ _ w').2).
  Proof.
    destruct ew, p''. apply (ap (fun e => transport (fun z => El (cpsh_ob B (m; (γ; z)))) e _)).
    apply path_ishprop.
  Qed.

  (** * 3. The Kan structure on Σ *)

  Context (K1 : KanStr A) (K2 : KanStr B).

  Section Problem.

    Context {n : nat} (x : GenEl (cube (S n))) (xn : IsNaturalEl x) (r : dim_term n)
      (φ : DSieve (cube n)) (t : Tube SAB x φ) (b : Cap SAB x r) (a : PAgree (A := SAB) t b).

    (** The filler of the first components. *)
    Definition sig_fill : PFam A x (ds_top (cube (S n)))
      := kan_fill K1 x xn r φ (pfam_fst t) (pfam_fst b) (pagree_fst a).

    Example sig_fill_line (m : cart_cube) (f : hom m (cube (S n)))
      : ext_line sig_fill m f = (x m f; sig_fill.1 m f idpath) := idpath.

    Definition sig_tube2 : Tube B (ext_line sig_fill) φ
      := pfam_snd t (kan_fill_tube K1 x xn r φ (pfam_fst t) (pfam_fst b) (pagree_fst a)).

    Definition sig_cap2 : Cap B (ext_line sig_fill) r
      := pfam_snd b (kan_fill_cap K1 x xn r φ (pfam_fst t) (pfam_fst b) (pagree_fst a)).

    Lemma sig_agree2 : PAgree (A := B) sig_tube2 sig_cap2.
    Proof.
      intros m f h h'. cbn [sig_tube2 sig_cap2 pfam_snd pr1].
      refine (transport_snd_any (a m f h h') _ _ idpath).
    Qed.

    (** The composite: the filler on [z = r'], paired with the composite
        in [B] over [(x, filler)]. *)
    Definition sig_comp (r' : dim_term n) : Cap SAB x r'
      := pfam_pair sig_fill (kan_comp K2 (ext_line sig_fill) (isnaturalel_ext xn sig_fill) r r' φ
                               sig_tube2 sig_cap2 sig_agree2).

  End Problem.

  Lemma sig_comp_uniform {j n : nat} (h : hom (cube j) (cube n)) (x : GenEl (cube (S n)))
    (xn : IsNaturalEl x) (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube SAB x φ)
    (b : Cap SAB x r) (a : PAgree (A := SAB) t b)
    : sig_comp (genel_restrict (cube_lift h) x) (isnaturalel_restrict _ xn) (dim_subst r h)
        (ds_pull φ h) (tube_restrict (A := SAB) h t) (cap_restrict (A := SAB) h b)
        (pagree_tube_cap (A := SAB) h a) (dim_subst r' h)
      = cap_restrict (A := SAB) h (sig_comp x xn r φ t b a r').
  Proof.
    apply path_pfam. intros m f p.
    cbn [sig_comp pfam_pair cap_restrict pfam_mono pfam_restrict pr1].
    apply (ap (El_sigc _ _)^-1).
    pose (F := sig_fill x xn r φ t b a).
    pose (Fh := sig_fill (genel_restrict (cube_lift h) x) (isnaturalel_restrict _ xn)
                  (dim_subst r h) (ds_pull φ h) (tube_restrict (A := SAB) h t)
                  (cap_restrict (A := SAB) h b) (pagree_tube_cap (A := SAB) h a)).
    pose (pU := fun (m0 : cart_cube) (g : hom m0 (cube (S j))) =>
      pfam_ap_value (kan_fill_congr K1 (genel_restrict (cube_lift h) x)
         (isnaturalel_restrict _ xn) (isnaturalel_restrict _ xn) (dim_subst r h) (ds_pull φ h)
         (path_pfam (pfam_fst (tube_restrict (A := SAB) h t))
            (tube_restrict (A := A) h (pfam_fst t)) (fun _ _ _ => idpath))
         (path_pfam (pfam_fst (cap_restrict (A := SAB) h b))
            (cap_restrict (A := A) h (pfam_fst b)) (fun _ _ _ => idpath))
         (pagree_fst (pagree_tube_cap (A := SAB) h a))
         (pagree_tube_cap (A := A) h (pagree_fst a))) m0 g idpath
      @ kan_fill_uniform K1 h x xn r φ (pfam_fst t) (pfam_fst b) (pagree_fst a) m0 g idpath
          idpath
      : Fh.1 m0 g idpath = F.1 m0 (cat_comp g (cube_lift h)) idpath).
    snapply path_sigma; [exact (pU m f) |].
    pose (U2 := kan_comp_uniform K2 h (ext_line F) (isnaturalel_ext xn F) r r' φ
                  (sig_tube2 x xn r φ t b a) (sig_cap2 x xn r φ t b a)
                  (sig_agree2 x xn r φ t b a)).
    assert (pt : forall m0 g h0 h',
      (sig_tube2 _ _ _ _ (tube_restrict (A := SAB) h t) (cap_restrict (A := SAB) h b)
         (pagree_tube_cap (A := SAB) h a)).1 m0 g h'
      = transport (fun d : Ext m0 => El (cpsh_ob B (m0; d)))
          (ap (fun z => (x m0 (cat_comp g (cube_lift h)); z)) (pU m0 g)^)
          ((tube_restrict (A := B) h (sig_tube2 x xn r φ t b a)).1 m0 g h0)).
    { intros m0 g h0 h'.
      exact (transport_snd_any (ap (t.1 m0 _) (path_ishprop _ _)) _ _ (pU m0 g)^). }
    assert (pb : forall m0 g h0 h',
      (sig_cap2 _ _ _ _ (tube_restrict (A := SAB) h t) (cap_restrict (A := SAB) h b)
         (pagree_tube_cap (A := SAB) h a)).1 m0 g h'
      = transport (fun d : Ext m0 => El (cpsh_ob B (m0; d)))
          (ap (fun z => (x m0 (cat_comp g (cube_lift h)); z)) (pU m0 g)^)
          ((cap_restrict (A := B) h (sig_cap2 x xn r φ t b a)).1 m0 g h0)).
    { intros m0 g h0 h'.
      exact (transport_snd_any (ap (b.1 m0 _) (path_ishprop _ _)) _ _ (pU m0 g)^). }
    refine (ap (transport _ (pU m f))
              (kan_comp_shift K2 (isnaturalel_restrict (cube_lift h) (isnaturalel_ext xn F))
                 (isnaturalel_ext (isnaturalel_restrict _ xn) Fh)
                 (fun m0 g => ap (fun z => (x m0 (cat_comp g (cube_lift h)); z)) (pU m0 g)^)
                 idpath (idpath (dim_subst r' h)) idpath
                 (tube_restrict (A := B) h (sig_tube2 x xn r φ t b a))
                 (cap_restrict (A := B) h (sig_cap2 x xn r φ t b a))
                 (pagree_tube_cap (A := B) h (sig_agree2 x xn r φ t b a))
                 _ _ (sig_agree2 _ _ _ _ (tube_restrict (A := SAB) h t)
                        (cap_restrict (A := SAB) h b) (pagree_tube_cap (A := SAB) h a))
                 pt pb m f p p
               @ ap (transport (fun d : Ext m => El (cpsh_ob B (m; d))) _)
                   (pfam_ap_value (A := B) U2 m f p)) @ _).
    refine (transport_compose (fun d : Ext m => El (cpsh_ob B (m; d)))
              (fun z => (x m (cat_comp f (cube_lift h)); z)) _ _ @ _).
    exact (transport_point_any B _ _ idpath idpath _).
  Qed.

  Definition kan_sigma : KanStr SAB.
  Proof.
    snapply Build_KanStr.
    - intros n x xn r r' φ t b a. exact (sig_comp x xn r φ t b a r').
    - intros n x xn r r' φ t b a.
      exact (pagree_pair t _ _ (kan_comp_tube K2 _ _ r r' φ _ _ (sig_agree2 x xn r φ t b a))).
    - intros n x xn r r' φ t b a.
      exact (pagree_pair b _ _ (kan_comp_cap K2 _ _ r r' φ _ _ (sig_agree2 x xn r φ t b a))).
    - intros j n h x xn r r' φ t b a. exact (sig_comp_uniform h x xn r r' φ t b a).
  Defined. (* data: the composite is computed with *)

  (** The composite of pairs is the filler of the first components paired
      with the composite of the second components. *)
  Example kan_sigma_value {n : nat} (x : GenEl (cube (S n))) (xn : IsNaturalEl x)
    (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube SAB x φ) (b : Cap SAB x r)
    (a : PAgree (A := SAB) t b) (m : cart_cube) (f : hom m (cube (S n)))
    (p : ds_holds (cap_sieve n r') f)
    : El_sigc _ _ ((kan_comp kan_sigma x xn r r' φ t b a).1 m f p)
      = ((sig_fill x xn r φ t b a).1 m f idpath;
         (kan_comp K2 (ext_line (sig_fill x xn r φ t b a))
            (isnaturalel_ext xn (sig_fill x xn r φ t b a)) r r' φ (sig_tube2 x xn r φ t b a)
            (sig_cap2 x xn r φ t b a) (sig_agree2 x xn r φ t b a)).1 m f p)
    := eisretr _ _.

End KanSigma.

Arguments ext_line {_ U El Γ A c x} F m f.
Arguments isnaturalel_ext {_ U El Γ A c x} xn F _ _ _ _.
Arguments el_sigc_mor {_ U El} sigc El_sigc {Γ} A B a b f w.
Arguments pfam_fst {_ U El} sigc El_sigc {Γ A B c x S} s.
Arguments pagree_fst {_ U El} sigc El_sigc {Γ A B c x S S' s s'} a _ _ _ _.
Arguments pfam_snd {_ U El} sigc El_sigc {Γ A B c x S} s {F} ag.
Arguments pfam_pair {_ U El} sigc El_sigc {Γ A B c0 x S} F c.
Arguments pagree_pair {_ U El} sigc El_sigc {Γ A B c0 x S S'} s {F} ag c ag2 _ _ _ _.
Arguments sig_fill {_ U El} sigc El_sigc {Γ A B} K1 {n} x xn r φ t b a.
Arguments sig_comp {_ U El} sigc El_sigc {Γ A B} K1 K2 {n} x xn r φ t b a r'.
Arguments kan_sigma {_ U El} sigc El_sigc {Γ A B} K1 K2.
