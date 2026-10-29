(** The composite of the generic small fibrant family. A small fibrant
    type [Y] at [[n]] names a map [y [n] → U], along which the generic
    family [E] is [Y]'s own type ([fib_el_point]), so [Y]'s Kan
    structure is one on [E] there ([fib_point_kan]). A natural line [x]
    of the universe at [[n + 1]] is the identity line of [y [n + 1]]
    read along the map that its point [X := x id] names
    ([fib_line_point]). A problem over [x] is moved to that line and
    composed in [X]'s structure, and the composite moved back; it agrees
    with the tube and with the cap because the moves keep every value.

    Original over FibUniverse and PresheafUniverseClassify, following
    Cohen, Coquand, Huber and Mörtberg, "Cubical type theory", TYPES
    2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section 8.2, page 21:
    decoding [(El T)ρ = (Tρ) id_I] "and likewise for the composition
    structure". The source gives no construction; this one is
    [KanSubst]'s along the map a point names, with the line moved to
    the identity line.

    Contents:
    1. The generic family at a point
    2. A line is the line of its point
    3. The composite

    Layer: TypeTheory.
    Dependencies: FibUniverse, KanPiApp, KanCwF, KanSubst, KanStructure,
    KanFamily, PresheafUniverseClassify, PresheafUniverse, PresheafTypes,
    CubeCofibration, CubeSieve, CartesianCube; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, Yoneda; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafUniverse PresheafUniverseClassify KanFamily KanStructure KanSubst KanCwF KanPiApp
  FibUniverse.

Section FibDecodeComp.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).
  Local Notation F := (fib_presheaf U0 El0).
  Local Notation E := (fib_el U0 El0).

  (** * 1. The generic family at a point *)

  (** The map [y c → U] that a small fibrant type [Y] names. *)
  Local Notation pt Y := (yoneda_inv cart_cube F _ Y).

  (** [E] along [Y]'s map is [Y]'s type. *)
  Lemma fib_el_point {c : cart_cube} (Y : fib_ob U0 El0 c)
    : psh_ty_mor U0 El0 cart_cube (pt Y) E = Y.1.
  Proof.
    refine (_ @ hs_unchar_char U0 El0 cart_cube (y c) Y.1).
    unshelve refine (path_codepsh U0 El0 (psh_ty_mor U0 El0 cart_cube (pt Y) E)
      (hs_unchar U0 El0 cart_cube (y c) (hs_char U0 El0 cart_cube (y c) Y.1)) idpath _).
    intros a b f z. cbn [transport psh_ty_mor codepsh_pre cpsh_mor hs_unchar fib_el].
    match goal with |- transport _ _ (cpsh_mor _ ?f1 _) = cpsh_mor _ ?f2 _ =>
      exact (ap10 (ap (cpsh_mor (hs_el U0 El0 cart_cube)) (path_elem_mor _ f1 f2 idpath)) z) end.
  Qed.

  (** [Y]'s Kan structure on [E] along [Y]'s map. *)
  Definition fib_point_kan {c : cart_cube} (Y : fib_ob U0 El0 c)
    : KanStr (psh_ty_mor U0 El0 cart_cube (pt Y) E)
    := transport KanStr (fib_el_point Y)^ Y.2.

  Example fib_point_kan_def {c : cart_cube} (Y : fib_ob U0 El0 c)
    : fib_point_kan Y = transport KanStr (fib_el_point Y)^ Y.2 := idpath.

  (** * 2. A line is the line of its point *)

  (** The identity line of [y c], [f ↦ f]. *)
  Definition id_line (c : cart_cube) : GenEl (Γ := y c) c := fun m f => f.

  Example id_line_value (c m : cart_cube) (f : hom m c) : id_line c m f = f := idpath.

  Lemma isnaturalel_id_line (c : cart_cube) : IsNaturalEl (id_line c).
  Proof. intros m k g f. reflexivity. Qed.

  (** A natural line [x] is [x id] along [y c → U], read on the identity line. *)
  Lemma fib_line_point {c : cart_cube} (x : GenEl (Γ := F) c) (xn : IsNaturalEl x)
    : genel_push (pt (x c (cat_id c))) (id_line c) = x.
  Proof.
    apply path_forall; intro m. apply path_forall; intro f.
    exact (xn c m f (cat_id c) @ ap (x m) (id_right f)).
  Qed.

  Lemma pagree_line {Θ : Psh} {C : CodePsh U0 El0 (elements Θ)} {c : cart_cube}
    {x x' : GenEl (Γ := Θ) c} (P : x = x') {S S' : DSieve c} {t : PFam C x S} {b : PFam C x S'}
    (a : PAgree t b)
    : PAgree (transport (fun z => PFam C z S) P t) (transport (fun z => PFam C z S') P b).
  Proof. destruct P. exact a. Qed.

  Lemma elv_pfam_line {Θ : Psh} {C : CodePsh U0 El0 (elements Θ)} {c : cart_cube}
    {x x' : GenEl (Γ := Θ) c} (P : x = x') {S : DSieve c} (t : PFam C x S) (m : cart_cube)
    (f : hom m c) (h : ds_holds S f)
    : elv ((transport (fun z => PFam C z S) P t).1 m f h) = elv (t.1 m f h).
  Proof. destruct P. reflexivity. Qed.

  Lemma elv_pfam_code {Θ : Psh} {C C' : CodePsh U0 El0 (elements Θ)} (e : C = C')
    {c : cart_cube} {x : GenEl (Γ := Θ) c} {S : DSieve c} (t : PFam C x S) (m : cart_cube)
    (f : hom m c) (h : ds_holds S f)
    : elv ((transport (fun B => PFam B x S) e t).1 m f h) = elv (t.1 m f h).
  Proof. destruct e. reflexivity. Qed.

  Lemma pagree_code {Θ : Psh} {C C' : CodePsh U0 El0 (elements Θ)} (e : C = C')
    {c : cart_cube} {x : GenEl (Γ := Θ) c} {S S' : DSieve c} {t : PFam C x S}
    {b : PFam C x S'} (a : PAgree t b)
    : PAgree (transport (fun B => PFam B x S) e t) (transport (fun B => PFam B x S') e b).
  Proof. destruct e. exact a. Qed.

  (** The values of a family moved to a line along [P], read along [σ]
      and moved along [e], are its own. *)
  Lemma elv_pull_moved {Θ Δ : Psh} (σ : NatTrans Δ Θ) {C : CodePsh U0 El0 (elements Θ)}
    {D : CodePsh U0 El0 (elements Δ)} (e : psh_ty_mor U0 El0 cart_cube σ C = D) {c : cart_cube}
    {x : GenEl (Γ := Δ) c} {x' : GenEl (Γ := Θ) c} (P : x' = genel_push σ x) {S : DSieve c}
    (t : PFam C x' S) (m : cart_cube) (f : hom m c) (h : ds_holds S f)
    : elv ((transport (fun B => PFam B x S) e
              (pfam_pull σ C (transport (fun z => PFam C z S) P t))).1 m f h)
      = elv (t.1 m f h).
  Proof. destruct e. exact (elv_pfam_line P t m f h). Qed.

  (** A Kan structure moved back along [e] composes as before, for the
      tube and cap moved along [e]. *)
  Lemma kan_transport_elv {Θ : Psh} {C' C : CodePsh U0 El0 (elements Θ)} (e : C' = C)
    (K : KanStr C) {k : nat} (x : GenEl (Γ := Θ) (cube (S k))) (xn : IsNaturalEl x)
    (r r' : dim_term k) (φ : DSieve (cube k)) (t : Tube C' x φ) (b : Cap C' x r)
    (a : PAgree (A := C') t b)
    (a' : PAgree (A := C) (transport (fun B => Tube B x φ) e t)
            (transport (fun B => Cap B x r) e b))
    (m : cart_cube) (f : hom m (cube (S k))) (h : ds_holds (cap_sieve k r') f)
    : elv ((kan_comp (transport KanStr e^ K) x xn r r' φ t b a).1 m f h)
      = elv ((kan_comp K x xn r r' φ _ _ a').1 m f h).
  Proof.
    destruct e.
    exact (ap (fun z => elv (z.1 m f h)) (kan_comp_congr K x xn xn r r' φ idpath idpath a a')).
  Qed.

  (** Composites of equal small fibrant types on the identity line,
      for tubes and caps with equal values. *)
  Lemma fib_point_comp_elv {k : nat} {Y Y' : fib_ob U0 El0 (cube (S k))} (Q : Y = Y')
    (r r' : dim_term k) (φ : DSieve (cube k))
    (t1 : Tube Y.1 (id_line _) φ) (b1 : Cap Y.1 (id_line _) r) (a1 : PAgree (A := Y.1) t1 b1)
    (t2 : Tube Y'.1 (id_line _) φ) (b2 : Cap Y'.1 (id_line _) r) (a2 : PAgree (A := Y'.1) t2 b2)
    (pt : forall m f h h', elv (t2.1 m f h') = elv (t1.1 m f h))
    (pb : forall m f h h', elv (b2.1 m f h') = elv (b1.1 m f h))
    (m : cart_cube) (f : hom m (cube (S k))) (h : ds_holds (cap_sieve k r') f)
    : elv ((kan_comp Y'.2 (id_line _) (isnaturalel_id_line _) r r' φ t2 b2 a2).1 m f h)
      = elv ((kan_comp Y.2 (id_line _) (isnaturalel_id_line _) r r' φ t1 b1 a1).1 m f h).
  Proof.
    destruct Q.
    exact (kan_comp_elv Y.2 (isnaturalel_id_line _) (isnaturalel_id_line _) (fun _ _ => idpath)
             idpath idpath idpath t1 b1 a1 t2 b2 a2 pt pb m f h h).
  Qed.

  (** * 3. The composite *)

  Section Composite.

    Context {n : nat} (x : GenEl (Γ := F) (cube (S n))) (xn : IsNaturalEl x)
      (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube E x φ) (b : Cap E x r)
      (a : PAgree (A := E) t b).

    Local Notation X := (x (cube (S n)) (cat_id (cube (S n)))).
    Local Notation P := (fib_line_point x xn).
    Local Notation ι := (id_line (cube (S n))).
    Local Notation ιn := (isnaturalel_id_line (cube (S n))).

    (** The tube and cap read on the identity line. *)
    Local Notation tP := (pfam_pull (pt X) E (transport (fun z => Tube E z φ) P^ t)).
    Local Notation bP := (pfam_pull (pt X) E (transport (fun z => Cap E z r) P^ b)).

    Definition fib_comp_point : Cap (psh_ty_mor U0 El0 cart_cube (pt X) E) ι r'
      := kan_comp (fib_point_kan X) ι ιn r r' φ tP bP (pagree_line P^ a).

    Definition fib_comp : Cap E x r'
      := transport (fun z => Cap E z r') P (pfam_push (pt X) E ιn fib_comp_point).

    Example fib_comp_point_def
      : fib_comp_point = kan_comp (fib_point_kan X) ι ιn r r' φ tP bP (pagree_line P^ a)
      := idpath.

    Lemma fib_comp_tube : PAgree (A := E) t fib_comp.
    Proof.
      intros m f h h'. apply elv_inj. unfold fib_comp.
      refine ((elv_pfam_line P^ t m f h)^ @ _ @ (elv_pfam_line P _ m f h')^). apply ap.
      exact (kan_comp_tube (fib_point_kan X) ι ιn r r' φ tP bP (pagree_line P^ a) m f h h').
    Qed.

    Lemma fib_comp_cap : PAgree (A := E) b fib_comp.
    Proof.
      intros m f h h'. apply elv_inj. unfold fib_comp.
      refine ((elv_pfam_line P^ b m f h)^ @ _ @ (elv_pfam_line P _ m f h')^). apply ap.
      exact (kan_comp_cap (fib_point_kan X) ι ιn r r' φ tP bP (pagree_line P^ a) m f h h').
    Qed.

  End Composite.

End FibDecodeComp.
