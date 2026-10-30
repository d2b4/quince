(** Equivalence structures carried along paths. An equivalence
    structure of [w : X → Y] carried along paths [X = X'] and [Y = Y']
    is one of the map carried along them
    ([CpshMapJoin.cpshmap_transport]), and along a path of maps [w = w']
    one of [w']. Its extension and path have the values of the original
    structure at the inputs carried back, compared as pairs of a code
    and an element ([KanPiApp.elv]).

    Original over GlueEquivStr and CpshMapJoin, for the equivalence
    structures of the universe's composite of Angiuli, Brunerie,
    Coquand, Harper, Hou and Licata, "Syntax and models of Cartesian
    cubical type theory", MSCS 31(4) (2021), section 2.12, page 450.

    Contents:
    1. Along paths of types
    2. Along a path of maps

    Layer: TypeTheory.
    Dependencies: CpshMapJoin, GlueEquivStr, KanPiApp, KanFamily,
    KanStructure, PresheafPartialMap, CubeCofibration, CubeSieve,
    CartesianCube, PresheafTypes; Categories Category, Functor, Presheaf,
    Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanPiApp PresheafPartialMap GlueEquivStr CpshMapJoin.

Section EquivStrTransport.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation wk x := (genel_restrict (cube_wk _) x).
  Local Notation elv := (elv (U := U0) (El := El0)).
  Local Notation tr_w := (cpshmap_transport U0 El0).

  (** * 1. Along paths of types *)

  Lemma elv_pfam_ty {Θ : Psh} {Z Z' : CodePsh U0 El0 (elements Θ)} (eZ : Z = Z') {c : cart_cube}
    {x : GenEl (Γ := Θ) c} {S : DSieve c} (t : PFam Z x S) (m : cart_cube) (f : hom m c)
    (h : ds_holds S f)
    : elv ((transport (fun W => PFam W x S) eZ t).1 m f h) = elv (t.1 m f h).
  Proof. destruct eZ. reflexivity. Qed.

  Lemma fibre_tr {Δ : Psh} {X X' Y Y' : CodePsh U0 El0 (elements Δ)} (eX : X = X') (eY : Y = Y')
    (w : CpshMap U0 El0 X Y) {n : nat} {x : GenEl (cube n)} {ψ : DSieve (cube n)}
    (b : PFam Y' x (ds_top (cube n))) (a : PFam X' x ψ) (ω : Tube Y' (wk x) ψ)
    (e : IsFibrePath (tr_w eX eY w) b a ω)
    : IsFibrePath w (transport (fun W => PFam W x _) eY^ b) (transport (fun W => PFam W x ψ) eX^ a)
        (transport (fun W => Tube W (wk x) ψ) eY^ ω).
  Proof. destruct eX, eY. exact e. Qed.

  (** [E] carried along [eX : X = X'] and [eY : Y = Y']. *)
  Definition equivstr_transport {Δ : Psh} {X X' Y Y' : CodePsh U0 El0 (elements Δ)}
    (eX : X = X') (eY : Y = Y') {w : CpshMap U0 El0 X Y} (E : EquivStr w)
    : EquivStr (tr_w eX eY w).
  Proof. destruct eX, eY. exact E. Defined. (* data: the carried structure is computed with *)

  Example equivstr_transport_idpath {Δ : Psh} {X Y : CodePsh U0 El0 (elements Δ)}
    {w : CpshMap U0 El0 X Y} (E : EquivStr w) : equivstr_transport idpath idpath E = E
    := idpath.

  Lemma elv_eqv_el_transport {Δ : Psh} {X X' Y Y' : CodePsh U0 El0 (elements Δ)}
    (eX : X = X') (eY : Y = Y') {w : CpshMap U0 El0 X Y} (E : EquivStr w) {n : nat}
    (x : GenEl (cube n)) (xn : IsNaturalEl x) (ψ : DSieve (cube n))
    (b : PFam Y' x (ds_top (cube n))) (a : PFam X' x ψ) (ω : Tube Y' (wk x) ψ)
    (e : IsFibrePath (tr_w eX eY w) b a ω) (m : cart_cube) (f : hom m (cube n))
    (u : ds_holds (ds_top (cube n)) f)
    : elv ((eqv_el (equivstr_transport eX eY E) x xn ψ b a ω e).1 m f u)
      = elv ((eqv_el E x xn ψ _ _ _ (fibre_tr eX eY w b a ω e)).1 m f u).
  Proof.
    destruct eX, eY.
    exact (ap (fun e0 => elv ((eqv_el E x xn ψ b a ω e0).1 m f u)) (path_ishprop e _)).
  Qed.

  Lemma elv_eqv_path_transport {Δ : Psh} {X X' Y Y' : CodePsh U0 El0 (elements Δ)}
    (eX : X = X') (eY : Y = Y') {w : CpshMap U0 El0 X Y} (E : EquivStr w) {n : nat}
    (x : GenEl (cube n)) (xn : IsNaturalEl x) (ψ : DSieve (cube n))
    (b : PFam Y' x (ds_top (cube n))) (a : PFam X' x ψ) (ω : Tube Y' (wk x) ψ)
    (e : IsFibrePath (tr_w eX eY w) b a ω) (m : cart_cube) (f : hom m (cube (S n)))
    (u : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) f)
    : elv ((eqv_path (equivstr_transport eX eY E) x xn ψ b a ω e).1 m f u)
      = elv ((eqv_path E x xn ψ _ _ _ (fibre_tr eX eY w b a ω e)).1 m f u).
  Proof.
    destruct eX, eY.
    exact (ap (fun e0 => elv ((eqv_path E x xn ψ b a ω e0).1 m f u)) (path_ishprop e _)).
  Qed.

  (** * 2. Along a path of maps *)

  Lemma eqv_el_map_path {Δ : Psh} {X Y : CodePsh U0 El0 (elements Δ)}
    {w w' : CpshMap U0 El0 X Y} (q : w = w') (E : EquivStr w) {n : nat}
    (x : GenEl (cube n)) (xn : IsNaturalEl x) (ψ : DSieve (cube n))
    (b : PFam Y x (ds_top (cube n))) (a : PFam X x ψ) (ω : Tube Y (wk x) ψ)
    (e : IsFibrePath w' b a ω)
    : eqv_el (transport EquivStr q E) x xn ψ b a ω e
      = eqv_el E x xn ψ b a ω (transport (fun v => IsFibrePath v b a ω) q^ e)
      /\ eqv_path (transport EquivStr q E) x xn ψ b a ω e
         = eqv_path E x xn ψ b a ω (transport (fun v => IsFibrePath v b a ω) q^ e).
  Proof. destruct q. exact (idpath, idpath). Qed.

End EquivStrTransport.
