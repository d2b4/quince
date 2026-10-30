(** A map out of a type by cases. For the type [case_ty] of
    [TypeTheory/KanCase], a map [W b] from the type on each side [b]
    into one type [Y] gives the map [case_map] out of [case_ty], which
    is [W b] at the points on the side [b] ([case_map_to_side],
    [case_map_of_side]). A fibre path of [case_map] over a family on
    one side is one of that side's map ([isfibrepath_to_side]), and
    back ([isfibrepath_of_side]).

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    proof of Theorem 7.3, page 24, where [f' (x, i) ≜ (λ_ : [i = 0] →
    f x) ∪ (λ_ : [i = 1] → id)]; [TypeTheory/IntervalSidesMap] is that
    instance.

    Contents:
    1. The map by cases
    2. Fibre paths on one side

    Layer: TypeTheory.
    Dependencies: KanCase, GlueEquivStr, PresheafPartialMap,
    KanStructure, KanFamily, PresheafTypes, CubeSieve, CubeCofibration,
    CartesianCube; Categories Category, Functor, Presheaf, Elements;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure PresheafPartialMap GlueEquivStr KanCase.

Section CaseMap.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  Context {Δ : Psh} (s : forall c : cart_cube, Δ c -> Bool)
    (s_mor : forall (c d : cart_cube) (u : hom d c) (z : Δ c),
        s d (@fmor _ _ Δ c d u z) = s c z)
    (A B Y : CodePsh U El (elements Δ))
    (W : forall b : Bool, CpshMap U El (side_ty U El A B b) Y).

  Local Notation side_ty := (side_ty U El A B).
  Local Notation case_ty := (case_ty U El s s_mor A B).
  Local Notation to_side := (to_side U El s s_mor A B).
  Local Notation of_side := (of_side U El s s_mor A B).
  Local Notation pfam_to_side := (pfam_to_side U El s s_mor A B).
  Local Notation pfam_of_side := (pfam_of_side U El s s_mor A B).

  (** * 1. The map by cases *)

  Definition case_map : CpshMap U El case_ty Y.
  Proof.
    exists (fun a x => (W (s a.1 a.2)).1 a x).
    intros a a' f x. cbn.
    generalize (side_hom s s_mor f). generalize (s a'.1 a'.2). intros b' p. destruct p.
    exact ((W _).2 a a' f x).
  Defined. (* data: its values are those of [W] *)

  Example case_map_value (a : elements Δ) (x : El (cpsh_ob case_ty a))
    : case_map.1 a x = (W (s a.1 a.2)).1 a x := idpath.

  Lemma case_map_to_side (a : elements Δ) {b : Bool} (p : s a.1 a.2 = b)
    (x : El (cpsh_ob case_ty a))
    : case_map.1 a x = (W b).1 a (to_side a p x).
  Proof. destruct p. reflexivity. Qed.

  Lemma case_map_of_side (a : elements Δ) {b : Bool} (p : s a.1 a.2 = b)
    (y : El (cpsh_ob (side_ty b) a))
    : case_map.1 a (of_side a p y) = (W b).1 a y.
  Proof.
    refine (case_map_to_side a p _ @ _).
    exact (ap ((W b).1 a) (transport_pV (fun b => El (cpsh_ob (side_ty b) a)) p y)).
  Qed.

  (** * 2. Fibre paths on one side *)

  Section Fibres.

    Context {n : nat} {x : GenEl (Γ := Δ) (cube n)} {b : Bool}
      (P : forall (m : cart_cube) (f : hom m (cube n)), s m (x m f) = b)
      {ψ : DSieve (cube n)} (y : PFam Y x (ds_top (cube n))) (ω : Tube Y (wk x) ψ).

    Lemma isfibrepath_to_side {a : PFam case_ty x ψ} (e : IsFibrePath case_map y a ω)
      : IsFibrePath (W b) y (pfam_to_side P a) ω.
    Proof.
      destruct e as [e0 e1]. split; [|exact e1].
      intros m f h hc. exact (e0 m f h hc @ case_map_to_side _ _ _).
    Qed.

    Lemma isfibrepath_of_side {a : PFam (side_ty b) x ψ} (e : IsFibrePath (W b) y a ω)
      : IsFibrePath case_map y (pfam_of_side P a) ω.
    Proof.
      destruct e as [e0 e1]. split; [|exact e1].
      intros m f h hc. exact (e0 m f h hc @ (case_map_of_side _ _ _)^).
    Qed.

  End Fibres.

End CaseMap.
