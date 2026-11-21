(** The fibration of elements of a presheaf is a discrete fibration
    with a split cleaving. For [X : C^op -> Set], the lift of
    [f : b -> Γ] at [(Γ, A)] is unique: it is [f] out of [(b, X f A)],
    and any other lift [(Δ, B)] with [Δ = b] and a map [s] over [f]
    has [s = f] and [B = X f A]. The objects over [b] are the elements
    of [X b], a set. The cleaving of [ElementsFibration] is split: the
    lift of the identity is the identity along [X 1 A = A], and the
    lift of [g · f] is the lift of [g] at the lift of [f] along
    [X (g · f) A = X g (X f A)].

    Translated from UniMath CategoryTheory.DisplayedCats.Fibrations
    ([disc_fib_from_preshv], [is_split_fibration_from_discrete_fibration])
    into the Coq-HoTT foundation, for the projection out of the opposite
    of [Categories/Elements] rather than a displayed category; UniMath
    derives the split laws from discreteness, here they are proved for
    the cleaving of [ElementsFibration] directly. Reproved.

    Contents:
    1. Unique lifts
    2. The split cleaving

    Layer: Categories.

    Provenance: UniMath; module
    UniMath.CategoryTheory.DisplayedCats.Fibrations (disc_fib_from_preshv,
    is_split_fibration_from_discrete_fibration); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 3053 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types HFiber.
From Quince.Categories Require Import Category Functor Elements ElementsFibration SplitFibration.

Section ElementsDiscrete.

  Context `{Funext} {C : PreCategory} (X : Functor (opposite C) hset_precategory).

  Local Notation E := (elements_total X).
  Local Notation p := (elements_proj X).

  (** * 1. Unique lifts *)

  (** The lift of [f] at [(Γ, A)]: [f] out of [(b, X f A)]. *)
  Definition elements_lift {Γ : C} (A : X Γ) {b : C} (f : hom b Γ) : Lift p ((Γ; A) : E) f
    := ((b; fmor X f A); (idpath; ((f; idpath); (id_left f)^))).

  Lemma contr_elements_lift {Γ : C} (A : X Γ) {b : C} (f : hom b Γ)
    : Contr (Lift p ((Γ; A) : E) f).
  Proof.
    apply (Build_Contr _ (elements_lift A f)).
    intros [[Δ B] [β [[s ε] e]]]. cbn in β, s, ε, e.
    destruct β, ε.
    destruct (e @ id_left f)^.
    exact (ap (fun z => ((Δ; fmor X f A); (idpath; ((f; idpath); z))) : Lift p ((Γ; A) : E) f)
             (path_ishprop _ _)).
  Qed.

  (** The objects over [b] are the elements of [X b]. *)
  Lemma ishset_elements_fibre (b : C) : IsHSet {e : E & p e = b}.
  Proof. exact (istrunc_equiv_istrunc _ (hfiber_fibration b (fun c => X c))). Qed.

  Theorem isdiscrete_elements_proj : IsDiscreteFibration p.
  Proof.
    split.
    - intros [Γ A] b f. exact (contr_elements_lift A f).
    - exact ishset_elements_fibre.
  Qed.

  Example elements_lift_ob {Γ : C} (A : X Γ) {b : C} (f : hom b Γ)
    : (elements_lift A f).1 = (b; fmor X f A) := idpath.

  (** * 2. The split cleaving *)

  (** In [E], [idtomor] of a path in the fibre lies over the identity. *)
  Lemma elements_idtomor_base {Γ : C} {A B : X Γ} (q : A = B)
    : (idtomor (A := E) (path_sigma' (fun c => X c) (idpath Γ) q)).1 = cat_id Γ.
  Proof. destruct q. reflexivity. Qed.

  Lemma ap_pr1_path_sigma_idpath {Γ : C} {A B : X Γ} (q : A = B)
    : ap pr1 (path_sigma' (fun c => X c) (idpath Γ) q) = idpath.
  Proof. destruct q. reflexivity. Qed.

  Theorem issplit_cleaving_elements_proj : IsSplitCleaving p (cleaving_elements_proj X).
  Proof.
    split.
    - intros [Γ A].
      refine (path_sigma' (fun c => X c) idpath (ap10 (fmor_id X Γ) A); (_, _)).
      + exact (ap_pr1_path_sigma_idpath _).
      + apply (path_elem_mor X). exact (elements_idtomor_base _)^.
    - intros [Γ A] b b' f g.
      refine (path_sigma' (fun c => X c) idpath
                (ap10 (fmor_comp X f g) A @ ap (fun s => fmor X s (fmor X f A)) (id_right g)^);
              (_, _)).
      + refine (concat_p1 _ @ _). exact (ap_pr1_path_sigma_idpath _).
      + apply (path_elem_mor X). cbn.
        refine (_ @ ap (fun h => cat_comp h _) (elements_idtomor_base _)^).
        exact (ap (fun h => cat_comp h f) (id_right g)^ @ (id_left _)^).
  Qed.

End ElementsDiscrete.
