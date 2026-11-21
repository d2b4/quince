(** Paths of objects as morphisms: a functor sends [idtomor p] to
    [idtomor (ap F p)], [idtomor p^] is inverse to [idtomor p], and a
    square through [idtomor] read the other way round.

    Original; the identity-type facts behind [idtomor], each by path
    induction.

    Layer: Categories.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor.

Lemma fmor_idtomor {C D : PreCategory} (F : Functor C D) {a b : C} (p : a = b)
  : fmor F (idtomor p) = idtomor (ap F p).
Proof. destruct p. exact (fmor_id F a). Qed.

Example fmor_idtomor_idpath {C D : PreCategory} (F : Functor C D) (a : C)
  : idtomor (ap F (idpath a)) = cat_id (F a)
  := idpath.

Lemma idtomor_inv_comp {C : PreCategory} {a b : C} (p : a = b)
  : cat_comp (idtomor p^) (idtomor p) = cat_id b.
Proof. destruct p. exact (id_left _). Qed.

Lemma idtomor_comp_inv {C : PreCategory} {a b : C} (p : a = b)
  : cat_comp (idtomor p) (idtomor p^) = cat_id a.
Proof. destruct p. exact (id_left _). Qed.

(** A square through [idtomor p] read the other way round. *)
Lemma idtomor_square_inv {C : PreCategory} {a a' b b' : C} (p : a' = a) (q : b' = b)
  (x : hom a' b') (y : hom a b)
  : cat_comp (idtomor p^) x = cat_comp y (idtomor q^)
    -> cat_comp x (idtomor q) = cat_comp (idtomor p) y.
Proof.
  destruct p, q. cbn. intro r.
  exact (id_right _ @ (id_left _)^ @ r @ id_right _ @ (id_left _)^).
Qed.
