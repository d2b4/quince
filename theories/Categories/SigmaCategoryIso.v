(** The full subcategory over a family on objects compared with the
    Σ-precategory over the same family whose extra data on morphisms is
    [Unit]: forgetting the trivial data is an isomorphism of
    precategories.

    Re-proved from Coq-HoTT Categories.Category.Sigma.OnObjects
    ([sig_obj_as_sig], [sig_functor_obj], [sig_functor_obj_inv],
    [sig_obj_eq]); Jason Gross. The comparison is an isomorphism of
    precategories ([CategoryIso.Catiso]), where Coq-HoTT states two
    paths of functors.

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Category.Sigma.OnObjects
    (`sig_obj_as_sig` to `sig_obj_eq`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 81 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor CategoryIso SigmaCategory.

Section FullAsSigma.

  Context (A : PreCategory) (Pobj : A -> Type).

  (** The Σ-precategory over [Pobj] whose morphisms carry no data. *)
  Definition full_as_sigma : PreCategory
    := subcategory A Pobj (fun _ _ _ => Unit) (fun _ => tt) (fun _ _ _ _ _ _ _ => tt).

  Definition full_as_sigma_functor : Functor full_as_sigma (full_subcategory A Pobj).
  Proof.
    snapply (Build_Functor full_as_sigma (full_subcategory A Pobj) idmap (fun s d f => f.1)).
    - intro s. reflexivity.
    - intros s d e f g. reflexivity.
  Defined. (* data: the Catiso below is built on it *)

  (** Forgetting the trivial data is an isomorphism of precategories. *)
  Definition full_as_sigma_catiso : Catiso full_as_sigma (full_subcategory A Pobj).
  Proof.
    snapply (Build_Catiso _ _ full_as_sigma_functor).
    - intros s d. exact (equiv_isequiv (equiv_sigma_contr (fun _ : @hom A _ s.1 d.1 => Unit))).
    - exact (isequiv_idmap _).
  Defined. (* data: its value is computed with *)

  Example full_as_sigma_catiso_fmor (s d : full_as_sigma) (f : hom s d)
    : fmor full_as_sigma_catiso f = f.1 := idpath.

End FullAsSigma.
