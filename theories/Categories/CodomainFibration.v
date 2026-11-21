(** The codomain fibration. The codomain functor from the arrow
    category of [B] to [B] has as cartesian morphisms exactly the
    squares that are pullbacks, so chosen pullbacks give it a cleaving.

    Translated from UniMath CategoryTheory.DisplayedCats.Codomain
    ([disp_codomain], [isPullback_cartesian_in_cod_disp],
    [cartesian_isPullback_in_cod_disp], [cartesian_iff_isPullback],
    [disp_codomain_cleaving]; the module names no author, its history
    being chiefly Benedikt Ahrens's and Niels van der Weide's) into the
    Coq-HoTT foundation, for the projection out of the arrow category
    of [Categories/Comma] rather than a displayed category; reproved
    from the universal properties directly.

    Contents:
    1. The codomain functor
    2. Cartesian morphisms are pullback squares
    3. The cleaving of chosen pullbacks

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.DisplayedCats.Codomain
    (cartesian_iff_isPullback, disp_codomain_cleaving); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 561 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Comma Equalizer CartesianMorphism Fibration.

Section Codomain.

  Context {B : PreCategory}.

  (** * 1. The codomain functor *)

  Definition codomain_functor : Functor (arrow_category B) B
    := comma_pr2 (functor_identity B) (functor_identity B).

  Example codomain_functor_fobj (a b : B) (f : hom a b)
    : codomain_functor (a; (b; f)) = b := idpath.

  (** An arrow-category morphism from [(a, b, f)] to [(a', b', f')]
      as its two components and its square [u · f' = f · v]. *)
  Definition arrow_mor {a b a' b' : B} {f : hom a b} {f' : hom a' b'} (u : hom a a') (v : hom b b')
    (sq : cat_comp u f' = cat_comp f v)
    : @hom (arrow_category B) _ (a; (b; f)) (a'; (b'; f'))
    := ((u, v); sq).

  Lemma path_arrow_mor {s t : arrow_category B} (m n : hom s t) : m.1 = n.1 -> m = n.
  Proof. exact (path_comma_mor (functor_identity B) (functor_identity B) m n). Qed.

  (** * 2. Cartesian morphisms are pullback squares *)

  Context {a b a' b' : B} {f : hom a b} {f' : hom a' b'} {u : hom a a'} {v : hom b b'}
    (sq : cat_comp u f' = cat_comp f v).

  Lemma iscartesian_pullback (P : IsPullback f' v u f)
    : IsCartesian codomain_functor (arrow_mor u v sq).
  Proof.
    apply build_iscartesian.
    - intros [az [bz fz]] [[gu gv] gsq] h q. cbn in *.
      pose (r := gsq @ ap (cat_comp fz) q @ assoc _ _ _).
      pose (w := @center _ (snd P az gu (cat_comp fz h) r)).
      refine (arrow_mor w.1 h (snd w.2); (idpath, _)).
      apply path_arrow_mor. exact (path_prod' (fst w.2) q^).
    - intros [az [bz fz]] [[w h] s] [[w' h'] s'] ep ef. cbn in *.
      apply path_arrow_mor. refine (path_prod' _ ep). cbn.
      pose (ef1 := ap (fun m => fst m.1) ef). cbn in ef1.
      refine (ap pr1 (@path_contr _ (snd P az (cat_comp w u) (cat_comp fz h) _) (w; (idpath, s))
                (w'; (ef1^, s' @ ap (cat_comp fz) ep^)))).
      exact ((assoc _ _ _)^ @ ap (cat_comp w) sq @ assoc _ _ _ @ ap (fun k => cat_comp k v) s).
  Qed.

  Lemma pullback_iscartesian (H : IsCartesian codomain_functor (arrow_mor u v sq))
    : IsPullback f' v u f.
  Proof.
    refine (sq, _). intros d x y e.
    pose (g := @arrow_mor d d a' b' (cat_id d) f' x (cat_comp x f') (id_left _)^).
    assert (q : fmor codomain_functor g = cat_comp y (fmor codomain_functor (arrow_mor u v sq)))
      by exact e.
    pose (k := cart_factor H g y q).
    assert (kf : cat_comp (fst k.1) f = y)
      by exact (k.2 @ ap (cat_comp (cat_id d)) (cart_factor_over H g y q) @ id_left y).
    refine (Build_Contr _ (fst k.1; (ap (fun m => fst m.1) (cart_factor_comm H g y q), kf)) _).
    intros [w [wu wf]]. apply path_sigma_hprop. cbn.
    pose (kw := @arrow_mor d d a b (cat_id d) f w y (wf @ (id_left y)^)).
    refine (ap (fun m => fst m.1) (cart_unique H k kw (cart_factor_over H g y q) _)).
    refine (cart_factor_comm H g y q @ _). apply path_arrow_mor.
    exact (path_prod' wu^ e).
  Qed.

End Codomain.

(** * 3. The cleaving of chosen pullbacks *)

Section Cleaving.

  Context {B : PreCategory}
    (pb : forall (a b c : B) (f : hom a c) (g : hom b c),
      {P : B & {p₁ : hom P a & {p₂ : hom P b & IsPullback f g p₁ p₂}}}).

  (** The lift of [v : b -> b'] at [f' : a' -> b'] is the pullback of
      [f'] along [v]. *)
  Definition cleaving_codomain : Cleaving (@codomain_functor B).
  Proof.
    intros [a' [b' f']] b v.
    pose (P := pb a' b b' f' v).
    pose (ob := ((P.1; (b; P.2.2.1)) : cat_ob (arrow_category B))).
    snapply (Build_CartesianLift _ _ _ _ _ _ ob idpath
               (arrow_mor P.2.1 v (fst P.2.2.2))).
    - exact (id_left v)^.
    - exact (iscartesian_pullback _ P.2.2.2).
  Defined. (* data: its lifts are the chosen pullbacks *)

  Example cleaving_codomain_ob (a' b b' : B) (f' : hom a' b') (v : hom b b')
    : cl_ob (cleaving_codomain (a'; (b'; f')) b v) = ((pb a' b b' f' v).1; (b; (pb a' b b' f' v).2.2.1))
    := idpath.

End Cleaving.
