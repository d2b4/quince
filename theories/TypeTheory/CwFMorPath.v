(** Paths of strict morphisms of categories with families. Two strict
    morphisms [G1 G2 : CwFMor M0 M] into a cwf whose objects form a set
    are equal when they agree, in the sense of [CwFMorAgree], at every
    object, type, substitution and term: the functors are equal by
    [path_functor], the maps of types and terms then by function
    extensionality, and the remaining fields are paths in sets. Each
    preservation of a structure ([PreservesBase], [PreservesUnit],
    [PreservesId], [PreservesPi], [PreservesSigma]) is a proposition.

    Original, toward Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Theorem 10 (page 43): uniqueness there is equality of
    strict cwf-morphisms, which is reached here from agreement.

    Contents:
    1. A path of strict morphisms from agreement
    2. Preservation is a proposition

    Layer: TypeTheory.
    Dependencies: CwF, NaturalModelCwF, CwFUnit, CwFIdentity, CwFPi,
    CwFSigma, CwFMorphism, CwFTransport, CwFMorUnitId, CwFMorPi,
    CwFMorSigma, CwFMorAgree; Categories Category, Functor, Elements,
    FunctorPath; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements FunctorPath.
From Quince.TypeTheory Require Import CwF NaturalModelCwF CwFUnit CwFIdentity CwFPi CwFSigma
  CwFMorphism CwFTransport CwFMorUnitId CwFMorPi CwFMorSigma CwFMorAgree.

(** * 1. A path of strict morphisms from agreement *)

(** A substitution carried along paths of its ends to [v] is a square
    of [idtomor]s, as [path_functor] asks. *)
Lemma hom_transport_square {C : PreCategory} {X X' Y Y' : C} (e : X = X') (f : Y = Y')
  (u : hom X Y) (v : hom X' Y') (h : hom_transport e f u = v)
  : cat_comp u (idtomor f) = cat_comp (idtomor e) v.
Proof. destruct e, f, h. exact (id_right _ @ (id_left _)^). Qed.

Section Path.

  Context `{Funext} {C0 C : PreCategory} {M0 : CwF C0} {M : CwF C} `{IsHSet (cat_ob C)}.

  (** Along a path of functors, agreement of types and terms gives a
      path of strict morphisms. *)
  Lemma path_cwfmor_fun (G1 G2 : CwFMor M0 M) (r : cm_fun G1 = cm_fun G2)
    (hA : forall (X : C0) (A : cwf_ty M0 X), AgreeTy G1 G2 A)
    (hz : forall (X : C0) (z : total_tm_ob M0 X), AgreeTot G1 G2 z)
    : G1 = G2.
  Proof.
    destruct G1 as [F1 ty1 tys1 tm1 tms1 e1 x1 pq1], G2 as [F2 ty2 tys2 tm2 tms2 e2 x2 pq2].
    cbn in r. destruct r.
    assert (et : ty1 = ty2).
    { apply path_forall; intro X; apply path_forall; intro A. exact (hA X A idpath). }
    destruct et.
    assert (em : tm1 = tm2).
    { apply path_forall; intro X; apply path_forall; intro A; apply path_forall; intro a.
      pose (h := hz X (A; a) idpath). cbn in h.
      exact (ap (fun e => transport _ e _) (path_ishprop idpath h..1) @ h..2). }
    destruct em.
    destruct (path_ishprop tys1 tys2), (path_ishprop tms1 tms2), (path_ishprop e1 e2).
    destruct (path_ishprop x1 x2), (path_ishprop pq1 pq2).
    reflexivity.
  Qed.

  (** Two strict morphisms that agree everywhere are equal. *)
  Theorem path_cwfmor (G1 G2 : CwFMor M0 M) (hX : forall X : C0, cm_fun G1 X = cm_fun G2 X)
    (hA : forall (X : C0) (A : cwf_ty M0 X), AgreeTy G1 G2 A)
    (hs : forall (Y X : C0) (s : hom Y X), AgreeSub G1 G2 s)
    (hz : forall (X : C0) (z : total_tm_ob M0 X), AgreeTot G1 G2 z)
    : G1 = G2.
  Proof.
    refine (path_cwfmor_fun G1 G2 (path_functor _ _ hX _) hA hz).
    intros a b f. exact (hom_transport_square _ _ _ _ (hs a b f (hX a) (hX b))).
  Qed.

End Path.

(** * 2. Preservation is a proposition *)

Section Props.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (F : CwFMor M N).

  Global Instance ishprop_preserves_base (ob : cwf_ty M (cwf_empty M))
    (ob' : cwf_ty N (cwf_empty N))
    : IsHProp (PreservesBase F ob ob').
  Proof. unfold PreservesBase. exact _. Qed.

  Global Instance ishprop_preserves_unit (U : UnitStr M) (U' : UnitStr N)
    : IsHProp (PreservesUnit F U U').
  Proof. unfold PreservesUnit. exact _. Qed.

  Global Instance ishprop_preserves_id (J : IdStr M) (J' : IdStr N)
    : IsHProp (PreservesId F J J').
  Proof. unfold PreservesId. exact _. Qed.

  Definition issig_preserves_pi (P : PiStr M) (P' : PiStr N) : _ <~> PreservesPi F P P'
    := ltac:(issig).

  Global Instance ishprop_preserves_pi (P : PiStr M) (P' : PiStr N)
    : IsHProp (PreservesPi F P P').
  Proof. exact (istrunc_equiv_istrunc _ (issig_preserves_pi P P')). Qed.

  Definition issig_preserves_sigma (S : SigmaStr M) (S' : SigmaStr N)
    : _ <~> PreservesSigma F S S'
    := ltac:(issig).

  Global Instance ishprop_preserves_sigma (S : SigmaStr M) (S' : SigmaStr N)
    : IsHProp (PreservesSigma F S S').
  Proof. exact (istrunc_equiv_istrunc _ (issig_preserves_sigma S S')). Qed.

  Example issig_preserves_pi_eta (P : PiStr M) (P' : PiStr N) (h : PreservesPi F P P')
    : issig_preserves_pi P P' (pres_pi_ty h; pres_pi_lam h) = h := idpath.

  Example issig_preserves_sigma_eta (S : SigmaStr M) (S' : SigmaStr N)
    (h : PreservesSigma F S S')
    : issig_preserves_sigma S S' (pres_sig_ty h; pres_sig_pair h) = h := idpath.

End Props.
