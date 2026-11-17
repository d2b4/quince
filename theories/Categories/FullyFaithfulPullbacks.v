(** A fully faithful functor [F : C -> D] whose every object of [D] is
    merely an [F c] preserves and reflects pullbacks, coequalisers and
    monics, and preserves terminal objects and binary products
    ([FFOnto] bundles the hypotheses). The hom-sets out of and into [F c] are
    those of [c] ([fmor_equiv]), and the equations of a universal
    property are carried across by [fmor_comp]; each universal property
    is a proposition, so a test object of [D] may be taken to be an
    [F c] ([ff_surj_ind]) and a morphism between images an [F f]
    ([ff_hom_ind]). Reflection needs no such hypothesis.

    Original: no source for the proofs; written for
    Logic/RegularMereTransfer.v, where R(T) with classes of formulas as
    objects inherits regularity from R(T) with formulas as objects.

    Contents:
    1. Induction on objects and morphisms of the image
    2. Pullbacks
    3. Coequalisers
    4. Monics, terminal objects and products
    5. Fully faithful functors onto objects merely, bundled
    6. Examples

    Layer: Categories.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor FullyFaithful Terminal BinProduct
  Equalizer Coequalizer MonicEpi FullyFaithfulLimits.

(** * 1. Induction on objects and morphisms of the image *)

Section Induction.

  Context {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F).

  (** A family over [hom (F a) (F b)] holds when it holds at each [F f]. *)
  Definition ff_hom_ind {a b : C} (P : hom (F a) (F b) -> Type)
    (h : forall f : hom a b, P (fmor F f)) (g : hom (F a) (F b)) : P g
    := transport P (fmor_ff_inv FF g) (h (ff_inv FF g)).

  (** [u ; p = h] in [C] is [F u ; F p = F h] in [D]. *)
  Definition ff_comp_equiv' {c p a : C} (u : hom c p) (p1 : hom p a) (h : hom c a)
    : (cat_comp u p1 = h) <~> (cat_comp (fmor F u) (fmor F p1) = fmor F h)
    := equiv_concat_l (fmor_comp F u p1)^ (fmor F h)
         oE @equiv_ap _ _ (@fmor C D F c a) (FF c a) _ _.

  (** An equation of images comes from one in [C]. *)
  Definition ff_comp_reflect {c p p' a : C} (u : hom c p) (f : hom p a) (v : hom c p')
    (g : hom p' a) (e : cat_comp (fmor F u) (fmor F f) = cat_comp (fmor F v) (fmor F g))
    : cat_comp u f = cat_comp v g
    := @equiv_inv _ _ _ (@isequiv_ap _ _ (@fmor C D F c a) (FF c a) _ _)
         (fmor_comp F u f @ e @ (fmor_comp F v g)^).

End Induction.

(** A proposition over the objects of [D] holds when it holds at each
    [F c], when every object of [D] is merely one. *)
Definition ff_surj_ind {C D : PreCategory} (F : Functor C D)
  (S : forall d : D, merely {c : C & F c = d}) (P : D -> Type) `{forall d, IsHProp (P d)}
  (h : forall c : C, P (F c)) (d : D) : P d
  := Trunc_rec (fun s => transport P s.2 (h s.1)) (S d).

(** * 2. Pullbacks *)

Section Pullbacks.

  Context `{Funext} {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F).

  Definition ff_square {a b c P : C} {f : hom a c} {g : hom b c} {p1 : hom P a} {p2 : hom P b}
    (e : cat_comp p1 f = cat_comp p2 g)
    : cat_comp (fmor F p1) (fmor F f) = cat_comp (fmor F p2) (fmor F g)
    := (fmor_comp F p1 f)^ @ ap (fmor F) e @ fmor_comp F p2 g.

  (** Against a test object [F d], the mediating arrows correspond. *)
  Definition ff_ispullback_at {a b c P : C} {f : hom a c} {g : hom b c} {p1 : hom P a}
    {p2 : hom P b} (Hp : IsPullback f g p1 p2) (d : C) (h : hom (F d) (F a))
    (k : hom (F d) (F b)) (e : cat_comp h (fmor F f) = cat_comp k (fmor F g))
    : Contr {u : hom (F d) (F P) & prod (cat_comp u (fmor F p1) = h) (cat_comp u (fmor F p2) = k)}.
  Proof.
    revert h e. refine (ff_hom_ind F FF _ _). intro h.
    revert k. refine (ff_hom_ind F FF _ _). intros k e.
    exact (@contr_equiv' _ _
             (equiv_functor_sigma' (fmor_equiv F FF d P)
                (fun u => equiv_functor_prod' (ff_comp_equiv' F FF u p1 h)
                            (ff_comp_equiv' F FF u p2 k)))
             (snd Hp d h k (ff_comp_reflect F FF h f k g e))).
  Qed.

  Theorem ff_ispullback (S : forall x : D, merely {c : C & F c = x}) {a b c P : C}
    {f : hom a c} {g : hom b c} {p1 : hom P a} {p2 : hom P b} (Hp : IsPullback f g p1 p2)
    : IsPullback (fmor F f) (fmor F g) (fmor F p1) (fmor F p2).
  Proof.
    refine (ff_square (fst Hp), _).
    refine (ff_surj_ind F S _ _). exact (ff_ispullback_at Hp).
  Qed.

  Theorem ff_ispullback_reflect {a b c P : C} {f : hom a c} {g : hom b c} {p1 : hom P a}
    {p2 : hom P b} (Hp : IsPullback (fmor F f) (fmor F g) (fmor F p1) (fmor F p2))
    : IsPullback f g p1 p2.
  Proof.
    refine (ff_comp_reflect F FF p1 f p2 g (fst Hp), _).
    intros d h k e.
    exact (@contr_equiv' _ _
             (equiv_functor_sigma' (fmor_equiv F FF d P)
                (fun u => equiv_functor_prod' (ff_comp_equiv' F FF u p1 h)
                            (ff_comp_equiv' F FF u p2 k)))^-1
             (snd Hp (F d) (fmor F h) (fmor F k) (ff_square e))).
  Qed.

End Pullbacks.

(** * 3. Coequalisers *)

Section Coequalizers.

  Context `{Funext} {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F).

  Definition ff_iscoequalizer_at {a b Q : C} {f g : hom a b} {q : hom b Q}
    (Hq : IsCoequalizer f g q) (c : C) (h : hom (F b) (F c))
    (e : cat_comp (fmor F f) h = cat_comp (fmor F g) h)
    : Contr {k : hom (F Q) (F c) & cat_comp (fmor F q) k = h}.
  Proof.
    revert h e. refine (ff_hom_ind F FF _ _). intros h e.
    exact (@contr_equiv' _ _
             (equiv_functor_sigma' (fmor_equiv F FF Q c) (fun k => ff_comp_equiv' F FF q k h))
             (snd Hq c h (ff_comp_reflect F FF f h g h e))).
  Qed.

  Theorem ff_iscoequalizer (S : forall x : D, merely {c : C & F c = x}) {a b Q : C}
    {f g : hom a b} {q : hom b Q} (Hq : IsCoequalizer f g q)
    : IsCoequalizer (fmor F f) (fmor F g) (fmor F q).
  Proof.
    refine (ff_square F (fst Hq), _).
    refine (ff_surj_ind F S _ _). exact (ff_iscoequalizer_at Hq).
  Qed.

  Theorem ff_iscoequalizer_reflect {a b Q : C} {f g : hom a b} {q : hom b Q}
    (Hq : IsCoequalizer (fmor F f) (fmor F g) (fmor F q)) : IsCoequalizer f g q.
  Proof.
    refine (ff_comp_reflect F FF f q g q (fst Hq), _).
    intros c h e.
    exact (@contr_equiv' _ _
             (equiv_functor_sigma' (fmor_equiv F FF Q c) (fun k => ff_comp_equiv' F FF q k h))^-1
             (snd Hq (F c) (fmor F h) (ff_square F e))).
  Qed.

End Coequalizers.

(** * 4. Monics and terminal objects *)

Section Monics.

  Context `{Funext} {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F).

  Theorem ff_ismonic (S : forall x : D, merely {c : C & F c = x}) {a b : C} {m : hom a b}
    (Hm : IsMonic m) : IsMonic (fmor F m).
  Proof.
    refine (ff_surj_ind F S _ _). intro z.
    refine (ff_hom_ind F FF _ _). intro g. refine (ff_hom_ind F FF _ _). intros h e.
    exact (ap (fmor F) (Hm z g h (ff_comp_reflect F FF g m h m e))).
  Qed.

  Theorem ff_ismonic_reflect {a b : C} {m : hom a b} (Hm : IsMonic (fmor F m)) : IsMonic m.
  Proof.
    intros z g h e.
    exact (@equiv_inv _ _ _ (@isequiv_ap _ _ (@fmor C D F z a) (FF z a) _ _)
             (Hm (F z) (fmor F g) (fmor F h) (ff_square F e))).
  Qed.

  Theorem ff_isterminal (S : forall x : D, merely {c : C & F c = x}) {t : C}
    (Ht : IsTerminal t) : IsTerminal (F t).
  Proof. refine (ff_surj_ind F S _ _). exact (ff_terminal_at F FF Ht). Qed.

  Theorem ff_isbinproduct (S : forall x : D, merely {c : C & F c = x}) {a b p : C}
    {p1 : hom p a} {p2 : hom p b} (Hp : IsBinProduct p1 p2)
    : IsBinProduct (fmor F p1) (fmor F p2).
  Proof. refine (ff_surj_ind F S _ _). exact (ff_isbinproduct_at F FF Hp). Qed.

  Definition ff_binproduct (S : forall x : D, merely {c : C & F c = x}) {a b : C}
    (P : BinProduct a b) : BinProduct (F a) (F b)
    := Build_BinProduct D (F a) (F b) (F (bp_ob P)) (fmor F (bp_pr1 P)) (fmor F (bp_pr2 P))
         (ff_isbinproduct S (bp_is P)).

End Monics.

(** * 5. Fully faithful functors onto objects merely, bundled *)

(** A fully faithful functor with every object of [D] merely an image:
    the hypotheses under which the sections above carry every universal
    property, bundled for the files that take them together. *)
Record FFOnto (C D : PreCategory) := {
  ffo_functor : Functor C D ;
  ffo_ff : fully_faithful ffo_functor ;
  ffo_surj : forall d : D, merely {c : C & ffo_functor c = d} }.

Arguments Build_FFOnto {C D} ffo_functor ffo_ff ffo_surj.
Arguments ffo_functor {C D} _.
Arguments ffo_ff {C D} _.
Arguments ffo_surj {C D} _.

(** The identity functor. *)
Definition ffo_identity (C : PreCategory) : FFOnto C C
  := Build_FFOnto (functor_identity C) (identity_fully_faithful C) (fun d => tr (d; idpath)).

(** * 6. Examples *)

(** [ff_hom_ind] applies [h] at the preimage and transports back. *)
Example ff_hom_ind_apply {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F) {a b : C}
  (P : hom (F a) (F b) -> Type) (h : forall f : hom a b, P (fmor F f)) (g : hom (F a) (F b))
  : ff_hom_ind F FF P h g = transport P (fmor_ff_inv FF g) (h (ff_inv FF g))
  := idpath.

Example ff_comp_equiv'_apply {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F)
  {c p a : C} (u : hom c p) (p1 : hom p a) (h : hom c a) (e : cat_comp u p1 = h)
  : ff_comp_equiv' F FF u p1 h e = (fmor_comp F u p1)^ @ ap (fmor F) e
  := idpath.

Example ff_square_apply {C D : PreCategory} (F : Functor C D) {a b c P : C}
  {f : hom a c} {g : hom b c} {p1 : hom P a} {p2 : hom P b} (e : cat_comp p1 f = cat_comp p2 g)
  : ff_square F e = (fmor_comp F p1 f)^ @ ap (fmor F) e @ fmor_comp F p2 g
  := idpath.

(** At an object in the image, [ff_surj_ind] is [h] transported along
    nothing. *)
Example ff_surj_ind_identity {C : PreCategory} (P : C -> Type) `{forall d, IsHProp (P d)}
  (h : forall c : C, P c) (c : C)
  : ff_surj_ind (functor_identity C) (fun d => tr (d; idpath)) P h c = h c
  := idpath.

Example ffo_identity_functor (C : PreCategory) : ffo_functor (ffo_identity C) = functor_identity C
  := idpath.

Example ff_binproduct_ob `{Funext} {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F)
  S {a b : C} (P : BinProduct a b) : bp_ob (ff_binproduct F FF S P) = F (bp_ob P)
  := idpath.
