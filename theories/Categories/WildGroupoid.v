(** Wild 1-groupoids, epimorphisms and monomorphisms in wild
    1-categories. A wild 1-groupoid is a wild 1-category whose
    morphisms reverse, with the composite of a morphism and its reverse
    the identity up to a 2-cell. The cancellation, movement and
    reversal laws follow, stated in [cat_comp]'s diagrammatic order and
    named after the kernel's path-groupoid lemmas they generalise
    ([gpd_hh_V] as [concat_pp_V], [gpd_moveL_1M] as [moveL_1M]); paths
    of a type are the example, in [WildPaths]. With morphism
    extensionality the laws hold as paths. Epimorphisms and
    monomorphisms are the morphisms that cancel up to 2-cells; sections
    and retractions are one-sided inverses up to 2-cells.

    Re-proved from Coq-HoTT WildCat.Core ([Is1Gpd], [gpd_V_hh] and the
    other cancellations, the [gpd_move] lemmas, [gpd_rev2],
    [gpd_rev_pp], [gpd_rev_1], [gpd_rev_rev], [gpd_1functor_V], the
    [gpd_strong] lemmas, [fmap_id_strong], [Epic], [Monic], [Epi],
    [Mono], [SectionOf], [RetractionOf]; the module names no author).
    Coq-HoTT reads composites right to left, so a name there denotes
    the mirror image of the composite it denotes here: Coq-HoTT's
    [gpd_V_hh], [f^$ $o (f $o g) $== g], is [gpd_hh_V] here. The
    movement lemmas are the kernel's twelve, where Coq-HoTT has its
    own selection.

    Contents:
    1. Wild 1-groupoids and their cancellation laws
    2. Movement and reversal
    3. With morphism extensionality
    4. Epimorphisms and monomorphisms
    5. Sections and retractions

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Core (1-groupoids, epimorphisms,
    monomorphisms, sections, retractions); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 723 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildStrong.

Local Open Scope wild_scope.

(** * 1. Wild 1-groupoids and their cancellation laws *)

Class Is1Gpd (A : Type) `{Is1Cat A} `{!Is0Gpd A} := {
  gpd_issect : forall {a b : A} (f : hom a b), cat_comp f f^$ $== cat_id a ;
  gpd_isretr : forall {a b : A} (f : hom a b), cat_comp f^$ f $== cat_id b }.

Section Groupoid.

  Context {A : Type} `{Is1Gpd A}.

  Definition gpd_hh_V {a b c : A} (f : hom a b) (g : hom b c)
    : cat_comp (cat_comp f g) g^$ $== f
    := cat_assoc_opp f g g^$ $@ (f $@L gpd_issect g) $@ cat_idr f.

  Definition gpd_hV_h {a b c : A} (f : hom a b) (g : hom c b)
    : cat_comp (cat_comp f g^$) g $== f
    := cat_assoc_opp f g^$ g $@ (f $@L gpd_isretr g) $@ cat_idr f.

  Definition gpd_V_hh {a b c : A} (f : hom a b) (g : hom b c)
    : cat_comp f^$ (cat_comp f g) $== g
    := cat_assoc f^$ f g $@ (gpd_isretr f $@R g) $@ cat_idl g.

  Definition gpd_h_Vh {a b c : A} (f : hom b a) (g : hom b c)
    : cat_comp f (cat_comp f^$ g) $== g
    := cat_assoc f f^$ g $@ (gpd_issect f $@R g) $@ cat_idl g.

(** * 2. Movement and reversal *)

  Definition gpd_moveR_Vh {x y z : A} (p : hom x z) (q : hom y z) (r : hom x y)
    (s : p $== cat_comp r q)
    : cat_comp r^$ p $== q
    := (r^$ $@L s) $@ gpd_V_hh r q.

  Definition gpd_moveR_hV {x y z : A} (p : hom z x) (q : hom y z) (r : hom y x)
    (s : r $== cat_comp q p)
    : cat_comp r p^$ $== q
    := (s $@R p^$) $@ gpd_hh_V q p.

  Definition gpd_moveL_hV {x y z : A} (p : hom z x) (q : hom y z) (r : hom y x)
    (s : cat_comp q p $== r)
    : q $== cat_comp r p^$
    := (gpd_moveR_hV p q r s^$)^$.

  Definition gpd_moveL_Vh {x y z : A} (p : hom x z) (q : hom y z) (r : hom x y)
    (s : cat_comp r q $== p)
    : q $== cat_comp r^$ p
    := (gpd_moveR_Vh p q r s^$)^$.

  Definition gpd_moveL_1M {x y : A} {p q : hom x y} (s : cat_comp p q^$ $== cat_id x)
    : p $== q
    := (gpd_hV_h p q)^$ $@ (s $@R q) $@ cat_idl q.

  Definition gpd_moveL_M1 {x y : A} {p q : hom x y} (s : cat_comp q^$ p $== cat_id y)
    : p $== q
    := (gpd_h_Vh q p)^$ $@ (q $@L s) $@ cat_idr q.

  Definition gpd_moveR_M1 {x y : A} {p q : hom x y} (s : cat_id y $== cat_comp p^$ q)
    : p $== q
    := (cat_idr p)^$ $@ (p $@L s) $@ gpd_h_Vh p q.

  Definition gpd_moveR_1M {x y : A} {p q : hom x y} (s : cat_id x $== cat_comp q p^$)
    : p $== q
    := (cat_idl p)^$ $@ (s $@R p) $@ gpd_hV_h q p.

  Definition gpd_moveL_1V {x y : A} {p : hom x y} {q : hom y x} (s : cat_comp p q $== cat_id x)
    : p $== q^$
    := (gpd_hh_V p q)^$ $@ (s $@R q^$) $@ cat_idl q^$.

  Definition gpd_moveL_V1 {x y : A} {p : hom x y} {q : hom y x} (s : cat_comp q p $== cat_id y)
    : p $== q^$
    := (gpd_V_hh q p)^$ $@ (q^$ $@L s) $@ cat_idr q^$.

  Definition gpd_moveR_V1 {x y : A} {p : hom x y} {q : hom y x} (s : cat_id x $== cat_comp p q)
    : p^$ $== q
    := (cat_idr p^$)^$ $@ (p^$ $@L s) $@ gpd_V_hh p q.

  Definition gpd_moveR_1V {x y : A} {p : hom x y} {q : hom y x} (s : cat_id y $== cat_comp q p)
    : p^$ $== q
    := (cat_idl p^$)^$ $@ (s $@R p^$) $@ gpd_hh_V q p.

  Definition gpd_rev2 {x y : A} {p q : hom x y} (r : p $== q) : p^$ $== q^$
    := gpd_moveL_1V ((p^$ $@L r^$) $@ gpd_isretr p).

  Definition gpd_rev_pp {a b c : A} (f : hom a b) (g : hom b c)
    : (cat_comp f g)^$ $== cat_comp g^$ f^$
    := gpd_moveR_V1 ((gpd_issect f)^$ $@ (f $@L (gpd_h_Vh g f^$)^$)
                      $@ (cat_assoc_opp f g (cat_comp g^$ f^$))^$).

  Definition gpd_rev_1 {a : A} : (cat_id a)^$ $== cat_id a
    := (cat_idr (cat_id a)^$)^$ $@ gpd_isretr (cat_id a).

  Definition gpd_rev_rev {a b : A} (g : hom a b) : (g^$)^$ $== g
    := gpd_moveR_V1 (gpd_isretr g)^$.

End Groupoid.

(** 1-functors between 1-groupoids preserve reversal. *)
Definition gpd_1functor_V {A B : Type} `{Is1Gpd A} `{Is1Gpd B}
  (F : A -> B) `{!Is0Functor F, !Is1Functor F} {a0 a1 : A} (f : hom a0 a1)
  : fmap F f^$ $== (fmap F f)^$
  := gpd_moveL_1V ((fmap_comp F f^$ f)^$ $@ fmap2 F (gpd_isretr f) $@ fmap_id F a1).

(** * 3. With morphism extensionality *)

Section Strong.

  Context {A : Type} `{Is1Gpd A} `{!HasMorExt A}.

  Definition gpd_strong_hh_V {a b c : A} (f : hom a b) (g : hom b c)
    : cat_comp (cat_comp f g) g^$ = f
    := path_mor (gpd_hh_V f g).

  Definition gpd_strong_hV_h {a b c : A} (f : hom a b) (g : hom c b)
    : cat_comp (cat_comp f g^$) g = f
    := path_mor (gpd_hV_h f g).

  Definition gpd_strong_V_hh {a b c : A} (f : hom a b) (g : hom b c)
    : cat_comp f^$ (cat_comp f g) = g
    := path_mor (gpd_V_hh f g).

  Definition gpd_strong_h_Vh {a b c : A} (f : hom b a) (g : hom b c)
    : cat_comp f (cat_comp f^$ g) = g
    := path_mor (gpd_h_Vh f g).

  Definition gpd_strong_rev_pp {a b c : A} (f : hom a b) (g : hom b c)
    : (cat_comp f g)^$ = cat_comp g^$ f^$
    := path_mor (gpd_rev_pp f g).

  Definition gpd_strong_rev_1 {a : A} : (cat_id a)^$ = cat_id a
    := path_mor gpd_rev_1.

  Definition gpd_strong_rev_rev {a b : A} (g : hom a b) : (g^$)^$ = g
    := path_mor (gpd_rev_rev g).

End Strong.

Definition fmap_id_strong {A B : Type} `{Is1Cat A} `{Is1Cat B} `{!HasMorExt B}
  (F : A -> B) `{!Is0Functor F, !Is1Functor F} (a : A)
  : fmap F (cat_id a) = cat_id (F a)
  := path_mor (fmap_id F a).

Definition gpd_strong_1functor_V {A B : Type} `{Is1Gpd A} `{Is1Gpd B} `{!HasMorExt B}
  (F : A -> B) `{!Is0Functor F, !Is1Functor F} {a0 a1 : A} (f : hom a0 a1)
  : fmap F f^$ = (fmap F f)^$
  := path_mor (gpd_1functor_V F f).

(** * 4. Epimorphisms and monomorphisms *)

(** [f] is epic when it cancels on the left of a composite, monic when
    it cancels on the right. *)
Class Epic {A : Type} `{Is1Cat A} {a b : A} (f : hom a b)
  := isepic : forall {c : A} (g h : hom b c), cat_comp f g $== cat_comp f h -> g $== h.
Arguments isepic {A _ _ _ _ _ a b} f {_ c} g h _.

Class Monic {A : Type} `{Is1Cat A} {b c : A} (f : hom b c)
  := ismonic : forall {a : A} (g h : hom a b), cat_comp g f $== cat_comp h f -> g $== h.
Arguments ismonic {A _ _ _ _ _ b c} f {_ a} g h _.

Section EpiMono.

  Context {A : Type} `{Is1Cat A}.

  Global Instance epic_id (P : A) : Epic (cat_id P)
    := fun Q x x' h => (cat_idl x)^$ $@ h $@ cat_idl x'.

  Definition epic_homotopic {P P' : A} (f g : hom P P') `{!Epic f} (h : f $== g) : Epic g
    := fun Q x x' h' => isepic f x x' ((h $@R x) $@ h' $@ (h^$ $@R x')).

  Global Instance epic_compose {P P' P'' : A} (f : hom P P') (g : hom P' P'')
    `{!Epic f} `{!Epic g}
    : Epic (cat_comp f g)
    := fun Q x x' h =>
         isepic g x x' (isepic f _ _ (cat_assoc f g x $@ h $@ cat_assoc_opp f g x')).

  Definition epic_cancel {P P' P'' : A} (f : hom P P') (g : hom P' P'')
    `{!Epic (cat_comp f g)}
    : Epic g
    := fun Q x x' h =>
         isepic (cat_comp f g) x x' (cat_assoc_opp f g x $@ (f $@L h) $@ cat_assoc f g x').

  Global Instance monic_id (P : A) : Monic (cat_id P)
    := fun Q x x' h => (cat_idr x)^$ $@ h $@ cat_idr x'.

  Definition monic_homotopic {P P' : A} (f g : hom P P') `{!Monic f} (h : f $== g) : Monic g
    := fun Q x x' h' => ismonic f x x' ((x $@L h) $@ h' $@ (x' $@L h^$)).

  Global Instance monic_compose {P P' P'' : A} (f : hom P P') (g : hom P' P'')
    `{!Monic f} `{!Monic g}
    : Monic (cat_comp f g)
    := fun Q x x' h =>
         ismonic f x x' (ismonic g _ _ (cat_assoc_opp x f g $@ h $@ cat_assoc x' f g)).

  Definition monic_cancel {P P' P'' : A} (f : hom P P') (g : hom P' P'')
    `{!Monic (cat_comp f g)}
    : Monic f
    := fun Q x x' h =>
         ismonic (cat_comp f g) x x' (cat_assoc x f g $@ (h $@R g) $@ cat_assoc_opp x' f g).

  (** Epimorphisms and monomorphisms as morphisms with the property. *)
  Definition Epi (P' P : A) : Type := {e : hom P' P & Epic e}.

  Definition hom_epi {P' P : A} (e : Epi P' P) : hom P' P := e.1.

  Global Instance epic_epi {P' P : A} (e : Epi P' P) : Epic (hom_epi e) := e.2.

  Definition id_epi (P : A) : Epi P P := (cat_id P; epic_id P).

  Definition Mono (P' P : A) : Type := {m : hom P' P & Monic m}.

  Definition hom_mono {P' P : A} (m : Mono P' P) : hom P' P := m.1.

  Global Instance monic_mono {P' P : A} (m : Mono P' P) : Monic (hom_mono m) := m.2.

  Definition id_mono (P : A) : Mono P P := (cat_id P; monic_id P).

  Example hom_id_epi (P : A) : hom_epi (id_epi P) = cat_id P := idpath.

  Example hom_id_mono (P : A) : hom_mono (id_mono P) = cat_id P := idpath.

End EpiMono.

(** * 5. Sections and retractions *)

(** A section of [f] is a morphism [s] back with [s] then [f] the
    identity; a retraction, [f] then [r] the identity. *)
Record SectionOf {A : Type} `{Is1Cat A} {a b : A} (f : hom a b) := {
  comp_right_inverse : hom b a ;
  is_section : cat_comp comp_right_inverse f $== cat_id b }.

Record RetractionOf {A : Type} `{Is1Cat A} {a b : A} (f : hom a b) := {
  comp_left_inverse : hom b a ;
  is_retraction : cat_comp f comp_left_inverse $== cat_id a }.

Definition sectionof_id {A : Type} `{Is1Cat A} (a : A) : SectionOf (cat_id a)
  := {| comp_right_inverse := cat_id a ; is_section := cat_idl (cat_id a) |}.

Definition retractionof_id {A : Type} `{Is1Cat A} (a : A) : RetractionOf (cat_id a)
  := {| comp_left_inverse := cat_id a ; is_retraction := cat_idl (cat_id a) |}.

Example comp_right_inverse_id {A : Type} `{Is1Cat A} (a : A)
  : comp_right_inverse _ (sectionof_id a) = cat_id a
  := idpath.
