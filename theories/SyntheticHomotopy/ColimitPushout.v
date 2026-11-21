(** Pushouts as colimits. The pushout of [f : A -> B] and [g : A -> C]
    is the colimit of their span, [PO f g], with points [pol b] and
    [por c] and a path [popp a] for each [a : A]; its induction and
    recursion compute on [popp] ([PO_ind_beta_pp], [PO_rec_beta_pp]).
    The pushout of an equivalence is an equivalence ([PO_of_equiv]).
    SyntheticHomotopy/ColimitPushoutEquiv compares [PO f g] with the
    kernel's [Pushout f g].

    Adapted from Coq-HoTT (commit fd312335), module
    Colimits.Colimit_Pushout (lines 1–151); the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md), so
    it is re-proved here, over SyntheticHomotopy/DiagramShapes's [span].

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Colimits.Colimit_Pushout (lines 1–151:
    Build_span_cocone, PO, PO_ind, PO_rec and their computation on popp,
    PO_of_equiv); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 203
    upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram Cocone DiagramShapes Colimit.

Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** * Pushout as a colimit *)

(** In this file, we define [PO] the pushout of two maps as the colimit of a particular diagram. *)

(** ** [PO] *)
Section PO.

  Context {A B C : Type}.

  Definition Build_span_cocone {f : A -> B} {g : A -> C} {Z : Type}
             (inl' : B -> Z) (inr' : C -> Z)
             (pp' : inl' o f == inr' o g)
    : Cocone (span f g) Z.
  Proof.
    srapply Build_Cocone.
    - intros [|[]]; [ exact (inr' o g) | exact inl' | exact inr' ].
    - intros [u|b] [u'|b'] []; cbn. destruct b'.
      + exact pp'.
      + reflexivity.
  Defined. (* data: a cocone; its legs are computed with *)

  Definition pol' {f : A -> B} {g : A -> C} {Z} (Co : Cocone (span f g) Z)
    : B -> Z
    := legs Co (inr true).
  Definition por' {f : A -> B} {g : A -> C} {Z} (Co : Cocone (span f g) Z)
    : C -> Z
    := legs Co (inr false).
  Definition popp' {f : A -> B} {g : A -> C} {Z} (Co : Cocone (span f g) Z)
    : pol' Co o f == por' Co o g
    := fun x => legs_comm Co (inl tt) (inr true) tt x
                @ (legs_comm Co (inl tt) (inr false) tt x)^.

  Definition is_PO (f : A -> B) (g : A -> C) := IsColimit (span f g).
  Definition PO (f : A -> B) (g : A -> C) := Colimit (span f g).

  Context {f : A -> B} {g : A -> C}.

  Definition pol : B -> PO f g := colim (D:=span f g) (inr true).
  Definition por : C -> PO f g := colim (D:=span f g) (inr false).

  Definition popp (a : A) : pol (f a) = por (g a)
    := colimp (D:=span f g) (inl tt) (inr true) tt a
          @ (colimp (D:=span f g) (inl tt) (inr false) tt a)^.

  (** We next define the eliminators [PO_ind] and [PO_rec]. To make later proof terms smaller, we define two things we'll need. *)
  Definition PO_ind_obj (P : PO f g -> Type) (l' : forall b, P (pol b))
    (r' : forall c, P (por c))
    : forall (i : vertex span_graph) (x : obj (span f g) i), P (colim i x).
  Proof.
    intros [u|[]] x; cbn.
    - exact (@colimp _ (span f g) (inl u) (inr true) tt x # l' (f x)).
    - exact (l' x).
    - exact (r' x).
  Defined. (* data: the eliminator on points; [PO_ind] computes with it *)

  Definition PO_ind_arr (P : PO f g -> Type) (l' : forall b, P (pol b))
    (r' : forall c, P (por c)) (pp' : forall a, popp a # l' (f a) = r' (g a))
    : forall (i j : vertex span_graph) (e : edge span_graph i j) (ar : span f g i),
      transport P (colimp i j e ar) (PO_ind_obj P l' r' j (((span f g) _f e) ar)) =
        PO_ind_obj P l' r' i ar.
  Proof.
    intros [u|b] [u'|b'] []; cbn.
    destruct b'; cbn.
    1: reflexivity.
    unfold popp in pp'.
    intro a. apply moveR_transport_p.
    rhs_V napply transport_pp.
    destruct u.
    symmetry; apply pp'.
  Defined. (* computes: [PO_ind_beta_pp] reduces through it *)

  Definition PO_ind (P : PO f g -> Type) (l' : forall b, P (pol b))
    (r' : forall c, P (por c)) (pp' : forall a, popp a # l' (f a) = r' (g a))
    : forall w, P w
    := Colimit_ind P (PO_ind_obj P l' r') (PO_ind_arr P l' r' pp').

  Definition PO_ind_beta_pp (P : PO f g -> Type) (l' : forall b, P (pol b))
    (r' : forall c, P (por c)) (pp' : forall a, popp a # l' (f a) = r' (g a))
    : forall x, apD (PO_ind P l' r' pp') (popp x) = pp' x.
  Proof.
    intro x.
    lhs napply apD_pp.
    rewrite (Colimit_ind_beta_colimp P _ _ (inl tt) (inr true) tt x).
    rewrite concat_p1, apD_V.
    rewrite (Colimit_ind_beta_colimp P _ _ (inl tt) (inr false) tt x).
    rewrite moveR_transport_p_V, moveR_moveL_transport_p.
    rewrite inv_pp, inv_V.
    apply concat_p_Vp.
  Qed.

  Definition PO_rec (P: Type) (l': B -> P) (r': C -> P)
    (pp': l' o f == r' o g) : PO f g -> P
    := Colimit_rec P (Build_span_cocone l' r' pp').

  Definition PO_rec_beta_pp (P: Type) (l': B -> P)
    (r': C -> P) (pp': l' o f == r' o g)
    : forall x, ap (PO_rec P l' r' pp') (popp x) = pp' x.
  Proof.
    intro x.
    unfold popp.
    refine (ap_pp _ _ _ @ _ @ concat_p1 _).
    refine (_ @@ _).
    1: exact (Colimit_rec_beta_colimp P (Build_span_cocone l' r' pp')
                (inl tt) (inr true) tt x).
    lhs napply ap_V.
    apply (inverse2 (q:=1)).
    exact (Colimit_rec_beta_colimp P (Build_span_cocone l' r' pp')
             (inl tt) (inr false) tt x).
  Qed.

  (** A nice property: the pushout of an equivalence is an equivalence. *)
  #[export] Instance PO_of_equiv (Hf : IsEquiv f)
    : IsEquiv por.
  Proof.
    srapply isequiv_adjointify.
    - srapply PO_rec.
      + exact (g o f^-1).
      + exact idmap.
      + intro x.
        apply ap, eissect.
    - srapply PO_ind; cbn.
      + intro.
        refine ((popp _)^ @ _).
        apply ap, eisretr.
      + reflexivity.
      + intro a; cbn.
        transport_paths FFlr.
        refine (concat_p1 _ @ _).
        rewrite PO_rec_beta_pp.
        rewrite eisadj.
        destruct (eissect f a); cbn.
        rewrite concat_p1.
        symmetry; apply concat_Vp.
    - cbn; reflexivity.
  Defined. (* data: an instance of IsEquiv, whose inverse is computed with *)

End PO.


(** The pushout's points over [B] are [pol]. *)
Example Build_span_cocone_inl {A B C Z : Type} {f : A -> B} {g : A -> C}
  (inl' : B -> Z) (inr' : C -> Z) (pp' : inl' o f == inr' o g) (b : B)
  : pol' (Build_span_cocone inl' inr' pp') b = inl' b
  := idpath.

(** Recursion sends [por c] to the map on [C] at [c]. *)
Example PO_rec_por {A B C P : Type} {f : A -> B} {g : A -> C}
  (l' : B -> P) (r' : C -> P) (pp' : l' o f == r' o g) (c : C)
  : PO_rec P l' r' pp' (por c) = r' c
  := idpath.
