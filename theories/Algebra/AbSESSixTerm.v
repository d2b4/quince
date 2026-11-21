(** The contravariant six-term sequence of [Hom] and [Ext], at the
    [Hom] groups. A short exact sequence [A -> E -> B] and a coefficient
    group [G] give the sequence
    [0 -> Hom(B, G) -> Hom(E, G) -> Hom(A, G) -> Ext(B, G) -> ...],
    the first two maps precomposition with [E]'s projection and its
    inclusion, the third pushing [E] out along a map [A -> G]. This file
    proves it exact at [Hom(B, G)], [Hom(E, G)] and [Hom(A, G)]; the
    spots at [Ext(B, G)] and [Ext(E, G)] are [AbSESSixTermExt]. At
    [Hom(A, G)], a map [a : A -> G] along which [E] pushes out to the
    split sequence extends over [E], by the first coordinate of the
    splitting.

    Re-proved from Coq-HoTT Algebra.AbSES.SixTerm
    ([isexact_abses_sixterm_i], [isexact_ext_contra_sixterm_ii],
    [abses_pushout_trivial_factors_inclusion],
    [isexact_ext_contra_sixterm_iii]). Differences: exactness is
    GroupExact's [IsGroupExact] of homomorphisms, upstream's
    [IsExact (Tr (-1))] of pointed maps, so the first spot is
    injectivity of precomposition with a surjection; the extension in
    [abses_pushout_trivial_factors_inclusion] is checked on the first
    coordinate of [A' × B] alone, where Coq-HoTT embeds into the
    biproduct and checks both; precomposition is [AbHom]'s
    [hom_precompose], not [fmap10] of [ab_hom] on [Group^op].
    Exactness at [Hom(E, G)], [isexact_ext_contra_sixterm_ii], assumes
    [Funext], as Coq-HoTT's does, and descends through
    [AbSESKernel.abses_cokernel_iso].

    Contents:
    1. Exactness at [Hom(B, G)]
    2. Exactness at [Hom(E, G)]
    3. Exactness at [Hom(A, G)]

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbSES.SixTerm
    (`isexact_abses_sixterm_i` to `isexact_ext_contra_sixterm_iii`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 248 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.SeparatedTrunc.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom AbHom KernelImage GroupExact QuotientGroup Biproduct
  AbGroupPath AbSES AbSESPath AbSESMorphism AbSESKernel AbSESPushout AbSESPushoutLaws AbExt.

Section SixTerm.

  Context {B A G : AbGroup} (E : AbSES B A).

  Local Notation hom X Y := (hom_carrier (opA := abgroup_op X) (opB := abgroup_op Y)).
  Local Notation abhom X Y := (ab_hom (opA := abgroup_op X) (opB := abgroup_op Y)
    (eB := abgroup_unit Y) (invB := abgroup_inv Y)).

  (** Precomposition with [E]'s projection and inclusion. *)
  Local Notation hom_p := (hom_precompose (opB := abgroup_op G) (abses_projection E)).
  Local Notation hom_i := (hom_precompose (opB := abgroup_op G) (abses_inclusion E)).

  Local Instance isgrouphom_hom_p `{Funext}
    : IsGroupHom (abgroup_op (abhom B G)) (abgroup_op (abhom E G)) hom_p
    := isgrouphom_precompose _.

  Local Instance isgrouphom_hom_i `{Funext}
    : IsGroupHom (abgroup_op (abhom E G)) (abgroup_op (abhom A G)) hom_i
    := isgrouphom_precompose _.

  (** * 1. Exactness at [Hom(B, G)] *)

  (** [0 -> Hom(B, G) -> Hom(E, G)] is exact: [E]'s projection is
      surjective, so precomposing with it is injective. *)
  Theorem isexact_abses_sixterm_i `{Funext}
    : IsGroupExact (eC := abgroup_unit (abhom E G))
        (grp_trivial_rec (eA := abgroup_unit (abhom B G))) hom_p.
  Proof.
    apply (snd (iff_grp_isexact_injective _)).
    intros f g q. apply path_hom. intro b.
    pose proof (@center _ (issurjection_abses_projection (i := abses_inclusion E) b)) as m.
    strip_truncations; destruct m as [e r].
    refine (ap f.1 r^ @ _ @ ap g.1 r).
    exact (ap10 (ap pr1 q) e).
  Qed.

  (** * 2. Exactness at [Hom(E, G)] *)

  (** A map [g : E -> G] vanishing on [A] factors through [B], as the
      map out of the cokernel of [A -> E]. *)
  Definition abses_hom_descend `{Funext} (g : hom E G)
    (k : forall a, g.1 (abses_inclusion E a) = abgroup_unit G)
    : hom B G.
  Proof.
    pose (iso := abses_cokernel_iso (abses_inclusion E) (abses_projection E)
                   (isexact_abses _ _)).
    pose (q := quotient_rec (image (abses_inclusion E)) g.1 (IsGroupHom0 := g.2)
                 (fun e m => Trunc_rec (fun r => ap g.1 (r.2)^ @ k r.1) m)).
    exact (q o abgroup_iso_inverse iso; isgrouphom_compose (abgroup_iso_inverse iso) q).
  Defined. (* data: the factorisation, read by isexact_ext_contra_sixterm_ii *)

  Lemma abses_hom_descend_beta `{Funext} (g : hom E G)
    (k : forall a, g.1 (abses_inclusion E a) = abgroup_unit G) (e : E)
    : (abses_hom_descend g k).1 (abses_projection E e) = g.1 e.
  Proof.
    exact (ap (quotient_rec _ g.1 _) (abses_cokernel_iso_inv_beta _ _ _ e)).
  Qed.

  (** [Hom(B, G) -> Hom(E, G) -> Hom(A, G)] is exact. *)
  Theorem isexact_ext_contra_sixterm_ii `{Funext}
    : IsGroupExact (eC := abgroup_unit (abhom A G)) hom_p hom_i.
  Proof.
    snapply Build_IsGroupExact.
    - intro f. apply path_hom. intro a.
      exact (ap f.1 (iscomplex_abses E a) @ grouphom_unit f.1 (IsGroupHom0 := f.2)).
    - intros g q.
      pose (k := fun a => ap10 (ap pr1 q) a).
      refine (tr (abses_hom_descend g k; _)).
      apply path_hom. exact (abses_hom_descend_beta g k).
  Qed.

  (** * 3. Exactness at [Hom(A, G)] *)

  (** If pushing [E] out along [α] splits, [α] extends over [E]'s
      inclusion: by the first coordinate of the splitting at [E]. *)
  Lemma abses_pushout_trivial_factors_inclusion `{Univalence} {A' : AbGroup} (alpha : A -> A')
    `{!IsGroupHom (abgroup_op A) (abgroup_op A') alpha}
    : abses_pushout alpha E = abses_split B A'
      -> {phi : hom E A' & forall a, alpha a = phi.1 (abses_inclusion E a)}.
  Proof.
    intro p.
    destruct (equiv_path_abses_iso^-1 p) as [phi [h k]].
    pose (u := fun x : abses_split B A' => fst x).
    pose (r := abses_pushout_inr alpha E).
    pose proof (_ : IsGroupHom (abgroup_op (abses_split B A')) (abgroup_op A') u).
    pose proof (_ : IsGroupHom (abgroup_op E) (abgroup_op (abses_pushout alpha E)) r).
    exists (u o phi o r; isgrouphom_compose r (u o phi) (IsGroupHom1 := isgrouphom_compose phi u)).
    intro a.
    refine (_ @ ap (fun x => u (phi x)) (left_square (abses_pushout_morphism E alpha) a)).
    exact (ap fst (h (alpha a)))^.
  Defined. (* data: the extension, read by isexact_ext_contra_sixterm_iii *)

  (** [Hom(E, G) -> Hom(A, G) -> Ext(B, G)] is exact. *)
  Theorem isexact_ext_contra_sixterm_iii `{Univalence}
    : IsGroupExact (eC := abext_zero B G) hom_i (abses_pushout_ext E).
  Proof.
    snapply Build_IsGroupExact.
    - intro g. apply (ap tr).
      exact (abses_pushout_component3_id
               (abses_pushout_trivial_morphism E _ g.1 (IsGroupHom1 := g.2) (fun _ => idpath))
               (fun _ => idpath)).
    - intros alpha q.
      pose proof ((equiv_path_Tr _ _)^-1 q) as m.
      strip_truncations.
      destruct (abses_pushout_trivial_factors_inclusion alpha.1 (IsGroupHom0 := alpha.2) m)
        as [phi r].
      refine (tr (phi; _)).
      apply path_hom. intro a. exact (r a)^.
  Qed.

End SixTerm.

Example abses_hom_descend_apply `{Funext} {B A G : AbGroup} (E : AbSES B A)
  (g : hom_carrier (opA := abgroup_op E) (opB := abgroup_op G))
  (k : forall a, g.1 (abses_inclusion E a) = abgroup_unit G) (b : B)
  : (abses_hom_descend E g k).1 b
    = quotient_rec (image (abses_inclusion E)) g.1 (IsGroupHom0 := g.2)
        (fun e m => Trunc_rec (fun r => ap g.1 (r.2)^ @ k r.1) m)
        (abgroup_iso_inverse (abses_cokernel_iso _ _ (isexact_abses _ _)) b)
  := idpath.

Example abses_pushout_trivial_factors_inclusion_apply `{Univalence} {B A A' : AbGroup}
  (E : AbSES B A) (alpha : A -> A') `{!IsGroupHom (abgroup_op A) (abgroup_op A') alpha}
  (p : abses_pushout alpha E = abses_split B A') (e : E)
  : (abses_pushout_trivial_factors_inclusion E alpha p).1.1 e
    = fst ((equiv_path_abses_iso^-1 p).1 (abses_pushout_inr alpha E e))
  := idpath.
