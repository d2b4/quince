(** The syntactic category R(T) of a regular theory. Its objects are
    formulas in context [(n, p)]; a morphism [(m, p) → (k, q)] is a
    provably functional formula [γ(x̄, ȳ)] from [p] to [q], up to
    provable equivalence [γ ⊣⊢ γ'], a set quotient; composition is
    [∃ȳ (γ(x̄, ȳ) ∧ χ(ȳ, z̄))] and the identity [p(x̄) ∧ x̄ = x̄']. The
    quotient makes the laws of Logic/RegularLaws.v, which hold up to
    provable equivalence, equations.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 6, pp. 26-27.
    Butz also quotients the objects by provable equivalence, adding on
    p. 27 that this "was not necessary (see Exercise E.13)"; here they
    are kept as formulas, so that R(T) is a precategory whose
    provably equivalent objects are isomorphic rather than equal. A
    context is a length [n], the language having one sort, where
    Butz's is a list of sorts.

    Contents:
    1. Morphisms: functional formulas up to provable equivalence
    2. The precategory R(T)
    3. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Colimits.Quotient Spaces.Nat.Core.
From Quince.Categories Require Import Category.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularFunctional
  RegularCompose RegularLaws.

(** * 1. Morphisms: functional formulas up to provable equivalence *)

Section Morphisms.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.

  (** Formulas in context. *)
  Definition rt_ob : Type := { n : nat & rform Sg n }.

  Definition rfun (a b : rt_ob) : Type := { γ : rform Sg (b.1 + a.1)%nat & RFunctional T a.2 b.2 γ }.

  (** Provable equivalence of the underlying formulas. *)
  Definition rfun_equiv {a b : rt_ob} (f g : rfun a b) : Type := rderiv T f.1 g.1 * rderiv T g.1 f.1.

  Definition rt_hom (a b : rt_ob) : Type := Quotient (@rfun_equiv a b).

  Definition rfun_id (a : rt_ob) : rfun a a := (rid_form a.2; rid_functional T a.2).

  Definition rfun_comp {a b c : rt_ob} (f : rfun a b) (g : rfun b c) : rfun a c
    := (rcomp f.1 g.1; rcomp_functional T f.2 g.2).

  (** Composition respects provable equivalence in each factor. *)
  Definition rfun_comp_equiv_l {a b c : rt_ob} {f f' : rfun a b} (g : rfun b c)
    (e : rfun_equiv f f') : rfun_equiv (rfun_comp f g) (rfun_comp f' g)
    := (rd_rcomp_mono T (fst e) (rd_refl _), rd_rcomp_mono T (snd e) (rd_refl _)).

  Definition rfun_comp_equiv_r {a b c : rt_ob} (f : rfun a b) {g g' : rfun b c}
    (e : rfun_equiv g g') : rfun_equiv (rfun_comp f g) (rfun_comp f g')
    := (rd_rcomp_mono T (rd_refl _) (fst e), rd_rcomp_mono T (rd_refl _) (snd e)).

  (** Composition on classes. *)
  Definition rt_comp {a b c : rt_ob} (f : rt_hom a b) (g : rt_hom b c) : rt_hom a c.
  Proof.
    revert f. srefine (Quotient_rec _ _ (fun f => _) _).
    - exact (Quotient_rec _ _ (fun g => class_of _ (rfun_comp f g))
               (fun g g' e => qglue (rfun_comp_equiv_r f e)) g).
    - intros f f' e. revert g. srapply Quotient_ind_hprop. intro g.
      exact (qglue (rfun_comp_equiv_l g e)).
  Defined. (* computes: [rt_comp_class] *)

  Example rt_comp_class {a b c : rt_ob} (f : rfun a b) (g : rfun b c)
    : rt_comp (class_of _ f) (class_of _ g) = class_of _ (rfun_comp f g)
    := idpath.

End Morphisms.

(** * 2. The precategory R(T) *)

Section SynCat.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.

  #[local] Instance rt_hom_inst : Hom (rt_ob (Sg := Sg)) := rt_hom T.
  #[local] Instance rt_id_inst : CatId (rt_ob (Sg := Sg)) := fun a => class_of _ (rfun_id T a).
  #[local] Instance rt_comp_inst : CatComp (rt_ob (Sg := Sg)) := fun a b c f g => rt_comp T f g.

  #[local] Instance rt_isprecategory : IsPreCategory (rt_ob (Sg := Sg)).
  Proof.
    snapply Build_IsPreCategory.
    - intros a b. unfold hom, rt_hom_inst, rt_hom. exact _.
    - intros a b f. revert f. srapply Quotient_ind_hprop. intro f.
      exact (@qglue _ (rfun_equiv T) (rfun_comp T (rfun_id T a) f) f
               (rd_rcomp_id_l T, rd_rcomp_id_l_inv T f.2)).
    - intros a b f. revert f. srapply Quotient_ind_hprop. intro f.
      exact (@qglue _ (rfun_equiv T) (rfun_comp T f (rfun_id T b)) f
               (rd_rcomp_id_r T, rd_rcomp_id_r_inv T f.2)).
    - intros a b c d f g h.
      revert f. srapply Quotient_ind_hprop. intro f.
      revert g. srapply Quotient_ind_hprop. intro g.
      revert h. srapply Quotient_ind_hprop. intro h.
      exact (@qglue _ (rfun_equiv T) (rfun_comp T f (rfun_comp T g h)) (rfun_comp T (rfun_comp T f g) h)
               (rd_rcomp_assoc_inv T f.1 g.1 h.1, rd_rcomp_assoc T f.1 g.1 h.1)).
  Qed.

  (** Butz's R(T). *)
  Definition rt_cat : PreCategory := Build_PreCategory (rt_ob (Sg := Sg)) _ _ _ _.

End SynCat.

(** * 3. Examples *)

(** The empty context with [⊤] is an object. *)
Example rt_ob_top {Sg : FolSig} : rt_ob (Sg := Sg) := (0%nat; rtop).

Example rfun_id_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) (a : rt_ob)
  : rfun_id T a = (rid_form a.2; rid_functional T a.2) := idpath.

Example rfun_comp_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b c : rt_ob}
  (f : rfun T a b) (g : rfun T b c)
  : (rfun_comp T f g).1 = rcomp f.1 g.1 := idpath.

Example rfun_comp_equiv_l_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b c : rt_ob}
  {f f' : rfun T a b} (g : rfun T b c) (e : rfun_equiv T f f')
  : fst (rfun_comp_equiv_l T g e) = rd_rcomp_mono T (fst e) (rd_refl _) := idpath.

Example rfun_comp_equiv_r_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b c : rt_ob}
  (f : rfun T a b) {g g' : rfun T b c} (e : rfun_equiv T g g')
  : snd (rfun_comp_equiv_r T f e) = rd_rcomp_mono T (rd_refl _) (snd e) := idpath.

(** Identity and composition of R(T) on representatives. *)
Example rt_cat_id `{Funext} {Sg : FolSig} (T : RegTheory Sg) (a : rt_ob)
  : @cat_id (rt_cat T) _ _ a = class_of _ (rfun_id T a) := idpath.

Example rt_cat_comp `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b c : rt_ob}
  (f : rfun T a b) (g : rfun T b c)
  : @cat_comp (rt_cat T) _ _ a b c (class_of _ f) (class_of _ g) = class_of _ (rfun_comp T f g)
  := idpath.
