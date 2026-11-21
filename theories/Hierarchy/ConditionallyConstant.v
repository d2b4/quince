(** Varieties of constant function. The fixed points of a weakly
    constant endofunction form a proposition, equivalent to [merely X];
    so a type has a weakly constant endofunction exactly when it has
    split support, [merely X -> X]. A function is conditionally
    constant when it factors through [merely X]: constant functions
    are, the conditionally constant functions are the maps out of
    [merely X], and a function is when it factors through a
    proposition, or through a type contractible whenever [X] is
    inhabited; a weakly constant function is when its domain is
    collapsible or its codomain a set. N. Kraus, M. Escardó, T. Coquand
    and T. Altenkirch, "Notions of anonymous existence in Martin-Löf
    type theory", arXiv:1610.03346v2, Section 4: [ishprop_fix_wconst]
    is Lemma 4.1 (the Fixed Point Lemma, p. 12), [equiv_fix_merely]
    Corollary 4.4 and [splitsupp_collapsible], [collapsible_splitsupp]
    Theorem 4.5 (p. 14).

    Re-proved from Coq-HoTT (commit fd312335), module
    Truncations.Constant, lines 1–138; the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md). The maps out of [merely X] into a set
    are Hierarchy/MerelyRecHSet.

    Contents:
    1. Fixed points of weakly constant endofunctions
    2. Conditionally constant functions
    3. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Truncations.Constant (lines 1–138);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 119 upstream lines;
    mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Extensions Factorization.
From HoTT Require Import Truncations.Core Modalities.Modality.

Local Open Scope path_scope.
Local Open Scope trunc_scope.

(** * 1. Fixed points of weakly constant endofunctions *)

(** Recall that a function [f : X -> Y] is *weakly constant*, [WeaklyConstant f], if [forall x y, f x = f y].  We show, following Kraus, Escardó, Coquand, and Altenkirch, that the type of fixed points of a weakly constant endofunction is an hprop.  However, to avoid potential confusion with [Coq.Init.Wf.Fix], instead of their notation [Fix], we denote this type by [FixedBy]. *)

Definition FixedBy {X : Type} (f : X -> X) := {x : X & f x = x}.

Instance ishprop_fix_wconst {X : Type} (f : X -> X)
  {wc : WeaklyConstant f}
  : IsHProp (FixedBy f).
Proof.
  apply hprop_inhabited_contr; intros [x0 p0].
  refine (contr_equiv' {x:X & f x0 = x} _); unfold FixedBy.
  apply equiv_functor_sigma_id. intros x.
  apply equiv_concat_l.
  apply wconst.
Qed.

(** It follows that if a type [X] admits a weakly constant endofunction [f], then [FixedBy f] is equivalent to [merely X]. *)
Definition equiv_fix_merely {X : Type} (f : X -> X)
  {wc : WeaklyConstant f}
  : FixedBy f <~> merely X.
Proof.
  apply equiv_iff_hprop.
  - intros [x p]; exact (tr x).
  - apply Trunc_rec; intros x.
    exists (f x).
    apply wconst.
Defined. (* data: an equivalence *)

(** Therefore, a type is collapsible (admits a weakly constant endomap) if and only if [merely X -> X] (it has "split support"). *)
Definition splitsupp_collapsible {X} `{Collapsible X}
  : merely X -> X.
Proof.
  refine (_ o (equiv_fix_merely collapse)^-1).
  exact pr1.
Defined. (* data: a map *)

Definition collapsible_splitsupp {X} (s : merely X -> X)
  : Collapsible X.
Proof.
  refine (Build_Collapsible _ (s o tr) _); intros x y.
  apply (ap s), path_ishprop.
Defined. (* data: a weakly constant endomap *)

(** * 2. Conditionally constant functions *)

(** We say that [f] is *conditionally constant* if it factors through the propositional truncation [merely X], and *constant* if it factors through [Unit]. *)

Definition ConditionallyConstant {X Y : Type} (f : X -> Y)
  := ExtensionAlong (@tr (-1) X) (fun _ => Y) f.

(** We don't yet have a need for a predicate [Constant] on functions; we do already have the operation [const] which constructs the constant function at a given point.  Every such constant function is, of course, conditionally constant. *)
Definition cconst_const {X Y} (y : Y)
  : ConditionallyConstant (@const X Y y).
Proof.
  exists (const y); intros x; reflexivity.
Defined. (* data: an extension *)

(** The type of conditionally constant functions is equivalent to [merely X -> Y]. *)
Definition equiv_cconst_from_merely `{Funext} (X Y : Type)
  : { f : X -> Y & ConditionallyConstant f } <~> (merely X -> Y).
Proof.
  refine (_ oE (equiv_sigma_symm _)).
  exact (equiv_sigma_contr _).
Defined. (* data: an equivalence *)

(** If a function factors through any hprop, it is conditionally constant. *)
Definition cconst_factors_hprop {X Y : Type} (f : X -> Y)
  (P : Type) `{IsHProp P}
  (g : X -> P) (h : P -> Y) (p : h o g == f)
  : ConditionallyConstant f.
Proof.
  pose (g' := Trunc_rec g : merely X -> P).
  exists (h o g'); intros x.
  apply p.
Defined. (* data: an extension *)

(** Thus, if it factors through a type that [X] implies is contractible, then it is also conditionally constant. *)
Definition cconst_factors_contr `{Funext}  {X Y : Type} (f : X -> Y)
  (P : Type) {Pc : X -> Contr P}
  (g : X -> P) (h : P -> Y) (p : h o g == f)
  : ConditionallyConstant f.
Proof.
  assert (merely X -> IsHProp P).
  { apply Trunc_rec.            (** Uses funext *)
    intros x; pose (Pc x); exact istrunc_succ. }
  pose (g' := Trunc_ind (fun _ => P) g : merely X -> P).
  exists (h o g'); intros x.
  apply p.
Defined. (* data: an extension *)

(** Any weakly constant function with collapsible domain is conditionally constant. *)
Definition cconst_wconst_collapsible {X Y : Type} `{Collapsible X}
  (f : X -> Y) {wc : WeaklyConstant f}
  : ConditionallyConstant f.
Proof.
  exists (f o splitsupp_collapsible); intros x.
  unfold splitsupp_collapsible; simpl.
  apply wconst.
Defined. (* data: an extension *)

(** The image of a weakly constant function with hset codomain is an hprop. In fact, we just need to assume that [merely X -> IsHSet Y]. *)
Local Instance hprop_image_wconst_hset_if_merely_domain {X Y : Type} (f : X -> Y)
  {Ys : merely X -> IsHSet Y} {wc: WeaklyConstant f}
  : IsHProp (image (-1) f).
Proof.
  apply hprop_allpath.
  intros [b m] [b' m'].
  apply path_sigma_hprop; cbn.
  assert (Ys' : IsHSet Y).
  { apply Ys. strip_truncations. exact (tr m.1). }
  strip_truncations.
  destruct m as [x p], m' as [x' p'].
  exact (p^ @ wc x x' @ p').
Qed.

(** When [merely X -> IsHSet Y], any weakly constant function [X -> Y] is conditionally constant. *)
Definition cconst_wconst_hset_if_merely_domain {X Y : Type} (f : X -> Y)
  {Ys : merely X -> IsHSet Y} {wc: WeaklyConstant f}
  : ConditionallyConstant f.
Proof.
  srapply (cconst_factors_hprop f (image (-1) f)).
  - apply factor1.
  - apply factor2.
  - apply fact_factors.
Defined. (* data: an extension, through which [merely_rec_hset] computes *)

(** The previous result will be most often used when we know [Y] is an hset, so we specialize to this case. *)
Definition cconst_wconst_hset {X Y : Type} (f : X -> Y)
  {Ys : IsHSet Y} {wc : WeaklyConstant f}
  : ConditionallyConstant f
  := cconst_wconst_hset_if_merely_domain f (Ys:=fun _ => Ys).

(** * 3. Examples *)

(** The fixed points of the constant endofunction at [true] on [Bool]
    are [merely Bool], so [true] is one. *)
Example fixedby_const_true : FixedBy (fun _ : Bool => true)
  := (true; idpath).

(** A constant function factors through [merely X] at its value. *)
Example cconst_const_value (y : Bool) (u : merely Unit)
  : (cconst_const (X := Unit) y).1 u = y := idpath.
