(** Types, terms and substitutions of a category with families carried
    along paths of contexts. A strict morphism preserves the empty
    context and comprehension up to paths of contexts, so comparing two
    of them moves types, terms (read with their types) and substitutions
    along such paths. Substitution commutes with carrying all three; a
    path [Γ = Γ'] with a path from the carried [A] to [A'] gives
    [Γ.A = Γ'.A'], along which [p] and the generic term [q] go to [p]
    and [q]; and an element [(s, a)] of [cwf_ext_data], the shape of
    [(p, q)], is determined by [s] and [a] with its type.

    Original. Used by the initiality of the renamings among unityped
    categories with families and of the free simply typed one, after
    Castellan, Clairambault and Dybjer, "Categories with families:
    unityped, simply typed, dependently typed", arXiv 1904.00827v2,
    Propositions 1 and 4 (pages 12 and 18).

    Contents:
    1. Terms with their types along a path of types
    2. Along paths of contexts
    3. Comprehensions along paths of contexts

    Layer: TypeTheory.
    Dependencies: CwF, CwFMorphism, CwFWeaken, NaturalModelCwF;
    Categories Category, Functor, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFMorphism CwFWeaken NaturalModelCwF.

Section Transport.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).
  Local Notation sub := (total_tm_fmor M).

  (** * 1. Terms with their types along a path of types *)

  Lemma total_transport_fwd {Δ : C} {B B' : Ty Δ} (e : B = B') (b : Tm (Δ; B))
    : ((B'; transport (fun B'' => Tm (Δ; B'')) e b) : TT Δ) = (B; b).
  Proof. destruct e. reflexivity. Qed.

  (** Two elements of [cwf_ext_data] are equal when their substitutions
      are and their terms are, with their types. *)
  Lemma path_cwf_ext_data {Γ X : C} {A : Ty Γ} (x y : cwf_ext_data M Γ A X) (e : x.1 = y.1)
    (f : ((ty_subst Ty x.1 A; x.2) : TT X) = (ty_subst Ty y.1 A; y.2))
    : x = y.
  Proof.
    destruct x as [s a], y as [s' a']; cbn in *. destruct e. apply ap.
    exact (total_path_transport M idpath a a' f).
  Qed.

  (** * 2. Along paths of contexts *)

  (** A substitution carried along paths of its source and target. *)
  Definition hom_transport {X X' Y Y' : C} (e : X = X') (f : Y = Y') (h : hom X Y) : hom X' Y'
    := transport (fun Y'' => hom X' Y'') f (transport (fun X'' => hom X'' Y) e h).

  Example hom_transport_idpath {X Y : C} (h : hom X Y) : hom_transport idpath idpath h = h
    := idpath.

  Lemma sub_transport {X X' Y Y' : C} (e : X = X') (f : Y = Y') (h : hom X Y) (z : TT Y)
    : transport TT e (sub h z) = sub (hom_transport e f h) (transport TT f z).
  Proof. destruct e, f. reflexivity. Qed.

  Lemma ty_subst_transport {X X' Y Y' : C} (e : X = X') (f : Y = Y') (h : hom X Y) (A : Ty Y)
    : transport (fun Z => Ty Z) e (ty_subst Ty h A) = ty_subst Ty (hom_transport e f h) (transport (fun Z => Ty Z) f A).
  Proof. destruct e, f. reflexivity. Qed.

  Lemma hom_transport_pp {X X' X'' Y Y' Y'' : C} (e : X = X') (e' : X' = X'') (f : Y = Y')
    (f' : Y' = Y'') (h : hom X Y)
    : hom_transport (e @ e') (f @ f') h = hom_transport e' f' (hom_transport e f h).
  Proof. destruct e, e', f, f'. reflexivity. Qed.

  (** * 3. Comprehensions along paths of contexts *)

  (** [Γ.A = Γ'.A'] along [Γ = Γ'] and a path from [A] carried to [A']. *)
  Definition ext_path {Γ Γ' : C} (e : Γ = Γ') (A : Ty Γ) (A' : Ty Γ') (r : transport (fun Z => Ty Z) e A = A')
    : cwf_ext M Γ A = cwf_ext M Γ' A'.
  Proof.
    destruct e. exact (ap (cwf_ext M Γ) r).
  Defined. (* computes: [ext_path_p] and [ext_path_q] reduce it at [idpath] *)

  Lemma ext_path_p {Γ Γ' X : C} (e : Γ = Γ') (A : Ty Γ) (A' : Ty Γ') (r : transport (fun Z => Ty Z) e A = A')
    (f : X = cwf_ext M Γ A) (h : hom X Γ) (hp : transport (fun X' => hom X' Γ) f h = cwf_p M Γ A)
    : hom_transport (f @ ext_path e A A' r) e h = cwf_p M Γ' A'.
  Proof.
    destruct e. revert X f h hp. snapply paths_ind_r. cbn. intros h hp.
    unfold hom_transport. rewrite concat_1p. destruct hp^. cbn in r. destruct r. reflexivity.
  Qed.

  Lemma ext_path_q {Γ Γ' X : C} (e : Γ = Γ') (A : Ty Γ) (A' : Ty Γ') (r : transport (fun Z => Ty Z) e A = A')
    (f : X = cwf_ext M Γ A) (z : TT X) (hq : transport TT f z = cwf_total_el M Γ A)
    : transport TT (f @ ext_path e A A' r) z = cwf_total_el M Γ' A'.
  Proof.
    refine (transport_pp TT _ _ z @ ap (transport TT _) hq @ _).
    destruct e. cbn in r. destruct r. reflexivity.
  Qed.

  (** The two components of an element of [cwf_ext_data] carried along a path. *)
  Lemma transport_cwf_ext_data {Γ X X' : C} {A : Ty Γ} (e : X = X') (x : cwf_ext_data M Γ A X)
    : (transport (cwf_ext_data M Γ A) e x).1 = transport (fun Y => hom Y Γ) e x.1
      /\ ((ty_subst Ty (transport (cwf_ext_data M Γ A) e x).1 A;
           (transport (cwf_ext_data M Γ A) e x).2) : TT X')
         = transport TT e (ty_subst Ty x.1 A; x.2).
  Proof. destruct e. split; reflexivity. Qed.

End Transport.

Arguments ext_path {_ C} M {Γ Γ'} e A A' r.
