(** Univalence lifted to the precategories of [SigmaCategory]. A
    precategory induced along an embedding into a univalent category is
    univalent, so a full subcategory over a family of propositions is.
    When the extra data on morphisms is uniquely given on isomorphisms,
    a wide precategory is univalent exactly when its base is. A
    Σ-precategory over a univalent base is univalent when the paths
    between the extra data on an object are its isomorphisms lying over
    the identity.

    Re-proved from Coq-HoTT Categories.Category.Sigma.Univalent
    ([iscategory_sig_obj], [iscategory_sig_mor],
    [iscategory_from_sig_mor], [isequiv_iscategory_sig_mor],
    [iscategory_sig]); Jason Gross. The lifts are proved by comparing
    the types of isomorphisms, where Coq-HoTT composes the
    [issig_full_isomorphic] equivalences. For the Σ-precategory over
    both families the hypothesis is stated on the isomorphisms of the
    Σ-precategory over the identity of the base, where Coq-HoTT states
    it on the extra data, a pair of morphism data with two equations,
    and the proof contracts the based isomorphisms of the base, where
    Coq-HoTT decomposes the isomorphisms by hand ([iso_A'_code],
    [iso_A'_decode]).

    Contents:
    1. Induced precategories along embeddings; full subcategories
    2. Wide precategories
    3. Σ-precategories

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Category.Sigma.Univalent;
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 362 upstream lines;
    reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber.
From Quince.Categories Require Import Category Iso Univalent FullyFaithful
  CategoryEquality Slice SigmaCategory.

(** A path between isomorphisms is a path between their morphisms. *)
Definition equiv_path_iso {C : PreCategory} {a b : C} (s t : Iso a b)
  : (iso_mor s = iso_mor t) <~> (s = t)
  := equiv_iff_hprop (path_iso s t) (ap iso_mor).

(** * 1. Induced precategories along embeddings; full subcategories *)

Section Induced.

  Context (C : PreCategory) {X : Type} (j : X -> C).

  Local Notation D := (induced_precategory C j).

  (** The isomorphisms of the induced precategory are those of [C]. *)
  Definition induced_iso_equiv (a b : X) : @Iso D a b <~> Iso (j a) (j b).
  Proof.
    snapply (equiv_adjointify (functor_on_iso (induced_functor C j))).
    - intro s.
      exact (Build_Iso D a b (iso_mor s)
               (Build_IsIso D a b _ (iso_inv (iso_is_iso s)) (iso_sect (iso_is_iso s))
                  (iso_retr (iso_is_iso s)))).
    - intro s. apply path_iso. reflexivity.
    - intro s. apply path_iso. reflexivity.
  Defined. (* data: the Example below computes with it *)

  Example induced_iso_equiv_mor (a b : X) (s : @Iso D a b)
    : iso_mor (induced_iso_equiv a b s) = iso_mor s := idpath.

  Lemma induced_iso_equiv_idtoiso {a b : X} (p : a = b)
    : induced_iso_equiv a b (@idtoiso D a b p) = idtoiso (ap j p).
  Proof. destruct p. apply path_iso. reflexivity. Qed.

  Theorem isunivalent_induced `{!IsEmbedding j} (U : IsUnivalent C) : IsUnivalent D.
  Proof.
    intros a b. pose proof (U (j a) (j b)).
    refine (isequiv_homotopic ((induced_iso_equiv a b)^-1 o idtoiso o ap j) _).
    intro p. apply moveR_equiv_V. exact (induced_iso_equiv_idtoiso p)^.
  Qed.

End Induced.

(** A full subcategory over a family of propositions on a univalent
    category is univalent. The converse fails: with the empty family
    every full subcategory is univalent. *)
Theorem isunivalent_full_subcategory (A : PreCategory) (Pobj : A -> Type)
  `{forall a, IsHProp (Pobj a)} (U : IsUnivalent A)
  : IsUnivalent (full_subcategory A Pobj).
Proof.
  snapply isunivalent_induced; [| exact U].
  intro a. exact (istrunc_equiv_istrunc _ (hfiber_fibration a Pobj)).
Qed.

(** * 2. Wide precategories *)

Section Wide.

  Context (A : PreCategory) (Pmor : forall a b : A, hom a b -> Type)
    `{HPmor : forall a b : A, IsHSet (sig (Pmor a b))}
    (Pid : forall a : A, Pmor a a (cat_id a))
    (Pcomp : forall (a b c : A) (f : hom a b) (g : hom b c),
        Pmor a b f -> Pmor b c g -> Pmor a c (cat_comp f g)).

  Local Notation mor a b := (sig (Pmor a b)).
  Local Notation wid a := (cat_id a; Pid a).
  Local Notation wcomp f g := (cat_comp f.1 g.1; Pcomp _ _ _ f.1 g.1 f.2 g.2).

  Context
    (P_id_left : forall (a b : A) (f : mor a b), wcomp (wid a) f = f)
    (P_id_right : forall (a b : A) (f : mor a b), wcomp f (wid b) = f)
    (P_assoc : forall (a b c d : A) (f : mor a b) (g : mor b c) (h : mor c d),
        wcomp f (wcomp g h) = wcomp (wcomp f g) h).

  (** The extra data is uniquely given on every isomorphism. *)
  Context (Hiso : forall (a b : A) (f : hom a b), IsIso f -> Contr (Pmor a b f)).

  Local Notation W := (wide_precategory A Pmor Pid Pcomp P_id_left P_id_right P_assoc).
  Local Notation F := (wide_pr1 A Pmor Pid Pcomp P_id_left P_id_right P_assoc).

  Local Definition contr_id (a : A) : Contr (Pmor a a (cat_id a))
    := Hiso a a _ (iso_is_iso (iso_id a)).

  (** An isomorphism of [A] with its unique extra data. *)
  Definition wide_iso_lift {a b : A} (e : Iso a b) : @Iso W a b.
  Proof.
    pose (e' := iso_inverse e).
    snapply (Build_Iso W a b (iso_mor e; @center _ (Hiso _ _ _ (iso_is_iso e)))).
    snapply (Build_IsIso W a b _ (iso_mor e'; @center _ (Hiso _ _ _ (iso_is_iso e')))).
    - exact (path_sigma' _ (iso_sect (iso_is_iso e)) (@path_contr _ (contr_id a) _ _)).
    - exact (path_sigma' _ (iso_retr (iso_is_iso e)) (@path_contr _ (contr_id b) _ _)).
  Defined. (* data: [wide_iso_equiv] is built on it *)

  (** The isomorphisms of the wide precategory are those of [A]. *)
  Definition wide_iso_equiv (a b : A) : @Iso W a b <~> Iso a b.
  Proof.
    snapply (equiv_adjointify (functor_on_iso F) wide_iso_lift).
    - intro e. apply path_iso. reflexivity.
    - intro s. apply path_iso.
      exact (path_sigma' _ idpath
               (@path_contr _ (Hiso _ _ _ (iso_is_iso (functor_on_iso F s))) _ _)).
  Defined. (* data: the Example below computes with it *)

  Example wide_iso_equiv_mor (a b : A) (s : @Iso W a b)
    : iso_mor (wide_iso_equiv a b s) = (iso_mor s).1 := idpath.

  Lemma wide_iso_equiv_idtoiso {a b : A} (p : a = b)
    : wide_iso_equiv a b (@idtoiso W a b p) = idtoiso p.
  Proof. destruct p. apply path_iso. reflexivity. Qed.

  Theorem isunivalent_wide (U : IsUnivalent A) : IsUnivalent W.
  Proof.
    intros a b. pose proof (U a b).
    refine (isequiv_homotopic ((wide_iso_equiv a b)^-1 o idtoiso) _).
    intro p. apply moveR_equiv_V. exact (wide_iso_equiv_idtoiso p)^.
  Qed.

  Theorem isunivalent_of_wide (U : IsUnivalent W) : IsUnivalent A.
  Proof.
    intros a b. pose proof (U a b).
    exact (isequiv_homotopic (wide_iso_equiv a b o idtoiso) wide_iso_equiv_idtoiso).
  Qed.

  Theorem equiv_isunivalent_wide `{Funext} : IsUnivalent A <~> IsUnivalent W.
  Proof. exact (equiv_iff_hprop isunivalent_wide isunivalent_of_wide). Qed.

End Wide.

(** * 3. Σ-precategories *)

Section Sigma.

  Context (A : PreCategory) (Pobj : A -> Type).

  Local Notation obj := (sig Pobj).

  Context (Pmor : forall s d : obj, @hom A _ s.1 d.1 -> Type)
    `{HPmor : forall s d : obj, IsHSet (sig (Pmor s d))}
    (Pid : forall s : obj, Pmor s s (cat_id s.1))
    (Pcomp : forall (s d e : obj) (f : @hom A _ s.1 d.1) (g : @hom A _ d.1 e.1),
        Pmor s d f -> Pmor d e g -> Pmor s e (cat_comp f g)).

  Local Notation mor s d := (sig (Pmor s d)).
  Local Notation sid s := (cat_id s.1; Pid s).
  Local Notation scomp f g := (cat_comp f.1 g.1; Pcomp _ _ _ f.1 g.1 f.2 g.2).

  Context
    (P_id_left : forall (s d : obj) (f : mor s d), scomp (sid s) f = f)
    (P_id_right : forall (s d : obj) (f : mor s d), scomp f (sid d) = f)
    (P_assoc : forall (s d e t : obj) (f : mor s d) (g : mor d e) (h : mor e t),
        scomp f (scomp g h) = scomp (scomp f g) h).

  Local Notation S := (sigma_precategory A Pobj Pmor Pid Pcomp P_id_left P_id_right P_assoc).
  Local Notation F := (sigma_pr1 A Pobj Pmor Pid Pcomp P_id_left P_id_right P_assoc).

  (** An object of [S] from its two parts. *)
  Local Definition sob (x : A) (xp : Pobj x) : S := (x; xp).

  (** The isomorphisms between two objects over the same object [x] of
      [A] that lie over its identity. *)
  Definition sigma_iso_over (x : A) (xp yp : Pobj x) : Type
    := {f : @Iso S (sob x xp) (sob x yp) & (iso_mor f).1 = cat_id x}.

  Definition sigma_idtoiso_over (x : A) (xp yp : Pobj x) (p : xp = yp)
    : sigma_iso_over x xp yp
    := match p with idpath => (iso_id _; idpath) end.

  Example sigma_idtoiso_over_idpath (x : A) (xp : Pobj x)
    : (sigma_idtoiso_over x xp xp idpath).1 = iso_id (sob x xp) := idpath.

  (** The isomorphisms out of [(sob x xp)], over the based isomorphisms of
      the base. *)
  Local Definition based_iso_equiv (x : A) (xp : Pobj x)
    : {d : S & Iso (sob x xp) d}
      <~> {y : A & {e : Iso x y & {yp : Pobj y & {f : @Iso S (sob x xp) (sob y yp)
                                                  & functor_on_iso F f = e}}}}.
  Proof.
    refine (equiv_functor_sigma_id (fun y => equiv_sigma_symm _) oE _).
    refine ((equiv_sigma_assoc' Pobj (fun y yp => _))^-1 oE _).
    exact (equiv_functor_sigma_id (fun d => equiv_fibration_replacement (functor_on_iso F))).
  Defined. (* data: [contr_sigma_based_iso] is built on it *)

  Lemma contr_sigma_based_iso (U : IsUnivalent A)
    (HP : forall (x : A) (xp yp : Pobj x), IsEquiv (sigma_idtoiso_over x xp yp))
    (x : A) (xp : Pobj x)
    : Contr {d : S & Iso (sob x xp) d}.
  Proof.
    refine (contr_equiv' _ (based_iso_equiv x xp)^-1).
    refine (contr_equiv' _ (equiv_contr_front x (iso_id x) (contr_based_iso A U x))^-1).
    refine (contr_equiv' {yp : Pobj x & xp = yp} _).
    refine (equiv_functor_sigma_id (fun yp => _)).
    refine (equiv_functor_sigma_id (fun f => equiv_path_iso _ _) oE _).
    exact (Build_Equiv _ _ (sigma_idtoiso_over x xp yp) (HP x xp yp)).
  Qed.

  (** A Σ-precategory over a univalent base is univalent when the paths
      between the extra data on an object are the isomorphisms over its
      identity. *)
  Theorem isunivalent_sigma (U : IsUnivalent A)
    (HP : forall (x : A) (xp yp : Pobj x), IsEquiv (sigma_idtoiso_over x xp yp))
    : IsUnivalent S.
  Proof.
    intros [x xp] d. change (IsEquiv (@idtoiso S (sob x xp) d)). pose proof (contr_sigma_based_iso U HP x xp).
    exact (isequiv_from_functor_sigma (fun d => (sob x xp) = d) (fun d => Iso (sob x xp) d)
             (fun d => idtoiso) (IsEquiv0 := isequiv_contr_contr _) d).
  Qed.

End Sigma.
