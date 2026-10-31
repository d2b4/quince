(** Power objects relative to a subobject classifier: for each [b], an
    object [P b] with a membership predicate [∈_b : P b × b -> Ω] such
    that every [f : a × b -> Ω] is [(g × 1) · ∈_b] for exactly one
    [g : a -> P b], its transpose ([cp_lam]). With the product's
    factors in Quince's order this is an exponential [Ω^b]
    ([ClassifierPowers]), so the transpose and its laws are those of
    [Categories/Exponential].

    [P] is a contravariant functor ([cp_fmor], [cp_functor]), which
    sends [h : b -> c] to the transpose of [(1 × h) · ∈_c]. Morphisms
    [b -> Ω] are the global elements [1 -> P b] ([cp_name],
    [cp_unname], [cp_unname_name], [cp_name_unname]), naturally in [b]
    ([cp_name_natural]). Given chosen pullbacks, [∈_b] classifies a
    subobject of [P b × b] ([cp_mem_sub]), and every relation
    [S ⊆ a × b] is, up to equivalence, its pullback along [g × 1] for
    exactly one [g] ([cp_rel_classify], [cp_rel_unique]): the form of
    the definition UniMath's header attributes to Mac Lane and
    Moerdijk, chapter IV.1.

    Adapted from UniMath CategoryTheory.PowerObject ([is_PowerObject],
    [PowerObject_transpose], [PowerObject_transpose_precomp],
    [PowerObject_functor], [PowerObject_charname_nat_z_iso]; the file
    names no author), into the Coq-HoTT foundation. UniMath puts [P b]
    on the right of the product, [b × P b]; here it is on the left, as
    the exponent of [Categories/Exponential], so that a power object is
    literally an exponential into [Ω] and UniMath's
    [PowerObject_from_exponentials] is the identity. The natural
    isomorphisms of hom-sets become pairs of inverse maps with their
    naturality; the relational form is original.

    Contents:
    1. Power objects
    2. The power-object functor
    3. Names of morphisms into Ω
    4. Relations
    5. Examples

    Layer: Logic.
    Dependencies: SubobjectClassifier, Subobject, SubobjectPullback;
    Categories Category, Functor, Terminal, BinProduct, Exponential,
    CartesianClosed; Hierarchy Notations, Orders; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Notations Orders.
From Quince.Categories Require Import Category Functor Terminal BinProduct Exponential
  CartesianClosed.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectClassifier.

Local Open Scope hierarchy_scope.

(** * 1. Power objects *)

(** Power objects for the classifier [O]: an exponential [Ω^b] for
    every [b]. *)
Definition ClassifierPowers {C : PreCategory} {z : C} {tz : IsTerminal z}
  (P : BinProducts C) (O : SubobjectClassifier tz) : Type
  := forall b : C, Exponential P b (sc_ob O).

(** Cartesian closed precategories have them. *)
Definition exponential_powers {C : PreCategory} {z : C} {tz : IsTerminal z}
  {P : BinProducts C} (X : Exponentials P) (O : SubobjectClassifier tz)
  : ClassifierPowers P O
  := fun b => X b (sc_ob O).

(** Products of morphisms, one factor at a time. *)
Section Interchange.

  Context {C : PreCategory} (P : BinProducts C).

  Lemma bp_map_split_l {a a' b b' : C} (f : hom a a') (g : hom b b')
    : bp_map P f g = cat_comp (bp_map P f (cat_id b)) (bp_map P (cat_id a') g).
  Proof. exact (ap011 (bp_map P) (id_right f)^ (id_left g)^ @ bp_map_comp P _ _ _ _). Qed.

  Lemma bp_map_split_r {a a' b b' : C} (f : hom a a') (g : hom b b')
    : bp_map P f g = cat_comp (bp_map P (cat_id a) g) (bp_map P f (cat_id b')).
  Proof. exact (ap011 (bp_map P) (id_left f)^ (id_right g)^ @ bp_map_comp P _ _ _ _). Qed.

  Lemma bp_map_commute {a a' b b' : C} (f : hom a a') (g : hom b b')
    : cat_comp (bp_map P f (cat_id b)) (bp_map P (cat_id a') g)
      = cat_comp (bp_map P (cat_id a) g) (bp_map P f (cat_id b')).
  Proof. exact ((bp_map_split_l f g)^ @ bp_map_split_r f g). Qed.

  (** [⟨f · n, g⟩ = ⟨f, g⟩ · (n × 1)]. *)
  Lemma bp_pair_map_l {c a a' b : C} (f : hom c a) (n : hom a a') (g : hom c b)
    : bp_pair (P a' b) (cat_comp f n) g = cat_comp (bp_pair (P a b) f g) (bp_map P n (cat_id b)).
  Proof.
    apply (bp_unique (P a' b)).
    - exact (bp_pair_pr1 _ _ _ @ ap (fun w => cat_comp w n) (bp_pair_pr1 _ f g)^ @ assoc' _ _ _
             @ (ap (cat_comp _) (bp_map_pr1 P n _))^ @ assoc _ _ _).
    - exact (bp_pair_pr2 _ _ _ @ (bp_pair_pr2 _ f g)^ @ (id_right _)^ @ assoc' _ _ _
             @ (ap (cat_comp _) (bp_map_pr2 P n _))^ @ assoc _ _ _).
  Qed.

End Interchange.

Section Powers.

  Context {C : PreCategory} {z : C} {tz : IsTerminal z} {P : BinProducts C}
    {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O).

  Local Notation Ω := (sc_ob O).
  Local Notation bang a := (@center _ (tz a)).

  Definition cp_ob (b : C) : C := exp_ob (Pw b).

  (** [∈_b]. *)
  Definition cp_mem (b : C) : hom (prod_ob P (cp_ob b) b) Ω := exp_eval (Pw b).

  Definition cp_lam {a b : C} (f : hom (prod_ob P a b) Ω) : hom a (cp_ob b) := exp_lam (Pw b) f.

  Lemma cp_beta {a b : C} (f : hom (prod_ob P a b) Ω)
    : cat_comp (bp_map P (cp_lam f) (cat_id b)) (cp_mem b) = f.
  Proof. exact (exp_beta (Pw b) f). Qed.

  Lemma cp_unique {a b : C} (g : hom a (cp_ob b)) (f : hom (prod_ob P a b) Ω)
    : cat_comp (bp_map P g (cat_id b)) (cp_mem b) = f -> g = cp_lam f.
  Proof. exact (exp_unique (Pw b) g f). Qed.

  (** UniMath's [PowerObject_transpose_precomp]. *)
  Lemma cp_lam_natural {a' a b : C} (h : hom a' a) (f : hom (prod_ob P a b) Ω)
    : cat_comp h (cp_lam f) = cp_lam (cat_comp (bp_map P h (cat_id b)) f).
  Proof. exact (exp_lam_natural (Pw b) h f). Qed.

  Lemma cp_lam_mem (b : C) : cp_lam (cp_mem b) = cat_id (cp_ob b).
  Proof. exact (exp_lam_eval (Pw b)). Qed.

  (** * 2. The power-object functor *)

  (** [P h] for [h : b -> c]: the transpose of [(1 × h) · ∈_c]. *)
  Definition cp_fmor {b c : C} (h : hom b c) : hom (cp_ob c) (cp_ob b)
    := cp_lam (cat_comp (bp_map P (cat_id (cp_ob c)) h) (cp_mem c)).

  Lemma cp_fmor_beta {b c : C} (h : hom b c)
    : cat_comp (bp_map P (cp_fmor h) (cat_id b)) (cp_mem b)
      = cat_comp (bp_map P (cat_id (cp_ob c)) h) (cp_mem c).
  Proof. exact (cp_beta _). Qed.

  Lemma cp_fmor_id (b : C) : cp_fmor (cat_id b) = cat_id (cp_ob b).
  Proof. symmetry. exact (cp_unique _ _ idpath). Qed.

  Lemma cp_fmor_comp {b c d : C} (h : hom b c) (k : hom c d)
    : cp_fmor (cat_comp h k) = cat_comp (cp_fmor k) (cp_fmor h).
  Proof.
    symmetry. apply cp_unique.
    refine (ap (fun w => cat_comp w _) (ap (bp_map P _) (id_left (cat_id b))^
                                        @ bp_map_comp P _ _ _ _) @ assoc' _ _ _ @ _).
    refine (ap (cat_comp _) (cp_fmor_beta h) @ assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) (bp_map_commute P (cp_fmor k) h) @ assoc' _ _ _ @ _).
    refine (ap (cat_comp _) (cp_fmor_beta k) @ assoc _ _ _ @ _).
    refine (ap (fun w => cat_comp w _) _).
    exact ((bp_map_comp P _ _ _ _)^ @ ap (fun w => bp_map P w _) (id_left _)).
  Qed.

  Definition cp_functor : Functor (opposite C) C
    := Build_Functor (opposite C) C cp_ob (fun c b h => cp_fmor h) cp_fmor_id
         (fun d c b k h => cp_fmor_comp h k).

  (** * 3. Names of morphisms into Ω *)

  (** The name [1 -> P b] of [φ : b -> Ω]: the transpose of
      [1 × b -> b -> Ω]. *)
  Definition cp_name {b : C} (φ : hom b Ω) : hom z (cp_ob b)
    := cp_lam (cat_comp (bp_pr2 (P z b)) φ).

  (** The morphism named by [n : 1 -> P b]: [⟨! · n, 1⟩ · ∈_b]. *)
  Definition cp_unname {b : C} (n : hom z (cp_ob b)) : hom b Ω
    := cat_comp (bp_pair (P (cp_ob b) b) (cat_comp (bang b) n) (cat_id b)) (cp_mem b).

  Theorem cp_unname_name {b : C} (φ : hom b Ω) : cp_unname (cp_name φ) = φ.
  Proof.
    unfold cp_unname.
    refine (ap (fun w => cat_comp w _) (bp_pair_map_l P _ _ _) @ assoc' _ _ _ @ _).
    refine (ap (cat_comp _) (cp_beta _) @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w φ) (bp_pair_pr2 _ _ _) @ id_left φ).
  Qed.

  Theorem cp_name_unname {b : C} (n : hom z (cp_ob b)) : cp_name (cp_unname n) = n.
  Proof.
    symmetry. apply cp_unique. unfold cp_unname.
    refine (_ @ assoc' _ _ _). apply (ap (fun w => cat_comp w _)).
    apply (bp_unique (P (cp_ob b) b)).
    - refine (bp_map_pr1 P _ _ @ _ @ (ap (cat_comp (bp_pr2 (P z b))) (bp_pair_pr1 _ _ _))^
              @ assoc _ _ _).
      exact (ap (fun w => cat_comp w n)
               (@path_contr _ (tz _) _ (cat_comp (bp_pr2 (P z b)) (bang b))) @ assoc' _ _ _).
    - refine (bp_map_pr2 P _ _ @ id_right _ @ _).
      exact ((id_right _)^ @ (ap (cat_comp _) (bp_pair_pr2 _ _ _))^ @ assoc _ _ _).
  Qed.

  Theorem cp_name_natural {b c : C} (h : hom b c) (φ : hom c Ω)
    : cat_comp (cp_name φ) (cp_fmor h) = cp_name (cat_comp h φ).
  Proof.
    unfold cp_fmor. refine (cp_lam_natural _ _ @ ap cp_lam _).
    refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (bp_map_commute P (cp_name φ) h) @ _).
    refine (assoc' _ _ _ @ ap (cat_comp _) (cp_beta _) @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w φ) (bp_map_pr2 P _ _) @ assoc' _ _ _).
  Qed.

  (** * 4. Relations *)

  Context (PB : Pullbacks C).

  (** [∈_b] as a subobject of [P b × b]. *)
  Definition cp_mem_sub (b : C) : Subobject (prod_ob P (cp_ob b) b) := sc_sub O PB (cp_mem b).

  (** The morphism into [P b] that classifies a relation [S ⊆ a × b]. *)
  Definition cp_rel_name {a b : C} (S : Subobject (prod_ob P a b)) : hom a (cp_ob b)
    := cp_lam (sc_char O S).

  Lemma cp_char_pull_mem {a b : C} (g : hom a (cp_ob b))
    : sc_char O (sub_pull PB (bp_map P g (cat_id b)) (cp_mem_sub b))
      = cat_comp (bp_map P g (cat_id b)) (cp_mem b).
  Proof. exact (sc_char_pull O PB _ _ @ ap (cat_comp _) (sc_char_sub O PB _)). Qed.

  Theorem cp_rel_classify {a b : C} (S : Subobject (prod_ob P a b))
    : (sub_pull PB (bp_map P (cp_rel_name S) (cat_id b)) (cp_mem_sub b) ≤ S)
      * (S ≤ sub_pull PB (bp_map P (cp_rel_name S) (cat_id b)) (cp_mem_sub b)).
  Proof. apply (sc_char_eq_iff O). exact (cp_char_pull_mem _ @ cp_beta _). Qed.

  Theorem cp_rel_unique {a b : C} (g : hom a (cp_ob b)) (S : Subobject (prod_ob P a b))
    : sub_pull PB (bp_map P g (cat_id b)) (cp_mem_sub b) ≤ S
      -> S ≤ sub_pull PB (bp_map P g (cat_id b)) (cp_mem_sub b)
      -> g = cp_rel_name S.
  Proof.
    intros st ts. apply cp_unique.
    exact ((cp_char_pull_mem g)^ @ snd (sc_char_eq_iff O _ _) (st, ts)).
  Qed.

End Powers.

(** * 5. Examples *)

Example cp_lam_unfold {C : PreCategory} {z : C} {tz : IsTerminal z} {P : BinProducts C}
  {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O) {a b : C}
  (f : hom (prod_ob P a b) (sc_ob O))
  : cp_lam Pw f = exp_lam (Pw b) f := idpath.

Example cp_fmor_unfold {C : PreCategory} {z : C} {tz : IsTerminal z} {P : BinProducts C}
  {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O) {b c : C} (h : hom b c)
  : fmor (cp_functor Pw) (a := c) (b := b) h
    = cp_lam Pw (cat_comp (bp_map P (cat_id (cp_ob Pw c)) h) (cp_mem Pw c)) := idpath.

Example cp_mem_sub_mor {C : PreCategory} {z : C} {tz : IsTerminal z} {P : BinProducts C}
  {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O) (PB : Pullbacks C) (b : C)
  : sub_mor (cp_mem_sub Pw PB b) = pb_pr1 (PB _ _ _ (cp_mem Pw b) (sc_true O)) := idpath.

Example exponential_powers_ob {C : PreCategory} {z : C} {tz : IsTerminal z}
  {P : BinProducts C} (X : Exponentials P) (O : SubobjectClassifier tz) (b : C)
  : cp_ob (exponential_powers X O) b = exp_ob (X b (sc_ob O)) := idpath.
