(** Unityped categories with families in presheaf form. A ucwf on a
    precategory [C] of contexts is a terminal object [0], a presheaf
    [Tm] of terms on [C], and for each context [n] a context [s(n)] with
    [p : s(n) -> n] and a term [q] of [s(n)] such that sending
    [u : m -> s(n)] to [(p ∘ u, q[u])] is an equivalence onto
    [C(m, n) × Tm(m)], so that [s(n)] represents [C(−, n) × Tm(−)]. Its
    inverse is [⟨γ, a⟩], with [p ∘ ⟨γ, a⟩ = γ] and [q[⟨γ, a⟩] = a].

    A ucwf is a category with families whose types are contractible.
    Its types are the terminal presheaf and the terms of the one type
    of [n] are [Tm(n)]; that category with families is unityped. In the
    other direction a unityped category with families gives a ucwf whose
    terms are its terms with their types and whose [s(n)] is [n] extended
    by the one type. Going around from a ucwf gives the same contexts,
    [s], [p] and empty context, and terms in bijection with the old ones,
    naturally and carrying [q] to [q]. Going around from a unityped
    category with families gives one with the same contexts and
    substitutions and strict morphisms both ways over the identity
    functor, bijective on terms and inverse to each other on terms
    taken with their types.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 5 and Remark 3 (pages 10-11), where a ucwf
    is the simplified definition of a cwf with only one type. The
    paper's existence and uniqueness of [⟨γ, a⟩] is here an equivalence.
    The correspondence with unityped categories with families is given
    as the two constructions and their round trips, not as an
    equivalence of the types of structures: the round trip from a
    unityped category with families replaces its presheaf of types by
    the terminal one, which a path of structures would identify only
    through univalence.

    Contents:
    1. Unityped categories with families in presheaf form
    2. The unityped category with families of a ucwf
    3. The ucwf of a unityped category with families
    4. The round trip from a ucwf
    5. The round trip from a unityped category with families

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category Functor Terminal Elements Presheaf.
From Quince.TypeTheory Require Import CwF CwFMorphism CwFRenaming NaturalModelCwF
  UnitypedTuples CwFWeaken.

(** * 1. Unityped categories with families in presheaf form *)

Record UCwF `{Funext} (C : PreCategory) := {
  ucwf_tm : Functor (opposite C) hset_precategory ;
  ucwf_empty : C ;
  ucwf_empty_terminal : IsTerminal ucwf_empty ;
  ucwf_ext : C -> C ;
  ucwf_p : forall n : C, hom (ucwf_ext n) n ;
  ucwf_q : forall n : C, ucwf_tm (ucwf_ext n) ;
  ucwf_ext_equiv : forall n m : C,
    IsEquiv (fun u : hom m (ucwf_ext n) =>
               (cat_comp u (ucwf_p n), @fmor _ _ ucwf_tm (ucwf_ext n) m u (ucwf_q n))) }.

Arguments ucwf_tm {_ C} U : rename.
Arguments ucwf_empty {_ C} U : rename.
Arguments ucwf_empty_terminal {_ C} U _ : rename.
Arguments ucwf_ext {_ C} U n : rename.
Arguments ucwf_p {_ C} U n : rename.
Arguments ucwf_q {_ C} U n : rename.
Arguments ucwf_ext_equiv {_ C} U n m : rename.

Section Presheaf.

  Context `{Funext} {C : PreCategory} (U : UCwF C).

  Local Notation Tm := (ucwf_tm U).

  (** [a[γ]]. *)
  Definition ucwf_subst {n m : C} (g : hom m n) (a : Tm n) : Tm m := @fmor _ _ Tm n m g a.

  (** [⟨γ, a⟩ : m -> s(n)]. *)
  Definition ucwf_pair {n m : C} (g : hom m n) (a : Tm m) : hom m (ucwf_ext U n)
    := @equiv_inv _ _ _ (ucwf_ext_equiv U n m) (g, a).

  Lemma ucwf_pair_beta {n m : C} (g : hom m n) (a : Tm m)
    : (cat_comp (ucwf_pair g a) (ucwf_p U n), ucwf_subst (ucwf_pair g a) (ucwf_q U n)) = (g, a).
  Proof. exact (@eisretr _ _ _ (ucwf_ext_equiv U n m) (g, a)). Qed.

  (** [p ∘ ⟨γ, a⟩ = γ]. *)
  Lemma ucwf_p_pair {n m : C} (g : hom m n) (a : Tm m)
    : cat_comp (ucwf_pair g a) (ucwf_p U n) = g.
  Proof. exact (ap fst (ucwf_pair_beta g a)). Qed.

  (** [q[⟨γ, a⟩] = a]. *)
  Lemma ucwf_q_pair {n m : C} (g : hom m n) (a : Tm m)
    : ucwf_subst (ucwf_pair g a) (ucwf_q U n) = a.
  Proof. exact (ap snd (ucwf_pair_beta g a)). Qed.

  (** [⟨γ, a⟩] is the only substitution with these projections. *)
  Lemma ucwf_pair_unique {n m : C} (u : hom m (ucwf_ext U n)) (g : hom m n) (a : Tm m)
    (e : cat_comp u (ucwf_p U n) = g) (f : ucwf_subst u (ucwf_q U n) = a)
    : u = ucwf_pair g a.
  Proof.
    refine ((@eissect _ _ _ (ucwf_ext_equiv U n m) u)^ @ _).
    exact (ap (@equiv_inv _ _ _ (ucwf_ext_equiv U n m)) (path_prod' e f)).
  Qed.

End Presheaf.

(** * 2. The unityped category with families of a ucwf *)

Section ToCwF.

  Context `{Funext} {C : PreCategory} (U : UCwF C).

  Local Notation Ty := (terminal_presheaf C).

  (** The terms of the one type of [n] are [Tm(n)]. *)
  Definition ucwf_cwf_tm : Functor (elements Ty) hset_precategory
    := functor_compose (elements_forget Ty) (ucwf_tm U).

  Lemma isequiv_ucwf_cwf_ext (n : C) (A : Ty n) (m : C)
    : IsEquiv (cwf_ext_map Ty ucwf_cwf_tm (A := A) (ucwf_p U n) (ucwf_q U n) m).
  Proof.
    pose proof (ucwf_ext_equiv U n m).
    exact (isequiv_homotopic ((equiv_sigma_prod0 _ _)^-1
                                o (fun u : hom m (ucwf_ext U n) =>
                                     (cat_comp u (ucwf_p U n), ucwf_subst U u (ucwf_q U n))))
             (fun w => idpath)).
  Defined. (* data: the pair is the ucwf's *)

  Definition ucwf_cwf : CwF C
    := Build_CwF _ C Ty ucwf_cwf_tm (ucwf_empty U) (ucwf_empty_terminal U)
         (fun n _ => ucwf_ext U n) (fun n _ => ucwf_p U n) (fun n _ => ucwf_q U n)
         isequiv_ucwf_cwf_ext.

  Global Instance isunityped_ucwf_cwf : IsUnityped ucwf_cwf := fun _ => contr_unit.

  Example ucwf_cwf_tm_ob (n : C) : cwf_tm ucwf_cwf (n; tt) = ucwf_tm U n := idpath.

  Example ucwf_cwf_tm_subst {n m : C} (g : hom m n) (a : ucwf_tm U n)
    : tm_subst (cwf_ty ucwf_cwf) (cwf_tm ucwf_cwf) g (A := tt) a = ucwf_subst U g a := idpath.

End ToCwF.

(** * 3. The ucwf of a unityped category with families *)

Section OfCwF.

  Context `{Funext} {C : PreCategory} (M : CwF C) {hM : IsUnityped M}.

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).

  (** A term of [B] is a term with its type: the types of [Δ] are contractible. *)
  Lemma isequiv_total_incl {Δ : C} (B : Ty Δ)
    : IsEquiv (fun b : Tm (Δ; B) => ((B; b) : TT Δ)).
  Proof.
    refine (isequiv_adjointify _ (ucast M B) (ucast_total M B) _).
    intro b. unfold ucast; cbn.
    exact (ap (fun e => transport (fun B' => Tm (Δ; B')) e b) (path_contr _ idpath)).
  Defined. (* data: the inverse reads the term at [B] *)

  Lemma isequiv_cwf_ucwf_ext (Γ Δ : C)
    : IsEquiv (fun u : hom Δ (cwf_ext M Γ (uty M Γ)) =>
                 (cat_comp u (cwf_p M Γ (uty M Γ)),
                  total_tm_fmor M u (cwf_total_el M Γ (uty M Γ)))).
  Proof.
    pose proof (cwf_ext_equiv M Γ (uty M Γ) Δ).
    pose proof (fun s : hom Δ Γ => isequiv_total_incl (Δ := Δ) (ty_subst Ty s (uty M Γ))).
    refine (isequiv_homotopic
              (equiv_sigma_prod0 _ _
                 o (functor_sigma idmap
                      (fun s (a : Tm (Δ; ty_subst Ty s (uty M Γ))) =>
                         ((ty_subst Ty s (uty M Γ); a) : TT Δ)))
                 o cwf_ext_mor M (Γ := Γ) (A := uty M Γ)) _).
    intro u. apply path_prod'.
    - reflexivity.
    - exact (cwf_ext_tm_subst M u).
  Defined. (* data: [⟨s, a⟩] reads [a] at the type [A[s]] *)

  Definition cwf_ucwf : UCwF C
    := Build_UCwF _ C (total_tm M) (cwf_empty M) (cwf_empty_terminal M)
         (fun Γ => cwf_ext M Γ (uty M Γ)) (fun Γ => cwf_p M Γ (uty M Γ))
         (fun Γ => cwf_total_el M Γ (uty M Γ)) isequiv_cwf_ucwf_ext.

  Example cwf_ucwf_q (Γ : C)
    : ucwf_q cwf_ucwf Γ = (ty_subst Ty (cwf_p M Γ (uty M Γ)) (uty M Γ); cwf_q M Γ (uty M Γ))
    := idpath.

End OfCwF.

(** The renamings: [s(n)] is [n + 1], and substitution renames a variable. *)
Example cwf_ucwf_renaming_ext `{Funext} (n : nat)
  : ucwf_ext (cwf_ucwf renaming_cwf) n = S n := idpath.

Example cwf_ucwf_renaming_subst `{Funext} {n m : nat} (g : Fin n -> Fin m) (i : Fin n)
  : ucwf_subst (cwf_ucwf renaming_cwf) (n := n) (m := m) g (tt; i) = (tt; g i) := idpath.

Example cwf_ucwf_renaming_pair `{Funext} {n m : nat} (g : Fin n -> Fin m) (i : Fin m)
  : ucwf_pair (cwf_ucwf renaming_cwf) (n := n) (m := m) g (tt; i) fin_last = i := idpath.

(** * 4. The round trip from a ucwf *)

Section RoundUCwF.

  Context `{Funext} {C : PreCategory} (U : UCwF C).

  Local Notation V := (cwf_ucwf (ucwf_cwf U)).

  Example ucwf_round_ext (n : C) : ucwf_ext V n = ucwf_ext U n := idpath.

  Example ucwf_round_p (n : C) : ucwf_p V n = ucwf_p U n := idpath.

  Example ucwf_round_empty : ucwf_empty V = ucwf_empty U := idpath.

  (** The terms come back with the one type attached. *)
  Definition ucwf_round_tm (n : C) : ucwf_tm V n <~> ucwf_tm U n.
  Proof.
    refine (Build_Equiv _ _ (fun z : total_tm_ob (ucwf_cwf U) n => (z.2 : ucwf_tm U n))
              (isequiv_adjointify _ (fun a => ((tt; a) : total_tm_ob (ucwf_cwf U) n))
                 (fun a => idpath) _)).
    intros [[] a]. reflexivity.
  Defined. (* data: the second projection *)

  Theorem ucwf_round_tm_subst {n m : C} (g : hom m n) (z : ucwf_tm V n)
    : ucwf_round_tm m (ucwf_subst V g z) = ucwf_subst U g (ucwf_round_tm n z).
  Proof. reflexivity. Qed.

  Theorem ucwf_round_q (n : C) : ucwf_round_tm _ (ucwf_q V n) = ucwf_q U n.
  Proof. reflexivity. Qed.

End RoundUCwF.

(** * 5. The round trip from a unityped category with families *)

Section RoundCwF.

  Context `{Funext} {C : PreCategory} (M : CwF C) {hM : IsUnityped M}.

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).
  Local Notation N := (ucwf_cwf (cwf_ucwf M)).

  Example unityped_round_ext (Γ : C) (A : cwf_ty N Γ) : cwf_ext N Γ A = cwf_ext M Γ (uty M Γ)
    := idpath.

  (** Each type to the one type, each term to itself with its type. *)
  Definition unityped_round_to : CwFMor M N.
  Proof.
    snapply (@Build_CwFMor _ _ _ M N (functor_identity C) (fun Γ A => tt) (fun Γ Δ s A => idpath)
               (fun Γ A a => ((A; a) : TT Γ)) (fun Γ Δ s A a => idpath) idpath
               (fun Γ A => ap (cwf_ext M Γ) (path_contr A (uty M Γ)))).
    - exact _.
    - intros Γ A. cbn.
      generalize (path_contr A (uty M Γ)). intros e. destruct e. reflexivity.
  Defined. (* data: terms are taken with their types *)

  (** The one type to [uty], each term with its type read at [uty]. *)
  Definition unityped_round_from : CwFMor N M.
  Proof.
    snapply (@Build_CwFMor _ _ _ N M (functor_identity C) (fun Γ _ => uty M Γ)
               (fun Γ Δ s _ => path_contr _ _) (fun Γ _ z => ucast M (uty M Γ) z) _ idpath
               (fun Γ _ => idpath)).
    - exact _.
    - exact _.
    - intros Γ Δ s [] z. cbn.
      apply (total_path_transport M).
      refine (ucast_total M _ _ @ _).
      refine (_ @ (ap (total_tm_fmor M s) (ucast_total M (uty M Γ) z))^).
      reflexivity.
    - intros Γ []. cbn.
      apply ap. apply (total_path_transport M).
      exact (ucast_total M _ _).
  Defined. (* data: terms are read at the one type *)

  Example unityped_round_to_tm (Γ : C) (A : Ty Γ) (a : Tm (Γ; A))
    : cm_tm unityped_round_to a = ((A; a) : TT Γ) := idpath.

  Example unityped_round_from_tm (Γ : C) (z : TT Γ)
    : cm_tm unityped_round_from (A := tt) z = ucast M (uty M Γ) z := idpath.

  Theorem isequiv_cwf_round_to_tm (Γ : C) (A : Ty Γ)
    : IsEquiv (@cm_tm _ _ _ M N unityped_round_to Γ A).
  Proof. exact (isequiv_total_incl M A). Qed.

  Theorem isequiv_cwf_round_from_tm (Γ : C) (A : cwf_ty N Γ)
    : IsEquiv (@cm_tm _ _ _ N M unityped_round_from Γ A).
  Proof. exact (isequiv_inverse (Build_Equiv _ _ _ (isequiv_total_incl M (uty M Γ)))). Qed.

  (** Back and forth on terms, taken with their types, is the identity. *)
  Theorem unityped_round_from_to (Γ : C) (A : Ty Γ) (a : Tm (Γ; A))
    : ((uty M Γ; cm_tm unityped_round_from (cm_tm unityped_round_to a)) : TT Γ) = (A; a).
  Proof. exact (ucast_total M _ _). Qed.

  Theorem unityped_round_to_from (Γ : C) (z : TT Γ)
    : cm_tm unityped_round_to (cm_tm unityped_round_from (A := tt) z) = z.
  Proof. exact (ucast_total M _ _). Qed.

End RoundCwF.
