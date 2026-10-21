(** The category with families of renamings is initial among unityped
    ones. For a unityped category with families [M], the strict
    morphism from the renamings to [M] sends the context [n] to
    [sⁿ(1)], the variable [i] to the projection [π_i], and a renaming
    [ρ : Fin m -> Fin n] to the tuple [⟨π_ρ(1), ..., π_ρ(m)⟩]; it
    preserves the empty context and comprehension on the nose. Any
    strict morphism [G] from the renamings to [M] agrees with it: there
    are paths [G n = sⁿ(1)], built from [G]'s preservation of the empty
    context and of comprehension, along which [G] sends each variable
    to [π_i] and each renaming to its tuple.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Proposition 1 with Construction 2 (page 12): there the
    category of small unityped categories with families and strict
    morphisms has an initial object. Here objects need not form a set,
    so uniqueness is stated on contexts, terms and substitutions along
    the paths of contexts, not as the contractibility of the type of
    morphisms.

    Contents:
    1. The morphism from the renamings
    2. Uniqueness

    Layer: TypeTheory.
    Dependencies: CwF, CwFMorphism, CwFTransport, CwFRenaming, UnitypedTuples,
    CwFWeaken, NaturalModelCwF, SyntaxMonad; Categories Category,
    Functor, Elements; HoTT Basics, Types, Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFMorphism CwFTransport CwFRenaming UnitypedTuples CwFWeaken
  NaturalModelCwF SyntaxMonad.

Section Initial.

  Context `{Funext} {C : PreCategory} (M : CwF C) {hM : IsUnityped M}.

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).
  Local Notation sub := (total_tm_fmor M).
  Local Notation R := renaming_precategory.

  (** * 1. The morphism from the renamings *)

  (** A renaming [ρ : Fin m -> Fin n] as the tuple [⟨π_ρ(1), ..., π_ρ(m)⟩]. *)
  Definition renaming_tuple {n m : R} (ρ : hom n m) : hom (uctx M n) (uctx M m)
    := utuple M m (uvar M n o ρ).

  Definition renaming_functor : Functor R C.
  Proof.
    snapply (Build_Functor R C (uctx M) (@renaming_tuple)).
    - intro n. exact (utuple_uvar_id M n).
    - intros a b c f g. unfold renaming_tuple.
      refine (_ @ (utuple_comp M c _ _)^). apply ap. apply path_forall. intro i.
      exact (utuple_uvar M b _ (g i))^.
  Defined. (* data: the morphism's action on substitutions *)

  Example renaming_functor_ob (n : nat) : renaming_functor (S n) = cwf_ext M (uctx M n) (uty M _)
    := idpath.

  Definition renaming_mor_tm (n : R) (A : cwf_ty renaming_cwf n) (i : Fin n)
    : Tm (uctx M n; uty M (uctx M n))
    := ucast M (uty M _) (uvar M n i).

  Lemma renaming_mor_tm_subst (n m : R) (s : hom m n) (A : cwf_ty renaming_cwf n) (i : Fin n)
    : transport (fun B => Tm (uctx M m; B)) (path_contr _ _)
        (renaming_mor_tm m (ty_subst (cwf_ty renaming_cwf) s A) (s i))
      = tm_subst Ty Tm (renaming_tuple s) (renaming_mor_tm n A i).
  Proof.
    apply (total_path_transport M).
    refine (ucast_total M _ _ @ _ @ ap (sub (renaming_tuple s)) (ucast_total M _ _)^).
    exact (utuple_uvar M n _ i)^.
  Qed.

  Definition renaming_mor : CwFMor renaming_cwf M.
  Proof.
    snapply (@Build_CwFMor _ _ _ renaming_cwf M renaming_functor (fun n A => uty M (uctx M n))
               (fun n m s A => path_contr _ _) renaming_mor_tm renaming_mor_tm_subst idpath
               (fun n A => idpath)).
    intros n A. cbn. apply (path_cwf_ext_data M); cbn.
    - exact (up_utuple M n)^.
    - exact (total_transport_fwd M _ _ @ ucast_total M _ _).
  Defined. (* data: the morphism's maps are computed with *)

  Example renaming_mor_ext (n : nat)
    : cm_fun renaming_mor (cwf_ext renaming_cwf n tt) = cwf_ext M (uctx M n) (uty M _)
    := idpath.

  (** * 2. Uniqueness *)

  Section Unique.

    Context (G : CwFMor renaming_cwf M).

    (** The variable [i] of [n] sent by [G], with its type. *)
    Definition cm_var (n : nat) (i : Fin n) : TT (cm_fun G n) := (cm_ty G tt; cm_tm G (A := tt) i).

    Lemma cm_var_subst {n m : R} (s : hom m n) (i : Fin n)
      : sub (fmor (cm_fun G) s) (cm_var n i) = cm_var m (s i).
    Proof.
      refine (ap (fun t => (_; t) : TT _) (cm_tm_subst G s tt i)^ @ _).
      exact (total_transport_fwd M _ _).
    Qed.

    (** [G n = sⁿ(1)]. *)
    Fixpoint cm_ctx_path (n : nat) : cm_fun G n = uctx M n
      := match n with
         | O => cm_empty G
         | S n => cm_ext G n tt @ ext_path M (cm_ctx_path n) (cm_ty G tt) (uty M _) (path_contr _ _)
         end.

    (** [(G p, G q)], the pair [cm_ext_pq] carries to [(p, q)]. *)
    Definition cm_pq (n : nat) : cwf_ext_data M (cm_fun G n) (cm_ty G tt) (cm_fun G (S n))
      := (fmor (cm_fun G) (cwf_p renaming_cwf n tt);
          transport (fun B => Tm (cm_fun G (S n); B)) (cm_ty_subst G (cwf_p renaming_cwf n tt) tt)
            (cm_tm G (A := tt) fin_last)).

    Example cm_pq_fst (n : nat) : (cm_pq n).1 = fmor (cm_fun G) (cwf_p renaming_cwf n tt) := idpath.

    Lemma cm_p_path (n : nat)
      : hom_transport (cm_ctx_path (S n)) (cm_ctx_path n) (fmor (cm_fun G) (cwf_p renaming_cwf n tt))
        = up M n.
    Proof.
      apply (ext_path_p M).
      exact ((fst (transport_cwf_ext_data M (cm_ext G n tt) (cm_pq n)))^ @ ap pr1 (cm_ext_pq G n tt)).
    Qed.

    Lemma cm_q_path (n : nat)
      : transport TT (cm_ctx_path (S n)) (cm_var (S n) fin_last) = uvar M (S n) fin_last.
    Proof.
      apply (ext_path_q M).
      refine (ap (transport TT _) (total_transport_fwd M (cm_ty_subst G (cwf_p renaming_cwf n tt) tt) _)^
                @ _).
      refine ((snd (transport_cwf_ext_data M (cm_ext G n tt) (cm_pq n)))^ @ _).
      exact (ap (fun x : cwf_ext_data M (cm_fun G n) (cm_ty G tt) _ =>
                   (ty_subst Ty x.1 (cm_ty G tt); x.2) : TT _) (cm_ext_pq G n tt)).
    Qed.

    (** [G] sends the variable [i] to [π_i]. *)
    Theorem cm_var_unique (n : nat) (i : Fin n)
      : transport TT (cm_ctx_path n) (cm_var n i) = uvar M n i.
    Proof.
      induction n as [|n IH].
      - destruct i.
      - destruct i as [i | []].
        + refine (ap (transport TT _) (cm_var_subst (cwf_p renaming_cwf n tt) i)^ @ _).
          refine (sub_transport M _ (cm_ctx_path n) _ _ @ _).
          exact (ap011 sub (cm_p_path n) (IH i)).
        + exact (cm_q_path n).
    Qed.

    (** [G] sends a renaming [ρ] to the tuple [⟨π_ρ(1), ..., π_ρ(m)⟩]. *)
    Theorem cm_subst_unique {n m : R} (ρ : hom n m)
      : hom_transport (cm_ctx_path n) (cm_ctx_path m) (fmor (cm_fun G) ρ) = renaming_tuple ρ.
    Proof.
      apply utuple_unique. intro i.
      refine (ap (sub _) (cm_var_unique m i)^ @ (sub_transport M _ _ _ _)^ @ _).
      exact (ap (transport TT _) (cm_var_subst ρ i) @ cm_var_unique n (ρ i)).
    Qed.

  End Unique.

  (** The morphism of section 1 is its own comparison: its paths of
      contexts start from [idpath]. *)
  Example renaming_mor_ctx_path_zero : cm_ctx_path renaming_mor 0%nat = idpath := idpath.

End Initial.
