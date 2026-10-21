(** Variables and tuples in a unityped category with families. In a
    category with families whose types are contractible, a term of any
    type is a term of every type, so terms are read with their types as
    the elements of [total_tm_ob], and [cast A z] reads [z] at the type
    [A]. The contexts [sⁿ(1)] are the empty context extended [n] times
    by the one type; the variable [i] of [sⁿ(1)] is [q] weakened along
    projections, [π_i = q[p]⋯[p]]; and a family [a : Fin m -> Tm Δ] of
    terms gives the tuple [⟨a_1, ..., a_m⟩ : Δ -> sᵐ(1)], by
    substitution extension. The projection law
    [π_i[⟨a_1, ..., a_m⟩] = a_i] holds, and a substitution into [sᵐ(1)]
    is the tuple of the variables substituted along it; so tuples
    compose by substituting, and the tuple of the variables is the
    identity.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, section 3.1 (pages 11-12): the contexts [n], the
    tuples [⟨a_1, ..., a_n⟩], the projections [π^m_i] and the equation
    [π^m_i[⟨a_1, ..., a_m⟩] = a_i]. The variables are numbered from the
    first context extension, so [π_i] there is the variable [fin_incl]
    applied [m - i] times to [fin_last] here.

    Contents:
    1. Terms at any type
    2. Contexts, variables and tuples
    3. The projection law and the uniqueness of tuples

    Layer: TypeTheory.
    Dependencies: CwF, CwFRenaming, CwFWeaken, NaturalModelCwF;
    Categories Category, Functor, Elements; HoTT Basics, Types,
    Spaces.Finite.Fin.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFRenaming CwFWeaken NaturalModelCwF.

Section Tuples.

  Context `{Funext} {C : PreCategory} (M : CwF C) {hM : IsUnityped M}.

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).
  Local Notation sub := (total_tm_fmor M).

  (** * 1. Terms at any type *)

  (** The one type of [Γ]. *)
  Definition uty (Γ : C) : Ty Γ := center (Ty Γ).

  (** A term with its type, read at the type [A]. *)
  Definition ucast {Γ : C} (A : Ty Γ) (z : TT Γ) : Tm (Γ; A)
    := transport (fun B => Tm (Γ; B)) (path_contr z.1 A) z.2.

  Lemma ucast_total {Γ : C} (A : Ty Γ) (z : TT Γ) : ((A; ucast A z) : TT Γ) = z.
  Proof.
    destruct z as [B b]. unfold ucast; cbn.
    generalize (path_contr B A). intros []. reflexivity.
  Qed.

  (** * 2. Contexts, variables and tuples *)

  (** [sⁿ(1)]. *)
  Fixpoint uctx (n : nat) : C
    := match n with
       | O => cwf_empty M
       | S n => cwf_ext M (uctx n) (uty (uctx n))
       end.

  Definition up (n : nat) : hom (uctx (S n)) (uctx n) := cwf_p M (uctx n) (uty (uctx n)).

  (** The variables of [sⁿ(1)]: [fin_last] is [q], [fin_incl i] is [i[p]]. *)
  Fixpoint uvar (n : nat) : Fin n -> TT (uctx n)
    := match n return Fin n -> TT (uctx n) with
       | O => Empty_rec
       | S n => sum_ind (fun _ => TT (uctx (S n))) (fun i => sub (up n) (uvar n i))
                  (fun _ => cwf_total_el M (uctx n) (uty (uctx n)))
       end.

  Example uvar_last (n : nat) : uvar (S n) fin_last = cwf_total_el M (uctx n) (uty (uctx n))
    := idpath.

  (** [⟨a_1, ..., a_m⟩]. *)
  Fixpoint utuple {Δ : C} (m : nat) : (Fin m -> TT Δ) -> hom Δ (uctx m)
    := match m return (Fin m -> TT Δ) -> hom Δ (uctx m) with
       | O => fun _ => cwf_bang M Δ
       | S m => fun a => cwf_pair M (utuple m (a o fin_incl)) (ucast _ (a fin_last))
       end.

  Example utuple_succ {Δ : C} (m : nat) (a : Fin (S m) -> TT Δ)
    : utuple (S m) a = cwf_pair M (utuple m (a o fin_incl)) (ucast _ (a fin_last))
    := idpath.

  (** * 3. The projection law and the uniqueness of tuples *)

  (** [π_i[⟨a_1, ..., a_m⟩] = a_i]. *)
  Theorem utuple_uvar {Δ : C} (m : nat) (a : Fin m -> TT Δ) (i : Fin m)
    : sub (utuple m a) (uvar m i) = a i.
  Proof.
    induction m as [|m IH].
    - destruct i.
    - destruct i as [i | []]; cbn.
      + refine ((total_tm_fmor_comp M _ _ _)^ @ _).
        refine (ap (fun s => sub s (uvar m i)) (cwf_p_pair M _ _) @ _).
        exact (IH (a o fin_incl) i).
      + refine ((cwf_ext_tm_subst M _)^ @ cwf_ext_tm_pair M _ _ @ _).
        exact (ucast_total _ _).
  Qed.

  (** A substitution into [sᵐ(1)] is the tuple of the variables substituted along it. *)
  Theorem utuple_unique {Δ : C} (m : nat) (a : Fin m -> TT Δ) (g : hom Δ (uctx m))
    (e : forall i, sub g (uvar m i) = a i)
    : g = utuple m a.
  Proof.
    induction m as [|m IH].
    - exact (cwf_bang_unique M g).
    - cbn. apply (path_cwf_ext M).
      + refine (_ @ (cwf_p_pair M _ _)^). apply IH. intro i.
        exact (total_tm_fmor_comp M _ _ _ @ e (fin_incl i)).
      + refine (cwf_ext_tm_subst M g @ e fin_last @ _).
        exact ((cwf_ext_tm_pair M _ _ @ ucast_total _ _)^).
  Qed.

  Corollary utuple_comp {Θ Δ : C} (m : nat) (u : hom Θ Δ) (a : Fin m -> TT Δ)
    : cat_comp u (utuple m a) = utuple m (sub u o a).
  Proof.
    apply utuple_unique. intro i.
    exact (total_tm_fmor_comp M _ _ _ @ ap (sub u) (utuple_uvar m a i)).
  Qed.

  Corollary utuple_uvar_id (m : nat) : utuple m (uvar m) = cat_id (uctx m).
  Proof. symmetry. apply utuple_unique. intro i. exact (total_tm_fmor_id M _ _). Qed.

  Corollary up_utuple (n : nat) : up n = utuple n (fun i => sub (up n) (uvar n i)).
  Proof. apply utuple_unique. intro i. reflexivity. Qed.

End Tuples.

Arguments uty {_ C} M {hM} Γ.
Arguments ucast {_ C} M {hM Γ} A z.
Arguments uctx {_ C} M {hM} n.
Arguments up {_ C} M {hM} n.
Arguments uvar {_ C} M {hM} n i.
Arguments utuple {_ C} M {hM Δ} m a.

(** In the renaming category with families the contexts [sⁿ(1)] are the
    numbers, and a tuple of variables is that renaming. *)
Example renaming_uctx `{Funext} (n : nat) : uctx renaming_cwf n = n.
Proof. induction n as [|n IH]; [reflexivity | exact (ap S IH)]. Qed.
