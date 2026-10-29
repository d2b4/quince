(** The model of normalisation by evaluation for simply typed λ-terms.
    Over a set [B] of base types, each simple type is interpreted as a
    presheaf of sets on contexts and renamings: a base type by its
    neutral terms, an arrow [A ⇒ A'] by the exponential, whose elements
    in [Γ] are the families [Ren Γ Δ -> ⟦A⟧ Δ -> ⟦A'⟧ Δ] natural in
    [Δ]. Renaming a semantic value is functorial. Reflection sends a
    neutral term to a semantic value and reification a semantic value
    to a normal term, both natural in the context; at an arrow,
    reflection applies the neutral term to the reified argument and
    reification abstracts over the reflected new variable.

    Original, following Abel, *Normalization by Evaluation: Dependent
    Types and Impredicativity*, Habilitationsschrift, LMU München,
    section 2.3, printed p. 11: [⟦N⟧ = Nf], reflection [↑] and
    reification [↓], here without the natural numbers; and Fiore,
    "Semantic analysis of normalisation by evaluation for typed lambda
    calculus", PPDP 2002, pp. 9-10, as the section 17 hint records its
    reading: types interpreted in presheaves on contexts and renamings,
    so that the arrow is the presheaf exponential of
    [Categories/PresheafExponential], natural families over renamings.

    Contents:
    1. Semantic types
    2. Reflection and reification

    Layer: TypeTheory.
    Dependencies: SimpleTypes, SimpleLambda, SimpleNormal, FreeSCwF;
    Hierarchy List; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List.
From Quince.TypeTheory Require Import SimpleTypes FreeSCwF SimpleLambda SimpleNormal.

Section Model.

  Context `{Funext} {B : HSet}.

  Local Notation T := (stype_hset B).

  (** * 1. Semantic types *)

  (** A presheaf on renamings: a set in each context and an action of
      renamings. *)
  Definition RenSet : Type := {S : list T -> HSet & forall Γ Δ : list T, Ren Γ Δ -> S Γ -> S Δ}.

  Definition ren_comp {Γ Δ Θ : list T} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) : Ren Γ Θ
    := fun A v => ρ' A (ρ A v).

  (** The families of an exponential, natural over renamings. *)
  Definition IsRenNatural (S S' : RenSet) {Γ : list T} (f : forall Δ, Ren Γ Δ -> S.1 Δ -> S'.1 Δ)
    : Type
    := forall Δ Θ (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) (x : S.1 Δ),
         S'.2 Δ Θ ρ' (f Δ ρ x) = f Θ (ren_comp ρ ρ') (S.2 Δ Θ ρ' x).

  Definition exp_renset (S S' : RenSet) : RenSet.
  Proof.
    srefine (fun Γ => Build_HSet {f : forall Δ, Ren Γ Δ -> S.1 Δ -> S'.1 Δ
                                   & IsRenNatural S S' f}; _).
    intros Γ Δ ρ f. exists (fun Θ ρ' x => f.1 Θ (ren_comp ρ ρ') x).
    intros Θ Ξ ρ' ρ'' x. exact (f.2 Θ Ξ (ren_comp ρ ρ') ρ'' x).
  Defined. (* data: the exponential, acted on by precomposition *)

  Fixpoint sem (A : T) : RenSet
    := match A with
       | tbase b => (fun Γ => Build_HSet (ne B Γ (tbase b)); fun Γ Δ ρ n => ne_ren n ρ)
       | tarr A A' => exp_renset (sem A) (sem A')
       end.

  Definition Sem (A : T) (Γ : list T) : HSet := (sem A).1 Γ.

  Definition sren {A : T} {Γ Δ : list T} (ρ : Ren Γ Δ) : Sem A Γ -> Sem A Δ := (sem A).2 Γ Δ ρ.

  Example sren_base (b : B) {Γ Δ : list T} (ρ : Ren Γ Δ) (n : ne B Γ (tbase b))
    : sren ρ (n : Sem (tbase b) Γ) = ne_ren n ρ := idpath.

  (** Two semantic functions are equal when their families are. *)
  Lemma path_sem_arr {A A' : T} {Γ : list T} (f g : Sem (tarr A A') Γ)
    (h : forall Δ ρ x, f.1 Δ ρ x = g.1 Δ ρ x)
    : f = g.
  Proof.
    apply path_sigma_hprop. funext Δ ρ x. exact (h Δ ρ x).
  Qed.

  Lemma sren_id {A : T} {Γ : list T} (x : Sem A Γ) : sren (fun A v => v) x = x.
  Proof.
    destruct A as [b | A A']; cbn.
    - exact (ne_ren_id x).
    - apply path_sem_arr. reflexivity.
  Qed.

  Lemma sren_comp {A : T} {Γ Δ Θ : list T} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) (x : Sem A Γ)
    : sren ρ' (sren ρ x) = sren (ren_comp ρ ρ') x.
  Proof.
    destruct A as [b | A A']; cbn.
    - exact (ne_ren_ren x ρ ρ').
    - apply path_sem_arr. reflexivity.
  Qed.

  (** * 2. Reflection and reification *)

  Record ReflectReify (A : T) := {
    rr_reflect : forall Γ, ne B Γ A -> Sem A Γ;
    rr_reify : forall Γ, Sem A Γ -> nf B Γ A;
    rr_reflect_nat : forall Γ Δ (ρ : Ren Γ Δ) n,
      sren ρ (rr_reflect Γ n) = rr_reflect Δ (ne_ren n ρ);
    rr_reify_nat : forall Γ Δ (ρ : Ren Γ Δ) x, nf_ren (rr_reify Γ x) ρ = rr_reify Δ (sren ρ x)
  }.

  Arguments rr_reflect {A} r {Γ} n.
  Arguments rr_reify {A} r {Γ} x.
  Arguments rr_reflect_nat {A} r {Γ Δ} ρ n.
  Arguments rr_reify_nat {A} r {Γ Δ} ρ x.

  Section Arrow.

    Context {A A' : T} (r : ReflectReify A) (r' : ReflectReify A').

    Definition reflect_arr_fam {Γ : list T} (n : ne B Γ (tarr A A'))
      : forall Δ, Ren Γ Δ -> Sem A Δ -> Sem A' Δ
      := fun Δ ρ x => rr_reflect r' (ne_app (ne_ren n ρ) (rr_reify r x)).

    Lemma reflect_arr_nat {Γ : list T} (n : ne B Γ (tarr A A'))
      : IsRenNatural (sem A) (sem A') (reflect_arr_fam n).
    Proof.
      intros Δ Θ ρ ρ' x. unfold reflect_arr_fam.
      refine (rr_reflect_nat r' ρ' _ @ _). cbn.
      exact (ap (fun k => rr_reflect r' k)
               (ap011 ne_app (ne_ren_ren n ρ ρ') (rr_reify_nat r ρ' x))).
    Qed.

    Definition reflect_arr {Γ : list T} (n : ne B Γ (tarr A A')) : Sem (tarr A A') Γ
      := (reflect_arr_fam n; reflect_arr_nat n).

    (** The variable last added to [A :: Γ], reflected. *)
    Definition sem_zero (Γ : list T) : Sem A (cons A Γ)
      := rr_reflect r (ne_var (inr idpath : fvar (cons A Γ) A)).

    Definition reify_arr {Γ : list T} (f : Sem (tarr A A') Γ) : nf B Γ (tarr A A')
      := nf_lam (rr_reify r' (f.1 (cons A Γ) (wk_ren Γ A) (sem_zero Γ))).

    Lemma reflect_arr_ren {Γ Δ : list T} (ρ : Ren Γ Δ) (n : ne B Γ (tarr A A'))
      : sren ρ (reflect_arr n) = reflect_arr (ne_ren n ρ).
    Proof.
      apply path_sem_arr. intros Θ ρ' x. unfold reflect_arr_fam; cbn.
      exact (ap (fun k => rr_reflect r' (ne_app k _)) (ne_ren_ren n ρ ρ')^).
    Qed.

    Lemma reify_arr_ren {Γ Δ : list T} (ρ : Ren Γ Δ) (f : Sem (tarr A A') Γ)
      : nf_ren (reify_arr f) ρ = reify_arr (sren ρ f).
    Proof.
      unfold reify_arr; cbn. apply ap.
      refine (rr_reify_nat r' _ _ @ ap (rr_reify r') (f.2 _ _ _ _ _) @ _).
      exact (ap (fun x => rr_reify r' (f.1 _ _ x)) (rr_reflect_nat r _ _)).
    Qed.

    Definition rr_arr : ReflectReify (tarr A A')
      := {| rr_reflect := @reflect_arr;
            rr_reify := @reify_arr;
            rr_reflect_nat := @reflect_arr_ren;
            rr_reify_nat := @reify_arr_ren |}.

  End Arrow.

  Fixpoint rr (A : T) : ReflectReify A
    := match A with
       | tbase b => Build_ReflectReify (tbase b) (fun Γ n => n) (fun Γ n => nf_ne n)
                      (fun Γ Δ ρ n => idpath) (fun Γ Δ ρ n => idpath)
       | tarr A A' => rr_arr (rr A) (rr A')
       end.

  Definition reflect {A : T} {Γ : list T} : ne B Γ A -> Sem A Γ := rr_reflect (rr A).

  Definition reify {A : T} {Γ : list T} : Sem A Γ -> nf B Γ A := rr_reify (rr A).

  Definition reflect_ren {A : T} {Γ Δ : list T} (ρ : Ren Γ Δ) (n : ne B Γ A)
    : sren ρ (reflect n) = reflect (ne_ren n ρ)
    := rr_reflect_nat (rr A) ρ n.

  Definition reify_ren {A : T} {Γ Δ : list T} (ρ : Ren Γ Δ) (x : Sem A Γ)
    : nf_ren (reify x) ρ = reify (sren ρ x)
    := rr_reify_nat (rr A) ρ x.

  (** Reflecting and reifying a variable of an arrow type η-expands it. *)
  Example reify_reflect_var (b : B) (Γ : list T) (v : fvar Γ (tarr (tbase b) (tbase b)))
    : reify (reflect (ne_var v))
      = nf_lam (nf_ne (ne_app (ne_var (inl v : fvar (cons (tbase b) Γ) _))
                                (nf_ne (ne_var (inr idpath : fvar (cons (tbase b) Γ) _)))))
    := idpath.

End Model.
