(** The syntactic model of the extension [Ω] of a closed theory [T]
    ([Logic/HenkinExtension]). Its domain is the closed terms of the
    signature with Henkin constants; a function symbol builds a term, an
    atom holds when it is in [Ω], and [⊥] is read as [⊥ ∈ Ω]. A formula
    of the [→, ∧, ∀, ⊥] fragment holds under an assignment [ρ] iff its
    instance at [ρ] is in [Ω]. The structure is exploding, its domain
    is inhabited, it validates Peirce's law in the fragment, and it
    satisfies the members of [T] in the fragment; when it satisfies
    [⊥], finitely many members of [T] derive [⊥] one scope up.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory
    (extended version)", arXiv 2006.04399v2, p. 9 (the syntactic model
    and its equivalence with the theory, Theorem 12) and the proof of
    Lemma 18 (pp. 10-11): the model with [A := ⊥ ∈ T']. The paper's
    models are classical when they validate Peirce's law for every
    formula of its language, the [→, ∀, ⊥] fragment; here
    [IsClassicalFrag] asks it for [neg_fragment], since the full
    language's [∨] and [∃] are read as truncations and Peirce's law for
    them does not hold in a syntactic model constructively. The paper's
    domain is the terms over the original signature with free
    variables; here it is the closed terms over [hsig Sg], and
    consistency returns to [Sg] one scope up ([nd_unhenkin]).

    Contents:
    1. Classical in the fragment
    2. The syntactic structure
    3. The truth lemma
    4. Explosion, Peirce's law and the theory

    Layer: Logic.
    Dependencies: Logic Syntax, Fragments, NaturalDeduction,
    KripkeModel, KripkeComplete, TarskiModel, TarskiSound,
    NdcTheoryLaws, HenkinSig, HenkinNd, FormEnum, HenkinEnum,
    HenkinStep, HenkinExtension; TypeTheory Binding, Substitution;
    Combinatorics Maybe; Hierarchy FinSets, List; HoTT Basics, Types,
    Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets List.
From Quince.Combinatorics Require Import Maybe.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax Fragments NaturalDeduction KripkeModel KripkeComplete
  TarskiModel TarskiSound NdcTheoryLaws HenkinSig HenkinNd FormEnum HenkinEnum HenkinStep
  HenkinExtension.

Local Open Scope list_scope.

(** * 1. Classical in the fragment *)

(** Peirce's law holds for the formulas of the [→, ∧, ∀, ⊥] fragment. *)
Definition IsClassicalFrag {Sg : FolSig} {D : Type} (M : TarskiStructure Sg D) (A : HProp)
  : Type
  := forall (n : nat) (φ ψ : form Sg n) (ρ : Fin n -> D), neg_fragment φ -> neg_fragment ψ ->
       tsat M A (fimp (fimp (fimp φ ψ) φ) φ) ρ.

Example isclassical_frag_of {Sg : FolSig} {D : Type} (M : TarskiStructure Sg D) (A : HProp)
  (hC : IsClassicalStructure M A) : IsClassicalFrag M A
  := fun n φ ψ ρ _ _ => hC n φ ψ ρ.

Section SyntacticModel.

  Context `{Funext} {Sg : FolSig} (fe : nat -> maybe (fol_func Sg))
    (pe : nat -> maybe (fol_pred Sg)) (T : form Sg 0 -> Type)
    (hfe : forall f, Hits fe f) (hpe : forall P, Hits pe P).

  Local Notation Ω := (omega_thy fe pe T).

  (** * 2. The syntactic structure *)

  Definition syn_struct : TarskiStructure Sg (term (hsig Sg) 0)
    := {| sfunc := fun f (ts : Fin (fol_func_arity f) -> term (hsig Sg) 0) =>
                     top (Sg := term_sig (hsig Sg)) (inl f) ts ;
          spred := fun P ts => Build_HProp (Ω (fatom (Sg := hsig Sg) P ts)) |}.

  Definition syn_bot : HProp := Build_HProp (Ω fbot).

  Example syn_bot_unfold : syn_bot = Ω fbot :> Type := idpath.

  (** A term evaluates to its embedding's instance. *)
  Lemma syn_teval {m : nat} (t : term Sg m) (ρ : Fin m -> term (hsig Sg) 0)
    : teval syn_struct syn_bot t ρ = subst (temb t) ρ.
  Proof.
    induction t as [m x | m f ts IH]; cbn.
    - reflexivity.
    - f_ap. apply path_forall. intro i. exact (IH i ρ).
  Qed.

  (** * 3. The truth lemma *)

  Theorem syn_truth {m : nat} (φ : form Sg m) (hφ : neg_fragment φ)
    (ρ : Fin m -> term (hsig Sg) 0)
    : tsat syn_struct syn_bot φ ρ <-> Ω (fsubst (femb φ) ρ).
  Proof.
    revert ρ.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intro ρ; cbn in hφ |- *.
    - exact (idmap, idmap).
    - rewrite (path_forall _ _ (fun i => syn_teval (ts i) ρ)). exact (idmap, idmap).
    - destruct hφ as [h1 h2]. split.
      + intro f. apply (snd (omega_imp fe pe T hfe hpe)). intro a.
        exact (fst (IHψ h2 ρ) (f (snd (IHφ h1 ρ) a))).
      + intros w a. exact (snd (IHψ h2 ρ) (fst (omega_imp fe pe T hfe hpe) w (fst (IHφ h1 ρ) a))).
    - destruct hφ as [h1 h2]. split.
      + intros [a b]. exact (snd (omega_and fe pe T hfe hpe) (fst (IHφ h1 ρ) a, fst (IHψ h2 ρ) b)).
      + intro w. exact (snd (IHφ h1 ρ) (fst (fst (omega_and fe pe T hfe hpe) w)),
                        snd (IHψ h2 ρ) (snd (fst (omega_and fe pe T hfe hpe) w))).
    - exact (Empty_rec hφ).
    - split.
      + intro f. apply (snd (omega_all fe pe T hfe hpe)). intro t.
        rewrite finst_lift_sub. exact (fst (IH hφ _) (f t)).
      + intros w d. apply (snd (IH hφ _)).
        rewrite <- finst_lift_sub. exact (fst (omega_all fe pe T hfe hpe) w d).
    - exact (Empty_rec hφ).
  Qed.

  (** * 4. Explosion, Peirce's law and the theory *)

  Theorem syn_exploding : TExploding syn_struct syn_bot.
  Proof.
    intros m φ. induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                               | m φ IH | m φ IH]; intros ρ a; cbn.
    - exact a.
    - exact (omega_closed fe pe T hfe hpe (tr (ndc_rule1 (fun Γ => nd_botE) (ndc_ax a)))).
    - exact (fun _ => IHψ ρ a).
    - exact (IHφ ρ a, IHψ ρ a).
    - exact (tr (inl (IHφ ρ a))).
    - exact (fun d => IH _ a).
    - exact (tr (hconst 0; IH _ a)).
  Qed.

  Theorem syn_classical : IsClassicalFrag syn_struct syn_bot.
  Proof.
    intros n φ ψ ρ hφ hψ.
    apply (snd (syn_truth (fimp (fimp (fimp φ ψ) φ) φ) (((hφ, hψ), hφ), hφ) ρ)).
    apply (omega_closed fe pe T hfe hpe), tr.
    exact (nil; (fun χ i => Empty_rec i, nd_peirce _ _ idpath)).
  Qed.

  Theorem syn_theory {ψ : form Sg 0} (t : T ψ) (hψ : neg_fragment ψ)
    (ρ : Fin 0 -> term (hsig Sg) 0) : tsat syn_struct syn_bot ψ ρ.
  Proof.
    apply (snd (syn_truth ψ hψ ρ)).
    refine (transport Ω _ (omega_theory fe pe T t)).
    refine ((fsubst_var _)^ @ fsubst_ext _ _ _ _).
    intros [].
  Qed.

  (** A context inside the embedded theory is the embedding of one
      inside [T]. *)
  Lemma thy_emb_ctx (Γ : list (form (hsig Sg) 0)) (h : forall ψ, InList ψ Γ -> thy_emb T ψ)
    : {Γ0 : list (form Sg 0) & (forall ψ, InList ψ Γ0 -> T ψ) * (list_map femb Γ0 = Γ)}.
  Proof.
    induction Γ as [|χ Γ IH].
    - exact (nil; (fun ψ i => Empty_rec i, idpath)).
    - destruct (IH (fun ψ i => h ψ (inlist_there χ i))) as [Γ0 [h0 e]].
      destruct (h χ (inlist_here χ Γ)) as [ψ [t p]].
      exists (ψ :: Γ0). split.
      + intros ψ' [q | i].
        * exact (transport T q t).
        * exact (h0 ψ' i).
      + exact (ap011 cons p e).
  Defined. (* data: a context *)

  (** When the structure satisfies [⊥], finitely many members of [T]
      derive [⊥] one scope up. *)
  Theorem syn_bot_derive (a : syn_bot)
    : merely {Γ : list (form Sg 0) & (forall ψ, InList ψ Γ -> T ψ) * nd clas (ctx_shift Γ) fbot}.
  Proof.
    pose proof (omega_bot fe pe T a) as d. strip_truncations.
    destruct d as [Γ [h d]]. destruct (thy_emb_ctx Γ h) as [Γ0 [h0 e]]. destruct e.
    exact (tr (Γ0; (h0, nd_unhenkin clas (φ := fbot) d))).
  Qed.

End SyntacticModel.
