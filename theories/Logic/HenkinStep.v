(** The Henkin step of the extension lemma, with [⊥] as the falsity.
    A closed theory [T] of the original signature is embedded in the
    signature with Henkin constants ([thy_emb]), and every Henkin axiom
    [φₖ[cₖ] → ∀φₖ] of the enumeration [henum] is added ([henkin_thy]).
    The result is consistent when the embedded theory is: a finite
    context inside it lies inside the Henkin axioms below some [N]
    followed by embedded formulas, and the axioms are removed largest
    index first, each one's constant being above every constant of the
    rest. That needs bounds on the constants of a formula after
    substitution, which section 1 gives.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory
    (extended version)", arXiv 2006.04399v2, the proof of Lemma 11, step
    b (p. 8), for [ϕ⊥ := ⊥]. There the theory is over the original
    signature and the witnesses are fresh variables.

    Contents:
    1. Bounds on constants under substitution
    2. The Henkin step

    Layer: Logic.
    Dependencies: Logic Syntax, ContextIncl, NaturalDeduction,
    TarskiSound, HenkinSig, HenkinNd, HenkinEnum; TypeTheory Binding,
    Substitution; Combinatorics Maybe; Hierarchy FinSets, List,
    ListLength; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListLength.
From Quince.Combinatorics Require Import Maybe.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax ContextIncl NaturalDeduction TarskiSound HenkinSig HenkinNd
  HenkinEnum.

Local Open Scope list_scope.

(** * 1. Bounds on constants under substitution *)

Section Bounds.

  Context {Sg : FolSig}.

  Lemma tbound_mono {N M m : nat} (t : term (hsig Sg) m) (l : (N <= M)%nat) (b : tbound N t)
    : tbound M t.
  Proof.
    induction t as [m x | m [f | k] ts IH]; cbn in *.
    - exact tt.
    - intro i. exact (IH i (b i)).
    - exact (leq_trans b l).
  Defined. (* data: the bound *)

  Lemma fbound_mono {N M m : nat} (φ : form (hsig Sg) m) (l : (N <= M)%nat) (b : fbound N φ)
    : fbound M φ.
  Proof.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; cbn in *.
    - exact tt.
    - intro i. exact (tbound_mono _ l (b i)).
    - exact (IHφ (fst b), IHψ (snd b)).
    - exact (IHφ (fst b), IHψ (snd b)).
    - exact (IHφ (fst b), IHψ (snd b)).
    - exact (IH b).
    - exact (IH b).
  Defined. (* data: the bound *)

  Lemma tbound_rename {N m : nat} (t : term (hsig Sg) m) (b : tbound N t) {n : nat}
    (ρ : Fin m -> Fin n) : tbound N (rename t ρ).
  Proof.
    revert n ρ. induction t as [m x | m [f | k] ts IH]; intros n ρ; cbn in *.
    - exact tt.
    - intro i. exact (IH i (b i) _ _).
    - exact b.
  Defined. (* data: the bound *)

  Lemma tbound_subst {N m : nat} (t : term (hsig Sg) m) (b : tbound N t) {n : nat}
    (σ : Fin m -> term (hsig Sg) n) (hσ : forall x, tbound N (σ x)) : tbound N (subst t σ).
  Proof.
    revert n σ hσ. induction t as [m x | m [f | k] ts IH]; intros n σ hσ; cbn in *.
    - exact (hσ x).
    - intro i. exact (IH i (b i) _ _ hσ).
    - exact b.
  Defined. (* data: the bound *)

  Lemma fbound_fsubst {N m : nat} (φ : form (hsig Sg) m) (b : fbound N φ) {n : nat}
    (σ : Fin m -> term (hsig Sg) n) (hσ : forall x, tbound N (σ x)) : fbound N (fsubst φ σ).
  Proof.
    revert n σ hσ.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intros n σ hσ; cbn in *.
    - exact tt.
    - intro i. exact (tbound_subst _ (b i) _ hσ).
    - exact (IHφ (fst b) _ _ hσ, IHψ (snd b) _ _ hσ).
    - exact (IHφ (fst b) _ _ hσ, IHψ (snd b) _ _ hσ).
    - exact (IHφ (fst b) _ _ hσ, IHψ (snd b) _ _ hσ).
    - apply IH; [exact b|]. intros [y | []]; cbn.
      + exact (tbound_rename _ (hσ y) _).
      + exact tt.
    - apply IH; [exact b|]. intros [y | []]; cbn.
      + exact (tbound_rename _ (hσ y) _).
      + exact tt.
  Defined. (* data: the bound *)

End Bounds.

(** * 2. The Henkin step *)

Section HenkinStep.

  Context `{Funext} {Sg : FolSig} (fe : nat -> maybe (fol_func Sg))
    (pe : nat -> maybe (fol_pred Sg)) (T : form Sg 0 -> Type).

  (** The theory [T] embedded in the extended signature. *)
  Definition thy_emb : form (hsig Sg) 0 -> Type
    := fun φ => {ψ : form Sg 0 & T ψ * (femb ψ = φ)}.

  (** [T] with every Henkin axiom of the enumeration. *)
  Definition henkin_thy : form (hsig Sg) 0 -> Type
    := fun φ => thy_emb φ + {k : nat & henkin_ax (henum fe pe k) k = φ}.

  Example henkin_thy_ax (k : nat) : henkin_thy (henkin_ax (henum fe pe k) k)
    := inr (k; idpath).

  (** The Henkin axioms of index below [N], the largest first. *)
  Fixpoint hax_upto (N : nat) : list (form (hsig Sg) 0)
    := match N with
       | O => nil
       | S N => henkin_ax (henum fe pe N) N :: hax_upto N
       end.

  Example hax_upto_one : hax_upto 1 = henkin_ax (henum fe pe 0) 0 :: nil := idpath.

  Lemma fbound_henkin_ax {k N : nat} (l : (k < N)%nat)
    : fbound N (henkin_ax (henum fe pe k) k).
  Proof.
    pose proof (fbound_mono _ (leq_trans (leq_succ_r (leq_refl k)) l) (henum_bound fe pe k)) as b.
    split.
    - apply (fbound_fsubst _ b). intros [[] | []]. exact l.
    - exact b.
  Defined. (* data: the bound *)

  Lemma hax_upto_bound (N : nat) : AllBound N (hax_upto N).
  Proof.
    induction N as [|N IH]; intros ψ i.
    - exact (Empty_rec i).
    - destruct i as [p | i].
      + destruct p. exact (fbound_henkin_ax (leq_refl _)).
      + exact (fbound_mono _ (leq_succ_r (leq_refl N)) (IH ψ i)).
  Defined. (* data: the bound *)

  Lemma hax_upto_in {k N : nat} (l : (k < N)%nat)
    : InList (henkin_ax (henum fe pe k) k) (hax_upto N).
  Proof.
    induction l as [|N l IH].
    - exact (inlist_here _ _).
    - exact (inlist_there _ IH).
  Defined. (* data: membership is proof-relevant *)

  Lemma hax_upto_mono {N M : nat} (l : (N <= M)%nat) {ψ : form (hsig Sg) 0}
    (i : InList ψ (hax_upto N)) : InList ψ (hax_upto M).
  Proof.
    induction l as [|M l IH].
    - exact i.
    - exact (inlist_there _ IH).
  Defined. (* data: membership is proof-relevant *)

  (** The Henkin axioms below [N] removed, the largest first: each
      one's constant is fresh for the rest and for embedded formulas. *)
  Lemma hax_elim (N : nat) (Δ : list (form (hsig Sg) 0)) (bΔ : AllBound 0 Δ)
    (d : nd clas (hax_upto N ++ Δ) fbot) : nd clas Δ fbot.
  Proof.
    induction N as [|N IH].
    - exact d.
    - apply IH. refine (henkin_elim N _ (henum_bound fe pe N) d).
      intros ψ i. destruct ((equiv_inlist_app _ _ _)^-1 i) as [j | j].
      + exact (hax_upto_bound N ψ j).
      + exact (fbound_mono _ (leq_zero_l N) (bΔ ψ j)).
  Defined. (* data: a derivation *)

  (** A finite context inside [henkin_thy] lies inside some Henkin
      axioms followed by a context inside [thy_emb]. *)
  Lemma henkin_ctx (Γ : list (form (hsig Sg) 0)) (h : forall ψ, InList ψ Γ -> henkin_thy ψ)
    : {N : nat & {Δ : list (form (hsig Sg) 0) &
        (forall ψ, InList ψ Δ -> thy_emb ψ) * ctx_incl Γ (hax_upto N ++ Δ)}}.
  Proof.
    induction Γ as [|χ Γ IH].
    - exact (0%nat; (nil; (fun ψ i => Empty_rec i, ctx_incl_nil _))).
    - destruct (IH (fun ψ i => h ψ (inlist_there χ i))) as [N [Δ [hΔ inc]]].
      destruct (h χ (inlist_here χ Γ)) as [e | [k p]].
      + exists N, (χ :: Δ). split.
        * intros ψ [q | i].
          -- exact (transport thy_emb q e).
          -- exact (hΔ ψ i).
        * intros ψ [q | i].
          -- exact (equiv_inlist_app (hax_upto N) (χ :: Δ) ψ (inr (inl q))).
          -- destruct ((equiv_inlist_app _ _ _)^-1 (inc ψ i)) as [j | j].
             ++ exact (equiv_inlist_app (hax_upto N) (χ :: Δ) ψ (inl j)).
             ++ exact (equiv_inlist_app (hax_upto N) (χ :: Δ) ψ (inr (inr j))).
      + exists (N + S k)%nat, Δ. split.
        * exact hΔ.
        * intros ψ [q | i].
          -- refine (equiv_inlist_app _ _ _ (inl _)).
             exact (transport (fun x => InList x _) (p @ q) (hax_upto_in (leq_add_l (S k) N))).
          -- destruct ((equiv_inlist_app _ _ _)^-1 (inc ψ i)) as [j | j].
             ++ exact (equiv_inlist_app _ _ _ (inl (hax_upto_mono (leq_add_r N (S k)) j))).
             ++ exact (equiv_inlist_app _ _ _ (inr j)).
  Defined. (* data: a context *)

  (** Step b: the Henkin axioms keep consistency. *)
  Theorem henkin_consistent (d : NdcTheory henkin_thy fbot) : NdcTheory thy_emb fbot.
  Proof.
    destruct (henkin_ctx d.1 (fst d.2)) as [N [Δ [hΔ inc]]].
    exists Δ. split; [exact hΔ|].
    refine (hax_elim N Δ _ (nd_weaken clas (snd d.2) _ inc)).
    intros ψ i. destruct (hΔ ψ i) as [χ [_ p]]. destruct p. exact (fbound_femb χ).
  Defined. (* data: a derivation *)

End HenkinStep.
