(** Henkin constants: a signature extended by constants [c 0], [c 1],
    ... indexed by [nat], and the substitution of terms for constants
    and variables at once. Scoped syntax has no free variables beyond
    its scope, so the witnesses of Henkin's construction are new
    constants; replacing them by terms lands either in the extended
    signature again (to generalise a constant into a variable) or in
    any signature receiving the original symbols (to return to the
    original language). [fcsub F φ κ σ] sends the constant [c k] to
    [κ k] and the variable [x] to [σ x]; it commutes with substitution
    on either side, and on a formula whose constants are below [N] it
    reads [κ] only below [N].

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory
    (extended version)", arXiv 2006.04399v2, the proof of Lemma 11
    (pp. 7-9), where the Henkin witnesses are the free variables [n]
    fresh for the [n]-th formula.

    Contents:
    1. The extended signature and signature maps
    2. Substituting for constants and variables
    3. Commuting with substitution
    4. Constants below a bound

    Layer: Logic.
    Dependencies: Logic Syntax; TypeTheory Binding, Substitution;
    Hierarchy FinSets; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax.

(** * 1. The extended signature and signature maps *)

(** [Sg] with a constant [inr k] for every [k : nat]. *)
Definition hsig (Sg : FolSig) : FolSig
  := Build_FolSig (fol_func Sg + nat)
       (fun f => match f with inl f => fol_func_arity f | inr _ => 0%nat end)
       (fol_pred Sg) (fun P => fol_pred_arity P).

Example hsig_const_arity (Sg : FolSig) (k : nat) : @fol_func_arity (hsig Sg) (inr k) = 0%nat
  := idpath.

(** The constant [c k]. *)
Definition hconst {Sg : FolSig} {n : nat} (k : nat) : term (hsig Sg) n
  := top (Sg := term_sig (hsig Sg)) (inr k) (fun i => Empty_rec i).

(** The symbols of one signature sent to symbols of another of the same
    arity. *)
Record SigMap (Sg Sg2 : FolSig) := {
  smf : fol_func Sg -> fol_func Sg2 ;
  smf_arity : forall f, fol_func_arity (smf f) = fol_func_arity f ;
  smp : fol_pred Sg -> fol_pred Sg2 ;
  smp_arity : forall P, fol_pred_arity (smp P) = fol_pred_arity P }.

Arguments smf {Sg Sg2} F f : rename.
Arguments smf_arity {Sg Sg2} F f : rename.
Arguments smp {Sg Sg2} F P : rename.
Arguments smp_arity {Sg Sg2} F P : rename.

Definition sigmap_id (Sg : FolSig) : SigMap Sg Sg
  := Build_SigMap Sg Sg idmap (fun _ => idpath) idmap (fun _ => idpath).

(** The symbols of [Sg] inside [hsig Sg]. *)
Definition sigmap_hsig (Sg : FolSig) : SigMap Sg (hsig Sg)
  := Build_SigMap Sg (hsig Sg) inl (fun _ => idpath) idmap (fun _ => idpath).

Example sigmap_hsig_func (Sg : FolSig) (f : fol_func Sg) : smf (sigmap_hsig Sg) f = inl f
  := idpath.

(** * 2. Substituting for constants and variables *)

Section ConstSubst.

  Context {Sg Sg2 : FolSig} (F : SigMap Sg Sg2).

  (** [c k] goes to [κ k] and [x] to [σ x]. *)
  Fixpoint tcsub {m : nat} (t : term (hsig Sg) m)
    : forall {n : nat}, (nat -> term Sg2 n) -> (Fin m -> term Sg2 n) -> term Sg2 n
    := match t with
       | @tvar _ _ x => fun n κ σ => σ x
       | @top _ _ c ts =>
           match c return (forall i : Fin (@fol_func_arity (hsig Sg) c), term (hsig Sg) _)
                          -> forall n, (nat -> term Sg2 n) -> (Fin _ -> term Sg2 n) -> term Sg2 n with
           | inl f => fun ts n κ σ => top (Sg := term_sig Sg2) (smf F f)
                                  (fun i => tcsub (ts (transport Fin (smf_arity F f) i)) κ σ)
           | inr k => fun _ n κ σ => κ k
           end ts
       end.

  Arguments tcsub {m} t {n} κ σ.

  (** The constants moved under one more binder. *)
  Definition kshift {n : nat} (κ : nat -> term Sg2 n) (k : nat) : term Sg2 (S n)
    := rename (κ k) fin_incl.

  Fixpoint fcsub {m : nat} (φ : form (hsig Sg) m)
    : forall {n : nat}, (nat -> term Sg2 n) -> (Fin m -> term Sg2 n) -> form Sg2 n
    := match φ with
       | @fbot _ _ => fun n κ σ => fbot
       | @fatom _ _ P ts => fun n κ σ =>
           fatom (smp F P) (fun i => tcsub (ts (transport Fin (smp_arity F P) i)) κ σ)
       | @fimp _ _ φ ψ => fun n κ σ => fimp (fcsub φ κ σ) (fcsub ψ κ σ)
       | @fand _ _ φ ψ => fun n κ σ => fand (fcsub φ κ σ) (fcsub ψ κ σ)
       | @forr _ _ φ ψ => fun n κ σ => forr (fcsub φ κ σ) (fcsub ψ κ σ)
       | @fall _ _ φ => fun n κ σ => fall (fcsub φ (kshift κ) (lift_sub 1 σ))
       | @fex _ _ φ => fun n κ σ => fex (fcsub φ (kshift κ) (lift_sub 1 σ))
       end.

  Arguments fcsub {m} φ {n} κ σ.

  Example tcsub_hconst {m n : nat} (κ : nat -> term Sg2 n) (σ : Fin m -> term Sg2 n) (k : nat)
    : tcsub (hconst k) κ σ = κ k
    := idpath.

  Context `{Funext}.

  Lemma tcsub_ext {m : nat} (t : term (hsig Sg) m) {n : nat} (κ κ' : nat -> term Sg2 n)
    (σ σ' : Fin m -> term Sg2 n) (hk : forall k, κ k = κ' k) (hs : forall x, σ x = σ' x)
    : tcsub t κ σ = tcsub t κ' σ'.
  Proof.
    induction t as [m x | m [f | k] ts IH]; cbn.
    - exact (hs x).
    - apply (ap (top _)), path_forall; intro i; apply IH; assumption.
    - exact (hk k).
  Qed.

  Lemma fcsub_ext {m : nat} (φ : form (hsig Sg) m) {n : nat} (κ κ' : nat -> term Sg2 n)
    (σ σ' : Fin m -> term Sg2 n) (hk : forall k, κ k = κ' k) (hs : forall x, σ x = σ' x)
    : fcsub φ κ σ = fcsub φ κ' σ'.
  Proof.
    revert n κ κ' σ σ' hk hs.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intros n κ κ' σ σ' hk hs; cbn.
    - reflexivity.
    - exact (ap (fatom _) (path_forall _ _ (fun i => tcsub_ext _ _ _ _ _ hk hs))).
    - exact (ap011 fimp (IHφ _ _ _ _ _ hk hs) (IHψ _ _ _ _ _ hk hs)).
    - exact (ap011 fand (IHφ _ _ _ _ _ hk hs) (IHψ _ _ _ _ _ hk hs)).
    - exact (ap011 forr (IHφ _ _ _ _ _ hk hs) (IHψ _ _ _ _ _ hk hs)).
    - exact (ap fall (IH _ _ _ _ _ (fun k => ap (fun t => rename t fin_incl) (hk k))
                        (lift_sub_ext 1 σ σ' hs))).
    - exact (ap fex (IH _ _ _ _ _ (fun k => ap (fun t => rename t fin_incl) (hk k))
                       (lift_sub_ext 1 σ σ' hs))).
  Qed.

  (** * 3. Commuting with substitution *)

  (** Substituting first in the source: [(t ρ)[κ, σ] = t[κ, ρ[κ, σ]]]. *)
  Lemma tcsub_subst {l : nat} (t : term (hsig Sg) l) {m n : nat}
    (ρ : Fin l -> term (hsig Sg) m) (κ : nat -> term Sg2 n) (σ : Fin m -> term Sg2 n)
    : tcsub (subst t ρ) κ σ = tcsub t κ (fun x => tcsub (ρ x) κ σ).
  Proof.
    induction t as [l x | l [f | k] ts IH]; cbn.
    - reflexivity.
    - apply (ap (top _)), path_forall; intro i; apply IH; assumption.
    - reflexivity.
  Qed.

  (** Substituting afterwards in the target. *)
  Lemma subst_tcsub {m : nat} (t : term (hsig Sg) m) {n p : nat}
    (κ : nat -> term Sg2 n) (σ : Fin m -> term Sg2 n) (τ : Fin n -> term Sg2 p)
    : subst (tcsub t κ σ) τ = tcsub t (fun k => subst (κ k) τ) (fun x => subst (σ x) τ).
  Proof.
    induction t as [m x | m [f | k] ts IH]; cbn.
    - reflexivity.
    - apply (ap (top _)), path_forall; intro i; apply IH; assumption.
    - reflexivity.
  Qed.

  Lemma rename_tcsub {m : nat} (t : term (hsig Sg) m) {n p : nat}
    (κ : nat -> term Sg2 n) (σ : Fin m -> term Sg2 n) (r : Fin n -> Fin p)
    : rename (tcsub t κ σ) r = tcsub t (fun k => rename (κ k) r) (fun x => rename (σ x) r).
  Proof.
    refine (rename_as_subst _ _ @ subst_tcsub _ _ _ _ @ _).
    apply tcsub_ext; intro; exact (rename_as_subst _ _)^.
  Qed.

  Lemma fcsub_fsubst {l : nat} (φ : form (hsig Sg) l) {m n : nat}
    (ρ : Fin l -> term (hsig Sg) m) (κ : nat -> term Sg2 n) (σ : Fin m -> term Sg2 n)
    : fcsub (fsubst φ ρ) κ σ = fcsub φ κ (fun x => tcsub (ρ x) κ σ).
  Proof.
    revert m n ρ κ σ.
    induction φ as [l | l P ts | l φ IHφ ψ IHψ | l φ IHφ ψ IHψ | l φ IHφ ψ IHψ
                   | l φ IH | l φ IH]; intros m n ρ κ σ; cbn.
    - reflexivity.
    - exact (ap (fatom _) (path_forall _ _ (fun i => tcsub_subst _ _ _ _))).
    - exact (ap011 fimp (IHφ _ _ _ _ _) (IHψ _ _ _ _ _)).
    - exact (ap011 fand (IHφ _ _ _ _ _) (IHψ _ _ _ _ _)).
    - exact (ap011 forr (IHφ _ _ _ _ _) (IHψ _ _ _ _ _)).
    - refine (ap fall (IH _ _ _ _ _ @ fcsub_ext _ _ _ _ _ (fun _ => idpath) _)).
      intros [y | []]; cbn.
      + refine (ap (fun t => tcsub t _ _) (rename_as_subst _ _) @ tcsub_subst _ _ _ _ @ _).
        exact (rename_tcsub _ _ _ _)^.
      + reflexivity.
    - refine (ap fex (IH _ _ _ _ _ @ fcsub_ext _ _ _ _ _ (fun _ => idpath) _)).
      intros [y | []]; cbn.
      + refine (ap (fun t => tcsub t _ _) (rename_as_subst _ _) @ tcsub_subst _ _ _ _ @ _).
        exact (rename_tcsub _ _ _ _)^.
      + reflexivity.
  Qed.

  (** Under the binder, renaming then substituting the lifted [τ] is
      substituting then renaming. *)
  Lemma subst_rename_lift {m n : nat} (t : term Sg2 m) (τ : Fin m -> term Sg2 n)
    : subst (rename t fin_incl) (lift_sub 1 τ) = rename (subst t τ) fin_incl.
  Proof.
    exact (subst_rename _ _ _ @ (rename_subst _ _ _)^).
  Qed.

  Lemma fsubst_fcsub {m : nat} (φ : form (hsig Sg) m) {n p : nat}
    (κ : nat -> term Sg2 n) (σ : Fin m -> term Sg2 n) (τ : Fin n -> term Sg2 p)
    : fsubst (fcsub φ κ σ) τ = fcsub φ (fun k => subst (κ k) τ) (fun x => subst (σ x) τ).
  Proof.
    revert n p κ σ τ.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intros n p κ σ τ; cbn.
    - reflexivity.
    - exact (ap (fatom _) (path_forall _ _ (fun i => subst_tcsub _ _ _ _))).
    - exact (ap011 fimp (IHφ _ _ _ _ _) (IHψ _ _ _ _ _)).
    - exact (ap011 fand (IHφ _ _ _ _ _) (IHψ _ _ _ _ _)).
    - exact (ap011 forr (IHφ _ _ _ _ _) (IHψ _ _ _ _ _)).
    - refine (ap fall (IH _ _ _ _ _ @ fcsub_ext _ _ _ _ _ _ _)).
      + intro k. exact (subst_rename_lift _ _).
      + intros [y | []]; [exact (subst_rename_lift _ _) | reflexivity].
    - refine (ap fex (IH _ _ _ _ _ @ fcsub_ext _ _ _ _ _ _ _)).
      + intro k. exact (subst_rename_lift _ _).
      + intros [y | []]; [exact (subst_rename_lift _ _) | reflexivity].
  Qed.

  (** Weakening commutes with [fcsub]. *)
  Lemma fcsub_fshift {m n : nat} (φ : form (hsig Sg) m) (κ : nat -> term Sg2 n)
    (σ : Fin m -> term Sg2 n)
    : fcsub (fshift φ) (kshift κ) (lift_sub 1 σ) = fshift (fcsub φ κ σ).
  Proof.
    refine (fcsub_fsubst _ _ _ _ @ _ @ (fsubst_fcsub _ _ _ _)^).
    apply fcsub_ext; intro; exact (rename_as_subst _ _).
  Qed.

  (** Instantiation commutes with [fcsub]. *)
  Lemma fcsub_finst {m n : nat} (φ : form (hsig Sg) (S m)) (t : term (hsig Sg) m)
    (κ : nat -> term Sg2 n) (σ : Fin m -> term Sg2 n)
    : fcsub (finst φ t) κ σ = finst (fcsub φ (kshift κ) (lift_sub 1 σ)) (tcsub t κ σ).
  Proof.
    refine (fcsub_fsubst _ _ _ _ @ _ @ (fsubst_fcsub _ _ _ _)^).
    apply fcsub_ext.
    - intro k. exact ((subst_rename _ _ _ @ subst_var _)^).
    - intros [y | []]; cbn.
      + exact ((subst_rename _ _ _ @ subst_var _)^).
      + reflexivity.
  Qed.

End ConstSubst.

Arguments tcsub {Sg Sg2} F {m} t {n} κ σ.
Arguments fcsub {Sg Sg2} F {m} φ {n} κ σ.

(** * 4. Constants below a bound *)

Section Bound.

  Context {Sg : FolSig}.

  (** Every constant [c k] of the term has [k < N]. *)
  Fixpoint tbound (N : nat) {m : nat} (t : term (hsig Sg) m) : Type
    := match t with
       | @tvar _ _ _ => Unit
       | @top _ _ c ts =>
           match c return (forall i : Fin (@fol_func_arity (hsig Sg) c), term (hsig Sg) _)
                          -> Type with
           | inl f => fun ts => forall i, tbound N (ts i)
           | inr k => fun _ => (k < N)%nat
           end ts
       end.

  Fixpoint fbound (N : nat) {m : nat} (φ : form (hsig Sg) m) : Type
    := match φ with
       | @fbot _ _ => Unit
       | @fatom _ _ P ts => forall i, tbound N (ts i)
       | @fimp _ _ φ ψ => fbound N φ * fbound N ψ
       | @fand _ _ φ ψ => fbound N φ * fbound N ψ
       | @forr _ _ φ ψ => fbound N φ * fbound N ψ
       | @fall _ _ φ => fbound N φ
       | @fex _ _ φ => fbound N φ
       end.

  Example tbound_hconst {m : nat} : tbound (m := m) 3 (hconst 2) = (2 < 3)%nat
    := idpath.

  Context {Sg2 : FolSig} (F : SigMap Sg Sg2) `{Funext}.

  (** On a term with constants below [N], [κ] matters only below [N]. *)
  Lemma tcsub_bound {N m : nat} (t : term (hsig Sg) m) (b : tbound N t) {n : nat}
    (κ κ' : nat -> term Sg2 n) (σ : Fin m -> term Sg2 n) (hk : forall k, (k < N)%nat -> κ k = κ' k)
    : tcsub F t κ σ = tcsub F t κ' σ.
  Proof.
    induction t as [m x | m [f | k] ts IH]; cbn in *.
    - reflexivity.
    - apply (ap (top _)), path_forall; intro i; apply IH; try exact (b _); assumption.
    - exact (hk k b).
  Qed.

  Lemma fcsub_bound {N m : nat} (φ : form (hsig Sg) m) (b : fbound N φ) {n : nat}
    (κ κ' : nat -> term Sg2 n) (σ : Fin m -> term Sg2 n) (hk : forall k, (k < N)%nat -> κ k = κ' k)
    : fcsub F φ κ σ = fcsub F φ κ' σ.
  Proof.
    revert n κ κ' σ hk.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intros n κ κ' σ hk; cbn in *.
    - reflexivity.
    - exact (ap (fatom _) (path_forall _ _ (fun i => tcsub_bound _ (b _) _ _ _ hk))).
    - exact (ap011 fimp (IHφ (fst b) _ _ _ _ hk) (IHψ (snd b) _ _ _ _ hk)).
    - exact (ap011 fand (IHφ (fst b) _ _ _ _ hk) (IHψ (snd b) _ _ _ _ hk)).
    - exact (ap011 forr (IHφ (fst b) _ _ _ _ hk) (IHψ (snd b) _ _ _ _ hk)).
    - exact (ap fall (IH b _ _ _ _ (fun k p => ap (fun t => rename t fin_incl) (hk k p)))).
    - exact (ap fex (IH b _ _ _ _ (fun k p => ap (fun t => rename t fin_incl) (hk k p)))).
  Qed.

End Bound.
