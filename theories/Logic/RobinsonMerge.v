(** Two existential quantifiers merged into one in Q. For [φ(x, y)],
    Kirst and Peters' [ψ(z)] is
    [∃x. (∃k. z = x + k) ∧ ∃y. (∃k. z = k + y) ∧ φ(x, y)]
    ([fmerge]), which is [Δ₁] when [φ] is ([delta1_fmerge]), and Q
    derives [(∃x. ∃y. φ) ↔ ∃z. ψ(z)] at every scope
    ([qd_fmerge_fwd], [qd_fmerge_bwd]): forward with [z := x + y], whose
    bounds hold by reflexivity, backward by dropping the bounds.

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, proof of Lemma 32, p. 30:12.

    Contents:
    1. The merged formula
    2. Forward: [z := x + y]
    3. Backward: the bounds dropped

    Layer: Logic.
    Dependencies: Logic RobinsonBounded, RobinsonLeibniz, RobinsonOpen,
    RobinsonChurch, Robinson, Syntax, NaturalDeduction; TypeTheory
    Binding, Substitution; Hierarchy FinSets, List; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction Robinson RobinsonChurch
  RobinsonOpen RobinsonLeibniz RobinsonBounded.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The merged formula *)

(** [φ(x, y)] moved past [z]: [y], [x], [z], then the free variables. *)
Definition merge_sub {n : nat} : Fin (S (S n)) -> term pa_sig (S (S (S n)))
  := fun v => match v with
              | inl (inl i) => tvar (fin_incl (fin_incl (fin_incl i)))
              | inl (inr _) => v1
              | inr _ => v0
              end.

(** [ψ(z) := ∃x. (∃k. z = x + k) ∧ ∃y. (∃k. z = k + y) ∧ φ(x, y)]. *)
Definition fmerge {n : nat} (φ : form pa_sig (S (S n))) : form pa_sig (S n)
  := fbex_l v0 (fbex_r v1 (fsubst φ merge_sub)).

(** [τ] extended by [x := a] and [y := b]. *)
Definition sub_xy {m n : nat} (τ : Fin n -> term pa_sig m) (a b : term pa_sig m)
  : Fin (S (S n)) -> term pa_sig m
  := fun v => match v with inl (inl i) => τ i | inl (inr _) => a | inr _ => b end.

Example merge_sub_y {n : nat} : merge_sub (n := n) (inr tt) = v0 := idpath.

Example fmerge_bot : fmerge (n := 0) fbot = fbex_l v0 (fbex_r v1 fbot) := idpath.

Example sub_xy_x {m n : nat} (τ : Fin n -> term pa_sig m) (a b : term pa_sig m)
  : sub_xy τ a b (inl (inr tt)) = a := idpath.

Section Merge.

  Context `{Funext}.

  Lemma delta1_fmerge {n : nat} (φ : form pa_sig (S (S n))) (h : delta1 φ)
    : delta1 (fmerge φ).
  Proof.
    exact (delta1_fbex_l _ _ (delta1_fbex_r _ _ (delta1_fsubst _ _ h))).
  Qed.

  (** * 2. Forward: [z := x + y] *)

  Lemma subst_rename_inst {m : nat} (t s : term pa_sig m)
    : subst (rename t fin_incl) (inst_sub s) = t.
  Proof.
    rewrite subst_rename. refine (_ @ subst_var t). apply subst_ext. intro x. reflexivity.
  Qed.

  Lemma subst_tsh2_inst {m : nat} (t s : term pa_sig m)
    : subst (tsh2 t) (lift_sub 1 (inst_sub s)) = rename t fin_incl.
  Proof.
    unfold tsh2. rewrite subst_rename, rename_as_subst. apply subst_ext. intro x.
    reflexivity.
  Qed.

  (** The bounded existentials introduced. *)
  Lemma qd_fbex_l_intro {m : nat} {Γ : list (form pa_sig m)} (s a k : term pa_sig m)
    (χ : form pa_sig (S m))
    (e : nd clas Γ (feq s (tplus a k))) (d : nd clas Γ (finst χ a))
    : nd clas Γ (fbex_l s χ).
  Proof.
    unfold fbex_l. refine (nd_exI a _). unfold finst in *. cbn [fsubst].
    refine (nd_andI _ d). refine (nd_exI k _). unfold finst. rewrite !fsubst_feq, !subst_tplus, subst_tsh2_inst.
    cbn [subst lift_sub inst_sub v0 v1 var0 var1 fin_incl].
    rewrite !subst_rename_inst. exact e.
  Qed.

  Lemma qd_fbex_r_intro {m : nat} {Γ : list (form pa_sig m)} (s k b : term pa_sig m)
    (χ : form pa_sig (S m))
    (e : nd clas Γ (feq s (tplus k b))) (d : nd clas Γ (finst χ b))
    : nd clas Γ (fbex_r s χ).
  Proof.
    unfold fbex_r. refine (nd_exI b _). unfold finst in *. cbn [fsubst].
    refine (nd_andI _ d). refine (nd_exI k _). unfold finst. rewrite !fsubst_feq, !subst_tplus, subst_tsh2_inst.
    cbn [subst lift_sub inst_sub v0 v1 var0 var1 fin_incl].
    rewrite !subst_rename_inst. exact e.
  Qed.

  Lemma qd_fmerge_intro {m n : nat} {Γ : list (form pa_sig m)} (hQ : qin Γ)
    (φ : form pa_sig (S (S n))) (τ : Fin n -> term pa_sig m) (a b : term pa_sig m)
    (d : nd clas Γ (fsubst φ (sub_xy τ a b)))
    : nd clas Γ (fsubst (fex (fmerge φ)) τ).
  Proof.
    cbn [fsubst]. unfold fmerge. rewrite fsubst_fbex_l.
    refine (nd_exI (tplus a b) _).
    rewrite fsubst_fbex_r. unfold finst. rewrite fsubst_fbex_l, fsubst_fbex_r.
    cbn [subst lift_sub inst_sub v0 v1 var0 var1 fin_incl]. rewrite !fsubst_fsubst.
    rewrite (@fsubst_ext _ _ _ φ _ _ (sub_xy (fun i => tsh2 (τ i)) v1 v0)).
    2: { intros [[i | []] | []]; try reflexivity. cbn [merge_sub subst fin_incl sub_xy].
         rewrite !rename_rename, subst_rename. unfold tsh2. rewrite rename_as_subst.
         apply subst_ext. intro j. reflexivity. }
    cbn [subst rename inst_sub lift_sub fin_incl var0].
    refine (qd_fbex_l_intro _ a b _ (qd_refl hQ _) _).
    unfold finst. rewrite fsubst_fbex_r, subst_rename_inst.
    refine (qd_fbex_r_intro _ a b _ (qd_refl hQ _) _).
    unfold finst. rewrite !fsubst_fsubst.
    refine (transport (nd clas Γ) _ d). apply fsubst_ext.
    intros [[i | []] | []]; cbn [sub_xy subst lift_sub inst_sub v0 v1 var0 var1 fin_incl].
    - unfold tsh2. rewrite subst_rename. refine ((subst_var _)^ @ _).
      apply subst_ext. intro j. reflexivity.
    - exact (subst_rename_inst _ _)^.
    - reflexivity.
  Qed.

  Local Notation h0 := (inlist_here _ _).

  (** [(∃x. ∃y. φ) → ∃z. ψ(z)]. *)
  Theorem qd_fmerge_fwd {n : nat} (φ : form pa_sig (S (S n)))
    : nd clas (qctx n) (fimp (fex (fex φ)) (fex (fmerge φ))).
  Proof.
    apply nd_impI. refine (nd_exE (nd_ax h0) _). refine (nd_exE (nd_ax h0) _).
    pose (hQ2 := qin_cons φ (qin_shift (qin_cons (fex φ)
                   (qin_shift (qin_cons (fex (fex φ)) (qin_qctx n)))))).
    unfold fshift. rewrite fsubst_fsubst.
    refine (qd_fmerge_intro hQ2 φ _ v1 v0 _).
    refine (transport (nd clas _) _ (nd_ax h0)).
    refine ((fsubst_var φ)^ @ _). apply fsubst_ext. intros [[i | []] | []]; reflexivity.
  Qed.


  (** * 3. Backward: the bounds dropped *)

  (** [∃z. ψ(z) → ∃x. ∃y. φ]. *)
  Theorem qd_fmerge_bwd {n : nat} (φ : form pa_sig (S (S n)))
    : nd clas (qctx n) (fimp (fex (fmerge φ)) (fex (fex φ))).
  Proof.
    apply nd_impI. refine (nd_exE (nd_ax h0) _). unfold fmerge, fbex_l.
    refine (nd_exE (nd_ax h0) _). unfold fbex_r.
    refine (nd_exE (nd_andE2 (nd_ax h0)) _).
    unfold fshift. rewrite !fsubst_fsubst. cbn [fsubst].
    refine (nd_exI v1 _). unfold finst. cbn [fsubst]. refine (nd_exI v0 _).
    unfold finst. rewrite !fsubst_fsubst.
    refine (transport (nd clas _) _ (nd_andE2 (nd_ax h0))).
    apply fsubst_ext. intros [[i | []] | []]; reflexivity.
  Qed.

End Merge.
