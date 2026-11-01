(** Rosser's refinement of a weak representation. Let [ψ(x, y, k)] be
    positive and [Δ₁], and let a relation [R] on [nat] be weakly
    represented by [∃k. ψ]: [R x y] exactly when Q derives
    [∃k. ψ(x̄, ȳ, k)]. If [R] is deterministic, it is captured by
    [φ(x, y) := ∃k. φ'(x, y, k)], where
    [φ'(x, y, k) := ψ(x, y, k) ∧ ∀y'k'. y' + k' ≤ y + k → ψ(x, y', k') → y' = y]
    ([rosser]): [R x y] exactly when Q derives
    [∀y'. φ(x̄, y') ↔ y' = ȳ] ([rosser_captures]), the form that
    [CTQ] asks for.

    Given [R x y], soundness for positive sentences gives a [k] with
    [ψ(x̄, ȳ, k̄)] true in ℕ, and Σ₁-completeness derives it. The tail of
    [φ'(x̄, ȳ, k̄)] is a case distinction over numerals [y', k' ≤ y + k]
    ([qd_rosser_tail_num]): [y' = ȳ] closes a case, and otherwise Q
    refutes [ψ(x̄, ī, j̄)] by [Δ₁], since a derivation would give [R x i]
    and so [i = y]. The source verifies [φ'(x̄, ȳ, k̄)] in ℕ and derives
    it by Σ₁-completeness instead; constructively Q reaches ℕ only
    through the Gödel–Gentzen translation, so the tail, which is not
    positive, is derived from the [Δ₁] decisions here. Two witnesses
    [φ'(x̄, ȳ, k̄)] and [φ'(x̄, y', k')] are compared by the totality of
    [≤] against the numeral [y + k] ([qd_rosser_capture]).

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, proof of Fact 34, pp. 30:12-30:13.

    Contents:
    1. The refined formula
    2. Instances of the tail
    3. The capture derived
    4. Rosser's refinement

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, Robinson, RobinsonChurch,
    RobinsonOpen, RobinsonLeibniz, RobinsonBounded, RobinsonMerge,
    RobinsonOrder, SigmaCompleteness, RobinsonFriedman, Diophantine,
    RobinsonModel, RobinsonIncompleteness; TypeTheory Binding,
    Substitution; Hierarchy FinSets, List; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction Robinson RobinsonChurch RobinsonOpen
  RobinsonLeibniz RobinsonBounded RobinsonMerge RobinsonOrder SigmaCompleteness RobinsonFriedman Diophantine
  RobinsonModel RobinsonIncompleteness.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The refined formula *)

(** [∀y'k'. y' + k' ≤ b + c → ψ(a, y', k') → y' = b]. *)
Definition rosser_tail {n : nat} (ψ : form pa_sig 3) (a b c : term pa_sig n) : form pa_sig n
  := fall (fall (fimp (fle (tplus v1 v0) (tplus (tsh2 b) (tsh2 c)))
                      (fimp (fsubst ψ (sub3 (tsh2 a) v1 v0)) (feq v1 (tsh2 b))))).

(** [x], the first of three variables. *)
Definition rosser_x : Fin 3 := inl (inl (inr tt)).

(** [φ'(x, y, k) := ψ(x, y, k) ∧ ∀y'k'. y' + k' ≤ y + k → ψ(x, y', k') → y' = y]. *)
Definition rosser_body (ψ : form pa_sig 3) : form pa_sig 3
  := fand ψ (rosser_tail ψ (tvar rosser_x) (tvar var1) (tvar var0)).

(** [φ(x, y) := ∃k. φ'(x, y, k)]. *)
Definition rosser (ψ : form pa_sig 3) : form pa_sig 2
  := fex (rosser_body ψ).

Example rosser_x_sub3 : sub3 (n := 0) tzero (num 1) (num 2) rosser_x = tzero := idpath.

Example rosser_tail_bot
  : rosser_tail (n := 0) fbot tzero tzero tzero
    = fall (fall (fimp (fle (tplus v1 v0) (tplus (tsh2 tzero) (tsh2 tzero)))
                       (fimp fbot (feq v1 (tsh2 tzero)))))
  := idpath.

Example rosser_body_bot
  : rosser_body fbot = fand fbot (rosser_tail fbot (tvar rosser_x) (tvar var1) (tvar var0))
  := idpath.

Example rosser_bot : rosser fbot = fex (rosser_body fbot) := idpath.

Section Rosser.

  Context `{Funext}.

  (** * 2. Instances of the tail *)

  Lemma fsubst_rosser_tail {m n : nat} (ψ : form pa_sig 3) (a b c : term pa_sig m)
    (τ : Fin m -> term pa_sig n)
    : fsubst (rosser_tail ψ a b c) τ = rosser_tail ψ (subst a τ) (subst b τ) (subst c τ).
  Proof.
    unfold rosser_tail. cbn [fsubst]. rewrite fsubst_fle, !fsubst_feq, !subst_tplus, !subst_tsh2.
    rewrite fsubst_fsubst. cbn [subst lift_sub v0 v1 var0 var1 fin_incl].
    do 4 f_ap. apply fsubst_ext. intros [[[[] | []] | []] | []]; cbn.
    - exact (subst_tsh2 a τ).
    - reflexivity.
    - reflexivity.
  Qed.

  Lemma fsubst_rosser_body {n : nat} (ψ : form pa_sig 3) (a b c : term pa_sig n)
    : fsubst (rosser_body ψ) (sub3 a b c) = fand (fsubst ψ (sub3 a b c)) (rosser_tail ψ a b c).
  Proof.
    unfold rosser_body. cbn [fsubst]. rewrite fsubst_rosser_tail. reflexivity.
  Qed.

  (** The tail instantiated at [y' := s] and [k' := t]. *)
  Lemma qd_rosser_tail_inst {n : nat} {Γ : list (form pa_sig n)} (ψ : form pa_sig 3)
    {a b c : term pa_sig n} (h : nd clas Γ (rosser_tail ψ a b c)) (s t : term pa_sig n)
    : nd clas Γ (fimp (fle (tplus s t) (tplus b c)) (fimp (fsubst ψ (sub3 a s t)) (feq s b))).
  Proof.
    pose proof (nd_allE t (nd_allE s h)) as d. unfold rosser_tail, finst in d. cbn [fsubst] in d.
    rewrite !fsubst_fle, !fsubst_feq, !subst_tplus, !fsubst_fsubst in d.
    rewrite !subst_tsh2_inst, !subst_rename_inst in d.
    cbn [subst lift_sub inst_sub v0 v1 var0 var1 fin_incl] in d.
    refine (transport (nd clas Γ) _ d). do 3 f_ap. apply path_forall.
    intros [[[[] | []] | []] | []]; cbn [sub3 subst v0 v1 var0 var1 inst_sub fin_incl].
    - unfold tsh2. rewrite !subst_rename. refine (_ @ subst_var a). apply subst_ext. intro x.
      cbn [fin_incl]. exact (subst_rename_inst _ _).
    - exact (subst_rename_inst _ _).
    - reflexivity.
  Qed.

  Lemma fclose_sub3_num (χ : form pa_sig 3) (x i j : nat) {n : nat}
    : fclose (n := n) (fsubst χ (sub3 (num x) (num i) (num j)))
      = fsubst χ (sub3 (num x) (num i) (num j)).
  Proof.
    unfold fclose. rewrite fsubst_fsubst. apply (ap (fsubst χ)), path_forall.
    intros [[[[] | []] | []] | []]; exact (subst_num _ _).
  Qed.

  Lemma fclose_sub2_num (χ : form pa_sig 2) (x y : nat) {n : nat}
    : fclose (n := n) (fsubst χ (sub2 (num x) (num y))) = fsubst χ (sub2 (num x) (num y)).
  Proof.
    unfold fclose. rewrite fsubst_fsubst. apply (ap (fsubst χ)), path_forall.
    intros [[[] | []] | []]; exact (subst_num _ _).
  Qed.

  (** Under the binder of [∃k], [x := a] and [y := b] become [sub3]. *)
  Lemma fsubst_lift_sub2 (χ : form pa_sig 3) {n : nat} (a b : term pa_sig n)
    : fsubst χ (lift_sub 1 (sub2 a b)) = fsubst χ (sub3 (rename a fin_incl) (rename b fin_incl) v0).
  Proof.
    apply (ap (fsubst χ)), path_forall. intros [[[[] | []] | []] | []]; reflexivity.
  Qed.

  Local Notation h0 := (inlist_here _ _).
  Local Notation h2 := (inlist_there _ (inlist_there _ (inlist_here _ _))).

  (** [φ'(x̄, ȳ, k̄)]'s tail, once Q refutes [ψ(x̄, ī, j̄)] for every
      [i ≠ y] with [i, j ≤ y + k]. *)
  Lemma qd_rosser_tail_num (ψ : form pa_sig 3) (x y k : nat) {n : nat} {Γ : list (form pa_sig n)}
    (hQ : qin Γ)
    (hneg : forall i j, i <= y + k -> j <= y + k -> i <> y ->
            nd clas (qctx 0) (fneg (fsubst ψ (sub3 (num x) (num i) (num j)))))
    : nd clas Γ (rosser_tail ψ (num x) (num y) (num k)).
  Proof.
    unfold rosser_tail. apply nd_allI, nd_allI, nd_impI. unfold tsh2. rewrite !rename_num.
    match goal with |- nd clas (?A :: ?G) _ =>
      assert (hQ2 : qin (A :: G)) by exact (qin_cons A (qin_shift (qin_shift hQ)));
      pose proof (nd_ax (inlist_here A G) : nd clas (A :: G) A) as e
    end.
    pose proof (qd_fle_cong hQ2 (qd_refl hQ2 _) (qd_num_plus hQ2 y k) e) as hle.
    refine (qd_fle_sum_cases (y + k) hQ2 v1 v0 _ hle _). intros i j li lj.
    apply nd_impI, nd_impI, nd_impI.
    match goal with |- nd clas (?A :: ?B :: ?C :: ?G) _ =>
      assert (hQ5 : qin (A :: B :: C :: G)) by exact (qin_cons A (qin_cons B (qin_cons C hQ2)))
    end.
    destruct (dec_paths i y) as [p | ne].
    - destruct p. exact (nd_ax h2).
    - apply nd_botE. pose proof (qd_closed hQ5 (hneg i j li lj ne)) as dn.
      change (fclose (fneg ?A)) with (fneg (n := S (S n)) (fclose A)) in dn. rewrite fclose_sub3_num in dn.
      refine (nd_impE dn _).
      refine (nd_impE (qd_fsubst_imp ψ hQ5 (sub3 (num x) v1 v0) (sub3 (num x) (num i) (num j)) _)
                (nd_ax h0)).
      intros [[[[] | []] | []] | []]; cbn [sub3].
      + exact (qd_refl hQ5 _).
      + exact (nd_ax h2).
      + exact (nd_ax (inlist_there _ h0)).
  Qed.

  (** * 3. The capture derived *)

  (** [φ'(x̄, ȳ, k̄)] gives [∀y'. φ(x̄, y') ↔ y' = ȳ]: against a second
      witness [φ'(x̄, y', k')], compare [y' + k'] with [y + k]. *)
  Lemma qd_rosser_capture (ψ : form pa_sig 3) (x y k : nat)
    (d : nd clas (qctx 0) (fsubst (rosser_body ψ) (sub3 (num x) (num y) (num k))))
    : nd clas (qctx 0) (ctq_capture (rosser ψ) x y).
  Proof.
    rewrite fsubst_rosser_body in d. unfold ctq_capture, fiff. apply nd_allI, nd_andI.
    - apply nd_impI. unfold rosser. cbn [fsubst]. refine (nd_exE (nd_ax h0) _).
      rewrite fsubst_lift_sub2, rename_num. cbn [rename v0 var0 fin_incl].
      change (tvar (fin_incl var0)) with (v1 (n := 0)). rewrite !fsubst_rosser_body.
      unfold fshift. rewrite fsubst_feq, subst_num. cbn [subst v0 var0 fin_incl].
      match goal with |- nd clas (?A :: ?G) _ =>
        assert (hQ2 : qin (A :: G))
          by exact (qin_cons A (qin_shift (qin_cons _ (qin_shift (qin_qctx 0)))));
        pose proof (nd_ax (inlist_here A G) : nd clas (A :: G) A) as hb
      end.
      pose proof (qd_closed hQ2 d) as dc.
      change (fclose (fand ?A ?B)) with (fand (n := 2) (fclose A) (fclose B)) in dc.
      rewrite fclose_sub3_num in dc. unfold fclose at 1 in dc.
      rewrite fsubst_rosser_tail, !subst_num in dc.
      change (tvar (fin_incl var0)) with (v1 (n := 0)).
      refine (nd_orE (qd_fle_total (y + k) hQ2 (tplus v1 v0)) _ _).
      + pose (hQ3 := qin_cons (fle (tplus v1 v0) (num (y + k))) hQ2).
        refine (nd_impE (nd_impE (qd_rosser_tail_inst ψ (ndw _ (nd_andE2 dc)) v1 v0) _)
                  (ndw _ (nd_andE1 hb))).
        exact (qd_fle_cong hQ3 (qd_refl hQ3 _) (qd_sym hQ3 (qd_num_plus hQ3 y k)) (nd_ax h0)).
      + pose (hQ3 := qin_cons (fle (num (y + k)) (tplus v1 v0)) hQ2).
        apply (qd_sym hQ3).
        refine (nd_impE (nd_impE (qd_rosser_tail_inst ψ (ndw _ (nd_andE2 hb)) (num y) (num k)) _)
                  (ndw _ (nd_andE1 dc))).
        exact (qd_fle_cong hQ3 (qd_sym hQ3 (qd_num_plus hQ3 y k)) (qd_refl hQ3 _) (nd_ax h0)).
    - apply nd_impI. pose (hQ1 := qin_cons (feq v0 (num y)) (qin_shift (qin_qctx 0))).
      assert (dE : nd clas (qctx 0) (fsubst (rosser ψ) (sub2 (num x) (num y)))).
      { unfold rosser. cbn [fsubst]. refine (nd_exI (num k) _). unfold finst.
        rewrite fsubst_lift_sub2, !rename_num, fsubst_fsubst.
        refine (transport (nd clas _) _ (transport (nd clas _) (fsubst_rosser_body ψ _ _ _)^ d)).
        apply (ap (fsubst (rosser_body ψ))), path_forall.
        intros [[[[] | []] | []] | []]; cbn [sub3 subst v0 var0 inst_sub];
          try reflexivity; exact (subst_num _ _)^. }
      pose proof (qd_closed hQ1 dE) as dc. rewrite fclose_sub2_num in dc.
      refine (nd_impE (qd_fsubst_imp (rosser ψ) hQ1 (sub2 (num x) (num y)) (sub2 (num x) v0) _) dc).
      intros [[[] | []] | []]; cbn [sub2].
      + exact (qd_refl hQ1 _).
      + exact (qd_sym hQ1 (nd_ax h0)).
  Qed.

  (** * 4. Rosser's refinement *)

  (** [∃k. ψ ∧ χ] gives [∃k. ψ]. *)
  Lemma nd_fex_andE1 {n : nat} {Γ : list (form pa_sig n)} {A B : form pa_sig (S n)}
    (h : nd clas Γ (fex (fand A B))) : nd clas Γ (fex A).
  Proof.
    refine (nd_exE h _). unfold fshift. cbn [fsubst]. refine (nd_exI v0 _). unfold finst.
    rewrite fsubst_fsubst. refine (transport (nd clas _) _ (nd_andE1 (nd_ax h0))).
    refine ((fsubst_var A)^ @ _). apply (ap (fsubst A)), path_forall. intros [i | []]; reflexivity.
  Qed.

  (** The weak representation, read at numerals: [ψ(x̄, ȳ, k̄)]. *)
  Lemma finst_sub2_num (ψ : form pa_sig 3) (x y k : nat)
    : finst (n := 0) (fsubst ψ (lift_sub 1 (sub2 (num x) (num y)))) (num k)
      = fsubst ψ (sub3 (num x) (num y) (num k)).
  Proof.
    unfold finst. rewrite fsubst_fsubst. apply (ap (fsubst ψ)), path_forall.
    intros [[[[] | []] | []] | []]; cbn [sub3 sub2 lift_sub subst inst_sub];
      try reflexivity; exact (subst_rename_inst _ _).
  Qed.

  (** Finitely many mere facts below a bound give merely all of them. *)
  Lemma merely_forall_leq (N : nat) (P : nat -> Type) (h : forall i, i <= N -> merely (P i))
    : merely (forall i, i <= N -> P i).
  Proof.
    refine (Trunc_functor (-1) _
              (hor_bounded_search (P := fun _ => Empty) N (fun i l => Trunc_functor (-1) inr (h i l)))).
    intros [[i [_ e]] | f]; [exact (Empty_rec e) | exact f].
  Qed.

  (** Rosser's refinement: a deterministic relation weakly represented
      by [∃k. ψ], [ψ] positive and [Δ₁], is captured by [rosser ψ]. *)
  Theorem rosser_captures (ψ : form pa_sig 3) (hp : fpositive ψ) (hd : delta1 ψ)
    (R : nat -> nat -> Type) (hdet : forall x y y', R x y -> R x y' -> y = y')
    (hw : forall x y, R x y <-> tprv robinson (fsubst (fex ψ) (sub2 (num x) (num y))))
    (x y : nat)
    : R x y <-> tprv robinson (ctq_capture (rosser ψ) x y).
  Proof.
    pose (ρ := fun i : Fin 0 => Empty_rec (T := nat) i). split.
    - intro r. pose proof (fst (hw x y) r) as t.
      pose proof (sigma1_sound_positive _ (fpositive_fsubst (fex ψ) _ hp) t ρ) as s.
      cbn [fsubst] in s. pose proof (nsat_fexs 1 _ ρ s) as hk. clear s t. strip_truncations.
      destruct hk as [w hk]. pose (k := w (inr tt)).
      assert (sk : nsat (fsubst ψ (sub3 (num x) (num y) (num k))) ρ).
      { apply (snd (nsat_fsubst ψ _ ρ)).
        refine (transport (nsat ψ) _ (fst (nsat_fsubst ψ _ _) hk)). apply path_forall.
        intros [[[[] | []] | []] | []]; cbn [sub3 sub2 lift_sub];
          rewrite ?rename_num, !teval_num; reflexivity. }
      pose proof (sigma1_complete_positive 0 (fsubst ψ (sub3 (num x) (num y) (num k)))
                    (delta1_fsubst _ _ hd) (fpositive_fsubst _ _ hp) ρ sk) as tk.
      assert (hn : forall i j, i <= y + k -> j <= y + k ->
                merely (i <> y -> nd clas (qctx 0) (fneg (fsubst ψ (sub3 (num x) (num i) (num j)))))).
      { intros i j _ _. pose proof (hd (sub3 (num x) (num i) (num j))) as c. strip_truncations.
        destruct c as [a | a].
        - apply tr. intro ne. apply Empty_rec, ne. refine (hdet x i y _ r). apply (snd (hw x i)).
          exact (tprv_exI robinson (num j) (transport (tprv robinson) (finst_sub2_num ψ x i j)^ a)).
        - pose proof (nd_of_tprv a) as b. strip_truncations. exact (tr (fun _ => b)). }
      assert (hall : merely (forall i, i <= y + k -> forall j, j <= y + k ->
                i <> y -> nd clas (qctx 0) (fneg (fsubst ψ (sub3 (num x) (num i) (num j)))))).
      { apply merely_forall_leq. intros i li. apply merely_forall_leq. intros j lj.
        exact (hn i j li lj). }
      pose proof (nd_of_tprv tk) as dk. strip_truncations.
      apply tprv_of_nd, (qd_rosser_capture ψ x y k). rewrite fsubst_rosser_body.
      refine (nd_andI dk (qd_rosser_tail_num ψ x y k (qin_qctx 0) _)).
      intros i j li lj. exact (hall i li j lj).
    - intro c. apply (snd (hw x y)).
      pose proof (nd_of_tprv (tprv_capture_inst robinson (rosser ψ) x y y c)) as d.
      strip_truncations. apply tprv_of_nd. unfold fiff in d.
      exact (nd_fex_andE1 (nd_impE (nd_andE2 d) (qd_refl (qin_qctx 0) _))).
  Qed.

End Rosser.
