(** Binary products in R(T). A tuple of terms [t̄(z̄)] with
    [r(z̄) ⊢ p(t̄(z̄))] has the functional graph [r(z̄) ∧ t̄(z̄) = x̄'];
    the identity is the graph of the variables. The product of
    [{x̄ | p}] and [{ȳ | q}] is [{(x̄, ȳ) | p ∧ q}], with the graphs of
    [x̄] and [ȳ] as projections, and the pairing of [φ(z̄, x̄)] and
    [γ(z̄, ȳ)] is [φ(z̄, x̄) ∧ γ(z̄, ȳ)]. Both triangles hold by
    replacement in one direction, and so as equations by
    [rt_eq_of_deriv]. Uniqueness is the equation
    [h = ⟨h ; π₁, h ; π₂⟩], which introduction at [w̄] proves one way.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Lemma 6.1 (ii) and
    its proof (pp. 27-28): the product object, the projection
    [π₁(x̄, ȳ, x̄') ≡ p(x̄) ∧ q(ȳ) ∧ x̄ = x̄'] and the pairing
    [μ(z̄, x̄, ȳ) ≡ φ(z̄, x̄) ∧ γ(z̄, ȳ)] are his. He proves uniqueness
    from the two triangles, read as provable equivalences; here a
    triangle is an equation of classes, which need not give a
    derivation back, so uniqueness goes through [h = ⟨h ; π₁, h ; π₂⟩]
    and the pairing on classes instead. The block of [ȳ] is innermost.

    Contents:
    1. The graph of a tuple of terms
    2. The product object, its projections and the pairing
    3. The universal property
    4. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus,
    RegularDerived, RegularBlock, RegularFunctional, RegularCompose,
    RegularLaws, RegularSynCat, RegularTerminal; Categories Category,
    BinProduct; TypeTheory Binding, Substitution; Hierarchy FinSets,
    FinBlocks; HoTT Basics, Types, Colimits.Quotient, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category BinProduct.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularDerived RegularBlock
  RegularFunctional RegularCompose RegularLaws RegularSynCat RegularTerminal.

(** * 1. The graph of a tuple of terms *)

Section Graph.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.

  (** [r(z̄) ∧ t̄(z̄) = x̄'], in scope [m + n]. *)
  Definition rgraph {n m : nat} (r : rform Sg n) (t : Fin m -> term Sg n) : rform Sg (m + n)%nat
    := rand (rwk m r) (reqs (fun i => subst (t i) (ovar m n)) (bvar m n)).

  (** The graph at [x̄' := S̄], [z̄ := W̄]. *)
  Lemma rgraph_at {n m N : nat} (r : rform Sg n) (t : Fin m -> term Sg n)
    (S : Fin m -> term Sg N) (W : Fin n -> term Sg N)
    : rsubst (rgraph r t) (fin_app m n S W)
      = rand (rsubst r W) (reqs (fun i => subst (t i) W) S).
  Proof.
    refine (ap011 rand (rwk_join m r S W) (rsubst_reqs_pw _ _ _ _ _ _ _)); intro i.
    - refine (subst_subst _ _ _ @ subst_ext _ _ _ _). intro x. exact (fin_app_r m n S W x).
    - exact (fin_app_l m n S W i).
  Qed.

  Context {n m : nat} {r : rform Sg n} {p : rform Sg m} {t : Fin m -> term Sg n}.

  Definition rgraph_functional (d : rderiv T r (rsubst p t)) : RFunctional T r p (rgraph r t).
  Proof.
    constructor.
    - refine (rd_and_intro T _ _ _ (rd_and_fst T _ _) _).
      refine (rd_cut _ _ _ (rd_and_intro T _ _ _ (rd_and_snd T _ _)
                              (rd_cut _ _ _ (rd_and_fst T _ _) (rd_subst _ _ (ovar m n) d))) _).
      exact (transport (fun φ => rderiv T (rand _ φ) _) (rsubst_rsubst p t (ovar m n))^
               (rd_replace T p _ _)).
    - refine (rd_cut _ _ _ _ (rd_exs_intro T m (rgraph r t) t)).
      refine (transport (rderiv T r) (rgraph_at r t t tvar)^ _).
      refine (transport (fun φ => rderiv T r (rand _ (reqs φ t)))
                (path_forall _ _ (fun i => subst_var (t i)))^ _).
      exact (rd_and_intro T _ _ _ (transport (rderiv T r) (rsubst_var r)^ (rd_refl r))
               (rd_reqs_refl T t)).
    - refine (transport (fun φ => rderiv T φ _) (ap011 rand (rgraph_at r t _ _) (rgraph_at r t _ _))^ _).
      exact (rd_rconj_intro T _ (fun i => rd_trans T
               (rd_sym T (rd_cut _ _ _ (rd_and_fst T _ _) (rd_cut _ _ _ (rd_and_snd T _ _)
                  (rd_rconj_proj T _ i))))
               (rd_cut _ _ _ (rd_and_snd T _ _) (rd_cut _ _ _ (rd_and_snd T _ _)
                  (rd_rconj_proj T _ i))))).
  Defined. (* data: the three derivations, which composition uses *)

End Graph.

(** * 2. The product object, its projections and the pairing *)

Section Pairing.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.

  (** [p(x̄) ∧ q(ȳ)], in scope [k + m]. *)
  Definition rprod_form {m k : nat} (p : rform Sg m) (q : rform Sg k) : rform Sg (k + m)%nat
    := rand (rwk k p) (rsubst q (bvar k m)).

  (** In scope [(k + m) + l], the targets [ȳ] and [x̄] of the pairing. *)
  Definition pw_y (k m l : nat) (j : Fin k) : term Sg ((k + m) + l)%nat := bvar (k + m) l (fin_l k m j).

  Definition pw_x (k m l : nat) (i : Fin m) : term Sg ((k + m) + l)%nat := bvar (k + m) l (fin_r k m i).

  (** [φ(z̄, x̄) ∧ γ(z̄, ȳ)]. *)
  Definition rpair {l m k : nat} (φ : rform Sg (m + l)%nat) (γ : rform Sg (k + l)%nat)
    : rform Sg ((k + m) + l)%nat
    := rand (rsubst φ (fin_app m l (pw_x k m l) (ovar (k + m) l)))
         (rsubst γ (fin_app k l (pw_y k m l) (ovar (k + m) l))).

  Definition rd_rpair_mono {l m k : nat} {φ φ' : rform Sg (m + l)%nat} {γ γ' : rform Sg (k + l)%nat}
    (d : rderiv T φ φ') (e : rderiv T γ γ') : rderiv T (rpair φ γ) (rpair φ' γ')
    := rd_and_mono T (rd_subst _ _ _ d) (rd_subst _ _ _ e).

  Lemma rpair_at {l m k N : nat} (φ : rform Sg (m + l)%nat) (γ : rform Sg (k + l)%nat)
    (W : Fin (k + m) -> term Sg N) (Z : Fin l -> term Sg N)
    : rsubst (rpair φ γ) (fin_app (k + m) l W Z)
      = rand (rsubst φ (fin_app m l (fun i => W (fin_r k m i)) Z))
          (rsubst γ (fin_app k l (fun j => W (fin_l k m j)) Z)).
  Proof. refine (ap011 rand _ _); apply rsubst_rsubst_pw; unfold pw_x, pw_y; blk_pw. Qed.

  Lemma rprod_at_bvar {l m k : nat} (p : rform Sg m) (q : rform Sg k)
    : rsubst (rprod_form p q) (bvar (k + m) l) = rand (rsubst p (pw_x k m l)) (rsubst q (pw_y k m l)).
  Proof. refine (ap011 rand _ _); apply rsubst_rsubst_pw; intro; reflexivity. Qed.

  Lemma rpair_dom_at {l m N : nat} (p : rform Sg m) (X : Fin m -> term Sg N) (Z : Fin l -> term Sg N)
    : rsubst (rsubst p (bvar m l)) (fin_app m l X Z) = rsubst p X.
  Proof. apply rsubst_rsubst_pw. intro. exact (fin_app_l m l X Z _). Qed.

  Lemma rpair_rwk_rexs {l m k : nat} (γ : rform Sg (k + l)%nat)
    : rwk m (rexs k γ) = rexs k (rsubst γ (fin_app k l (blk1 k m l) (blk3 k m l))).
  Proof. refine (rsubst_rexs k γ _ @ ap (rexs k) (rsubst_ext _ _ _ _)). blk_pw. Qed.

  Lemma rwk_rwk_blk3 {l m k : nat} (φ : rform Sg l)
    : rwk k (rwk m φ) = rsubst φ (blk3 k m l).
  Proof. exact (rsubst_rsubst_pw φ _ _ _ (fun _ => idpath)). Qed.

  Lemma rpair_total_at {l m k : nat} (φ : rform Sg (m + l)%nat) (γ : rform Sg (k + l)%nat)
    : rsubst (rpair φ γ) (fin_app (k + m) l (fin_app k m (blk1 k m l) (blk2 k m l)) (blk3 k m l))
      = rand (rwk k φ) (rsubst γ (fin_app k l (blk1 k m l) (blk3 k m l))).
  Proof. refine (ap011 rand _ _); apply rsubst_rsubst_pw; unfold pw_x, pw_y; blk_pw. Qed.

  Context {l m k : nat} {r : rform Sg l} {p : rform Sg m} {q : rform Sg k}
    {φ : rform Sg (m + l)%nat} {γ : rform Sg (k + l)%nat}.

  Definition rpair_functional (fφ : RFunctional T r p φ) (fγ : RFunctional T r q γ)
    : RFunctional T r (rprod_form p q) (rpair φ γ).
  Proof.
    constructor.
    - refine (rd_and_intro T _ _ _ _ _).
      + refine (rd_cut _ _ _ (rd_and_fst T _ _) _).
        exact (transport (rderiv T _) (rwk_join m r _ _)
                 (rd_cut _ _ _ (rd_subst _ _ _ (rf_dom T _ _ _ fφ)) (rd_and_fst T _ _))).
      + refine (transport (rderiv T _) (rprod_at_bvar p q)^ (rd_and_mono T _ _)).
        * exact (transport (rderiv T _) (rpair_dom_at p _ _)
                   (rd_cut _ _ _ (rd_subst _ _ _ (rf_dom T _ _ _ fφ)) (rd_and_snd T _ _))).
        * exact (transport (rderiv T _) (rpair_dom_at q _ _)
                   (rd_cut _ _ _ (rd_subst _ _ _ (rf_dom T _ _ _ fγ)) (rd_and_snd T _ _))).
    - refine (rd_cut _ _ _ (rd_and_intro T _ _ _ (rf_total T _ _ _ fφ) (rf_total T _ _ _ fγ)) _).
      refine (rd_cut _ _ _ (rd_exs_frob T m φ _) (rd_exs_elim T m _ _ _)).
      refine (transport (fun ψ => rderiv T (rand φ ψ) _) (rpair_rwk_rexs γ)^ _).
      refine (rd_cut _ _ _ (rd_and_comm T _ _) (rd_cut _ _ _ (rd_exs_frob T k _ φ)
                (rd_exs_elim T k _ _ _))).
      refine (transport (rderiv T _) (rwk_rwk_blk3 _)^ _).
      refine (rd_cut _ _ _ _ (rd_exs_intro_at T (k + m) (rpair φ γ) _ (blk3 k m l))).
      exact (transport (rderiv T _) (rpair_total_at φ γ)^ (rd_and_comm T _ _)).
    - refine (transport (fun ψ => rderiv T ψ _) (ap011 rand (rpair_at φ γ _ _) (rpair_at φ γ _ _))^ _).
      refine (transport (rderiv T _) (ap011 reqs (path_forall _ _ (fin_app_eta k m _))
                                         (path_forall _ _ (fin_app_eta k m _))) _).
      exact (rd_reqs_app T
               (rd_cut _ _ _ (rd_and_mono T (rd_and_snd T _ _) (rd_and_snd T _ _))
                  (rd_single_at T (rf_single T _ _ _ fγ) _ _ _))
               (rd_cut _ _ _ (rd_and_mono T (rd_and_fst T _ _) (rd_and_fst T _ _))
                  (rd_single_at T (rf_single T _ _ _ fφ) _ _ _))).
  Defined. (* data: the three derivations, which composition uses *)

End Pairing.

(** * 3. The universal property *)

Section Triangles.

  (** Over any object formula [P(x̄, ȳ)], not only [p ∧ q]: pullbacks
      use them too. *)
  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext} {l m k : nat} {P : rform Sg (k + m)%nat}.

  (** [∃x̄ȳ (φ(z̄, x̄) ∧ γ(z̄, ȳ) ∧ P(x̄, ȳ) ∧ x̄ = x̄') ⊢ φ(z̄, x̄')],
      by replacement. *)
  Definition rd_pair_pr1 (φ : rform Sg (m + l)%nat) (γ : rform Sg (k + l)%nat)
    : rderiv T (rcomp (rpair φ γ) (rgraph (P) (ovar k m))) φ.
  Proof.
    refine (rd_exs_elim T (k + m) _ φ (transport (rderiv T _) (rwk_blk φ)^ _)).
    refine (transport (fun ψ => rderiv T ψ _) (ap011 rand (rpair_at φ γ _ _) (rgraph_at _ _ _ _))^ _).
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ _ (rd_cut _ _ _ (rd_and_fst T _ _) (rd_and_fst T _ _)))
              (rd_replace T φ _ _)).
    exact (rd_reqs_app T (rd_cut _ _ _ (rd_and_snd T _ _) (rd_and_snd T _ _)) (rd_reqs_refl T _)).
  Defined. (* data: a derivation, which the triangle in R(T) uses *)

  Definition rd_pair_pr2 (φ : rform Sg (m + l)%nat) (γ : rform Sg (k + l)%nat)
    : rderiv T (rcomp (rpair φ γ) (rgraph (P) (bvar k m))) γ.
  Proof.
    refine (rd_exs_elim T (k + m) _ γ (transport (rderiv T _) (rwk_blk γ)^ _)).
    refine (transport (fun ψ => rderiv T ψ _) (ap011 rand (rpair_at φ γ _ _) (rgraph_at _ _ _ _))^ _).
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ _ (rd_cut _ _ _ (rd_and_fst T _ _) (rd_and_snd T _ _)))
              (rd_replace T γ _ _)).
    exact (rd_reqs_app T (rd_cut _ _ _ (rd_and_snd T _ _) (rd_and_snd T _ _)) (rd_reqs_refl T _)).
  Defined. (* data: a derivation, which the triangle in R(T) uses *)

  (** [h ; G], opened at the witness [w̄], the variables of [h]. *)
  Lemma rpair_eta_at {c : nat} (h : rform Sg ((k + m) + l)%nat) (G : rform Sg (c + (k + m))%nat)
    (X : Fin c -> term Sg ((k + m) + l)%nat)
    : rsubst (rand (rsubst h (fin_app (k + m) l (blk1 (k + m) c l) (blk3 (k + m) c l)))
                (rsubst G (fin_app c (k + m) (blk2 (k + m) c l) (blk1 (k + m) c l))))
        (fin_app (k + m) (c + l) (bvar (k + m) l) (fin_app c l X (ovar (k + m) l)))
      = rand h (rsubst G (fin_app c (k + m) X (bvar (k + m) l))).
  Proof.
    refine (ap011 rand (blk_inst1 h _ _ _ @ rsubst_join_var (k + m) h) _).
    apply rsubst_rsubst_pw. blk_pw.
  Qed.

  Context {r : rform Sg l} {h : rform Sg ((k + m) + l)%nat}
    (fh : RFunctional T r (P) h).

  (** [h(z̄, w̄) ⊢ (h ; G)(z̄, t̄(w̄))] for the graph [G] of [t̄]. *)
  Definition rd_pair_eta_part {c : nat} (t : Fin c -> term Sg (k + m)%nat)
    : rderiv T h (rsubst (rcomp h (rgraph (P) t))
                    (fin_app c l (fun i => subst (t i) (bvar (k + m) l)) (ovar (k + m) l))).
  Proof.
    refine (rd_cut _ _ _ _ (rd_exs_intro_at T (k + m) _ (bvar (k + m) l) _)).
    refine (transport (rderiv T h) (rpair_eta_at h _ _ @ ap (rand h) (rgraph_at _ _ _ _))^ _).
    exact (rd_and_intro T _ _ _ (rd_refl h) (rd_and_intro T _ _ _
             (rd_cut _ _ _ (rf_dom T _ _ _ fh) (rd_and_snd T _ _)) (rd_reqs_refl T _))).
  Defined. (* data: a derivation, which uniqueness uses *)

  (** [h ⊢ ⟨h ; π₁, h ; π₂⟩]. *)
  Definition rd_pair_eta
    : rderiv T h (rpair (rcomp h (rgraph (P) (ovar k m)))
                    (rcomp h (rgraph (P) (bvar k m))))
    := rd_and_intro T _ _ _ (rd_pair_eta_part (ovar k m)) (rd_pair_eta_part (bvar k m)).

End Triangles.

Section Product.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.

  (** [{(x̄, ȳ) | p ∧ q}]. *)
  Definition rt_prod (a b : rt_ob (Sg := Sg)) : rt_ob := ((b.1 + a.1)%nat; rprod_form a.2 b.2).

  Definition rfun_pr1 (a b : rt_ob) : rfun T (rt_prod a b) a
    := (rgraph (rprod_form a.2 b.2) (ovar b.1 a.1); rgraph_functional T (rd_and_fst T _ _)).

  Definition rfun_pr2 (a b : rt_ob) : rfun T (rt_prod a b) b
    := (rgraph (rprod_form a.2 b.2) (bvar b.1 a.1); rgraph_functional T (rd_and_snd T _ _)).

  Definition rfun_pair {a b c : rt_ob} (f : rfun T c a) (g : rfun T c b) : rfun T c (rt_prod a b)
    := (rpair f.1 g.1; rpair_functional T f.2 g.2).

  Definition rt_pr1 (a b : rt_ob) : rt_hom T (rt_prod a b) a := class_of _ (rfun_pr1 a b).

  Definition rt_pr2 (a b : rt_ob) : rt_hom T (rt_prod a b) b := class_of _ (rfun_pr2 a b).

  (** The pairing on classes. *)
  Definition rt_pair {a b c : rt_ob} (f : rt_hom T c a) (g : rt_hom T c b) : rt_hom T c (rt_prod a b).
  Proof.
    revert f. srefine (Quotient_rec _ _ (fun f => _) _).
    - exact (Quotient_rec _ _ (fun g => class_of _ (rfun_pair f g))
               (fun g g' e => rt_eq_of_deriv T (rfun_pair f g) (rfun_pair f g')
                                (rd_rpair_mono T (rd_refl _) (fst e))) g).
    - intros f f' e. revert g. srapply Quotient_ind_hprop. intro g.
      exact (rt_eq_of_deriv T (rfun_pair f g) (rfun_pair f' g) (rd_rpair_mono T (fst e) (rd_refl _))).
  Defined. (* computes: [rt_pair_class] *)

  Lemma rt_pair_pr1 {a b c : rt_ob} (f : rt_hom T c a) (g : rt_hom T c b)
    : rt_comp T (rt_pair f g) (rt_pr1 a b) = f.
  Proof.
    revert f. srapply Quotient_ind_hprop. intro f.
    revert g. srapply Quotient_ind_hprop. intro g.
    exact (rt_eq_of_deriv T (rfun_comp T (rfun_pair f g) (rfun_pr1 a b)) f (rd_pair_pr1 T _ _)).
  Qed.

  Lemma rt_pair_pr2 {a b c : rt_ob} (f : rt_hom T c a) (g : rt_hom T c b)
    : rt_comp T (rt_pair f g) (rt_pr2 a b) = g.
  Proof.
    revert f. srapply Quotient_ind_hprop. intro f.
    revert g. srapply Quotient_ind_hprop. intro g.
    exact (rt_eq_of_deriv T (rfun_comp T (rfun_pair f g) (rfun_pr2 a b)) g (rd_pair_pr2 T _ _)).
  Qed.

  Lemma rt_pair_eta {a b c : rt_ob} (h : rt_hom T c (rt_prod a b))
    : rt_pair (rt_comp T h (rt_pr1 a b)) (rt_comp T h (rt_pr2 a b)) = h.
  Proof.
    revert h. srapply Quotient_ind_hprop. intro h.
    exact (rt_eq_of_deriv T h (rfun_pair (rfun_comp T h (rfun_pr1 a b)) (rfun_comp T h (rfun_pr2 a b)))
             (rd_pair_eta T h.2))^.
  Qed.

  (** Butz's Lemma 6.1 (ii). *)
  Definition isbinproduct_rt_prod (a b : rt_ob)
    : @IsBinProduct (rt_cat T) a b (rt_prod a b) (rt_pr1 a b) (rt_pr2 a b).
  Proof.
    intros c f g.
    refine (Build_Contr _ (rt_pair f g; (rt_pair_pr1 f g, rt_pair_pr2 f g)) _).
    intros [h [e1 e2]]. apply path_sigma_hprop.
    exact ((ap011 rt_pair e1 e2)^ @ rt_pair_eta h).
  Defined. (* data: the pairing, which pullbacks use *)

  Definition rt_binproduct (a b : rt_ob) : @BinProduct (rt_cat T) a b
    := Build_BinProduct (rt_cat T) a b (rt_prod a b) (rt_pr1 a b) (rt_pr2 a b) (isbinproduct_rt_prod a b).

End Product.

(** * 4. Examples *)

(** The identity is the graph of the variables. *)
Example rgraph_tvar {Sg : FolSig} {m : nat} (p : rform Sg m) : rgraph p tvar = rid_form p := idpath.

Example rgraph_functional_total `{Funext} {Sg : FolSig} (T : RegTheory Sg) {n m : nat}
  {r : rform Sg n} {p : rform Sg m} {t : Fin m -> term Sg n} (d : rderiv T r (rsubst p t))
  : RFunctional T r p (rgraph r t) * rderiv T r (rexs m (rgraph r t))
  := (rgraph_functional T d, rf_total T _ _ _ (rgraph_functional T d)).

(** The product of two one-variable formulas: [ȳ] is variable 0. *)
Example rprod_form_one {Sg : FolSig} (p q : rform Sg 1)
  : rprod_form p q = rand (rwk 1 p) (rsubst q (bvar 1 1)) := idpath.

Example pw_one {Sg : FolSig}
  : (pw_y (Sg := Sg) 1 1 0 (inr tt), pw_x (Sg := Sg) 1 1 0 (inr tt))
    = (tvar (fin_l 2 0 (inr tt)), tvar (fin_l 2 0 (inl (inr tt))))
  := idpath.

Example rpair_unfold {Sg : FolSig} {l m k : nat} (φ : rform Sg (m + l)%nat) (γ : rform Sg (k + l)%nat)
  : rpair φ γ = rand (rsubst φ (fin_app m l (pw_x k m l) (ovar (k + m) l)))
                  (rsubst γ (fin_app k l (pw_y k m l) (ovar (k + m) l)))
  := idpath.

Example rd_rpair_mono_refl `{Funext} {Sg : FolSig} (T : RegTheory Sg) {l m k : nat}
  (φ : rform Sg (m + l)%nat) (γ : rform Sg (k + l)%nat)
  : rd_rpair_mono T (rd_refl φ) (rd_refl γ) = rd_and_mono T (rd_subst _ _ _ (rd_refl φ)) (rd_subst _ _ _ (rd_refl γ))
  := idpath.

Example rpair_functional_dom `{Funext} {Sg : FolSig} (T : RegTheory Sg) {l m k : nat}
  {r : rform Sg l} {p : rform Sg m} {q : rform Sg k} {φ : rform Sg (m + l)%nat}
  {γ : rform Sg (k + l)%nat} (fφ : RFunctional T r p φ) (fγ : RFunctional T r q γ)
  : rderiv T (rpair φ γ) (rand (rwk (k + m) r) (rsubst (rprod_form p q) (bvar (k + m) l)))
  := rf_dom T _ _ _ (rpair_functional T fφ fγ).

Example rd_pair_eta_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) {l m k : nat}
  {p : rform Sg m} {q : rform Sg k} {r : rform Sg l} {h : rform Sg ((k + m) + l)%nat}
  (fh : RFunctional T r (rprod_form p q) h)
  : rd_pair_eta T fh = rd_and_intro T _ _ _ (rd_pair_eta_part T fh (ovar k m)) (rd_pair_eta_part T fh (bvar k m))
  := idpath.

(** The projections and the pairing on representatives. *)
Example rt_prod_unfold {Sg : FolSig} (a b : rt_ob (Sg := Sg))
  : rt_prod a b = ((b.1 + a.1)%nat; rand (rwk b.1 a.2) (rsubst b.2 (bvar b.1 a.1))) := idpath.

Example rfun_pr_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) (a b : rt_ob)
  : ((rfun_pr1 T a b).1, (rfun_pr2 T a b).1)
    = (rgraph (rprod_form a.2 b.2) (ovar b.1 a.1), rgraph (rprod_form a.2 b.2) (bvar b.1 a.1))
  := idpath.

Example rt_pr_class `{Funext} {Sg : FolSig} (T : RegTheory Sg) (a b : rt_ob)
  : (rt_pr1 T a b, rt_pr2 T a b) = (class_of _ (rfun_pr1 T a b), class_of _ (rfun_pr2 T a b))
  := idpath.

Example rt_pair_class `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b c : rt_ob}
  (f : rfun T c a) (g : rfun T c b)
  : rt_pair T (class_of _ f) (class_of _ g) = class_of _ (rfun_pair T f g)
  := idpath.

Example rfun_pair_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b c : rt_ob}
  (f : rfun T c a) (g : rfun T c b)
  : (rfun_pair T f g).1 = rpair f.1 g.1 := idpath.

(** The center of the universal property is the pairing. *)
Example isbinproduct_rt_prod_center `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b c : rt_ob}
  (f : rt_hom T c a) (g : rt_hom T c b)
  : (@center _ (isbinproduct_rt_prod T a b c f g)).1 = rt_pair T f g := idpath.

Example rt_binproduct_ob `{Funext} {Sg : FolSig} (T : RegTheory Sg) (a b : rt_ob)
  : bp_ob (rt_binproduct T a b) = rt_prod a b := idpath.
