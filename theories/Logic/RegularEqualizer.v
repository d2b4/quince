(** Equalisers in R(T). For [{γ}, {γ'} : {x̄ | p} ⇉ {ȳ | q}] the
    equaliser is [{x̄ | ε(x̄)}] with [ε(x̄) ≡ ∃ȳ (γ(x̄, ȳ) ∧ γ'(x̄, ȳ))],
    the pullback formula of [γ] and [γ'] on the diagonal, and its
    inclusion is the graph of the variables, [ε(x̄) ∧ x̄ = x̄']. The
    equation holds by cancelling the single-valued [γ]; the mediating
    map of [h] is [h] itself, with its codomain changed to [ε] by the
    pullback's mediating derivation on the diagonal, from a derivation
    [h ; γ ⊢ h ; γ'] that, under Univalence, the equation of classes
    gives merely. Uniqueness is the right unit law.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Lemma 6.1 (iii)
    (p. 27): the object [E = {x̄ | ε(x̄)}] and the inclusion
    [{(x̄, x̄') | ε(x̄) ∧ x̄ = x̄'}] are his; he leaves the proof as
    Exercise E.10.

    Contents:
    1. The equaliser formula
    2. The inclusion, the equation and the mediating map
    3. The universal property
    4. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus,
    RegularDerived, RegularBlock, RegularFunctional, RegularCompose,
    RegularLaws, RegularSynCat, RegularTerminal, RegularProduct,
    RegularPullback; Categories Category, Equalizer; TypeTheory
    Binding, Substitution; Hierarchy FinSets, FinBlocks; HoTT Basics,
    Types, Truncations.Core, Colimits.Quotient, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category Equalizer.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularDerived RegularBlock
  RegularFunctional RegularCompose RegularLaws RegularSynCat RegularTerminal RegularProduct
  RegularPullback.

(** * 1. The equaliser formula *)

Section Formula.

  Context {Sg : FolSig} `{Funext} {m k : nat}.

  (** [∃ȳ (γ(x̄, ȳ) ∧ γ'(x̄, ȳ))]. *)
  Definition req_form (γ γ' : rform Sg (k + m)%nat) : rform Sg m := rexs k (rand γ γ').

  (** It is the pullback formula of [γ] and [γ'] at [x̄' := x̄]. *)
  Lemma req_form_diag (γ γ' : rform Sg (k + m)%nat)
    : rsubst (rpb_form γ γ') (fin_app m m tvar tvar) = req_form γ γ'.
  Proof.
    unfold rpb_form, rcomp, rconv. refine (rsubst_rexs k _ _ @ ap (rexs k) _).
    refine (ap011 rand (rsubst_rsubst_pw _ _ _ tvar _ @ rsubst_var γ)
              (rsubst3_pw γ' _ _ _ tvar _ @ rsubst_var γ')); blk_pw.
  Qed.

End Formula.

(** * 2. The inclusion, the equation and the mediating map *)

Section Derivations.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext} {m k : nat} {p : rform Sg m}
    {q : rform Sg k} {γ γ' : rform Sg (k + m)%nat}.

  Definition rd_req_dom (fγ : RFunctional T p q γ) : rderiv T (req_form γ γ') (rsubst p tvar)
    := transport (rderiv T _) (rsubst_var p)^
         (rd_exs_elim T k _ p (rd_cut _ _ _ (rd_and_fst T _ _)
            (rd_cut _ _ _ (rf_dom T _ _ _ fγ) (rd_and_fst T _ _)))).

  (** The equation, [ι ; γ ⊢ ι ; γ']: open both graphs, and cancel
      [γ(x̄, ȳ)] against [∃ȳ' (γ(x̄, ȳ') ∧ γ'(x̄, ȳ'))]. *)
  Definition rd_req_square (fγ : RFunctional T p q γ)
    : rderiv T (rcomp (rgraph (req_form γ γ') tvar) γ) (rcomp (rgraph (req_form γ γ') tvar) γ').
  Proof.
    refine (rd_cut _ _ _ (rd_graph_comp_elim T _ _ _) (rd_cut _ _ _ _ (rd_graph_comp_intro T _ _ _))).
    refine (rd_and_intro T _ _ _ (rd_and_fst T _ _) _).
    refine (transport (fun ψ => rderiv T (rand ψ _) _)
              ((rsubst_rsubst_pw _ _ _ (fin_app m m (ovar k m) (ovar k m)) _)^
               @ ap (fun ψ => rsubst ψ (ovar k m)) (req_form_diag γ γ'))
              (transport (rderiv T _) _ (rd_rcomp_cancel T (rf_single T _ _ _ fγ) (rconv γ')
                 (ovar k m) (bvar k m) (ovar k m)))).
    - blk_pw.
    - unfold rconv; apply rsubst_rsubst_pw; blk_pw.
  Defined. (* data: a derivation, which the equation in R(T) uses *)

  (** [h(w̄, x̄) ⊢ ε(x̄)], given [h ; γ ⊢ h ; γ']: the pullback's
      mediating derivation for [h] and [h], on the diagonal. *)
  Definition rd_req_mediate {l : nat} {s : rform Sg l} {χ : rform Sg (m + l)%nat}
    (fγ : RFunctional T p q γ) (fχ : RFunctional T s p χ) (e : rderiv T (rcomp χ γ) (rcomp χ γ'))
    : rderiv T χ (rsubst (req_form γ γ') (bvar m l)).
  Proof.
    pose (σ := fin_app (m + m) l (fin_app m m (bvar (Sg := Sg) m l) (bvar m l)) (ovar m l)).
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ (rd_refl χ) (rd_refl χ)) _).
    refine (transport (fun ψ => rderiv T ψ _) (rpair_at χ χ _ _ @ ap011 rand _ _)
              (transport (rderiv T _) _ (rd_subst _ _ σ (rd_pb_mediate T fγ fχ fχ e)))).
    - refine (rsubst_ext _ _ _ _ @ rsubst_var χ); subst σ; blk_pw.
    - refine (rsubst_ext _ _ _ _ @ rsubst_var χ); subst σ; blk_pw.
    - refine (rsubst_rsubst_pw _ _ _ (fin_app m m (bvar m l) (bvar m l)) _
              @ (rsubst_rsubst_pw _ _ _ _ _)^ @ ap (fun ψ => rsubst ψ (bvar m l)) (req_form_diag γ γ')).
      + subst σ; blk_pw.
      + blk_pw.
  Defined. (* data: a derivation, which the mediating map uses *)

End Derivations.

(** * 3. The universal property *)

Section Equaliser.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext} {a b : rt_ob (Sg := Sg)} (f g : rfun T a b).

  (** [{x̄ | ∃ȳ (γ(x̄, ȳ) ∧ γ'(x̄, ȳ))}], over representatives. *)
  Definition rt_eqz : rt_ob := (a.1; req_form f.1 g.1).

  Definition rfun_eqz_incl : rfun T rt_eqz a
    := (rgraph (req_form f.1 g.1) tvar; rgraph_functional T (rd_req_dom T f.2)).

  Definition rt_eqz_incl : rt_hom T rt_eqz a := class_of _ rfun_eqz_incl.

  Lemma rt_eqz_square : rt_comp T rt_eqz_incl (class_of _ f) = rt_comp T rt_eqz_incl (class_of _ g).
  Proof.
    exact (rt_eq_of_deriv T (rfun_comp T rfun_eqz_incl f) (rfun_comp T rfun_eqz_incl g)
             (rd_req_square T f.2)).
  Qed.

  (** [h] itself, into [ε], given [h ; γ ⊢ h ; γ']. *)
  Definition rfun_eqz_med {d : rt_ob} (h : rfun T d a) (e : rderiv T (rcomp h.1 f.1) (rcomp h.1 g.1))
    : rfun T d rt_eqz
    := (h.1; rf_cod_change T h.2 (rd_req_mediate T f.2 h.2 e)).

  (** The inclusion is the graph of the variables, so the triangle and
      uniqueness are the right unit law, one way and the other. *)
  Lemma rt_eqz_med_incl {d : rt_ob} (h : rfun T d a) (e : rderiv T (rcomp h.1 f.1) (rcomp h.1 g.1))
    : rt_comp T (class_of _ (rfun_eqz_med h e)) rt_eqz_incl = class_of _ h.
  Proof.
    exact (rt_eq_of_deriv T (rfun_comp T (rfun_eqz_med h e) rfun_eqz_incl) h
             (rd_rcomp_id_r T)).
  Qed.

  Lemma rt_eqz_med_unique `{Univalence} {d : rt_ob} (h : rfun T d a)
    (e : rderiv T (rcomp h.1 f.1) (rcomp h.1 g.1)) (k : rt_hom T d rt_eqz)
    (e1 : rt_comp T k rt_eqz_incl = class_of _ h)
    : class_of _ (rfun_eqz_med h e) = k.
  Proof.
    revert k e1. srapply Quotient_ind_hprop. intros k e1.
    pose proof (rt_class_path_deriv T (rfun_comp T k rfun_eqz_incl) h e1) as d1.
    strip_truncations.
    exact (rt_eq_of_deriv T k (rfun_eqz_med h e) (rd_cut _ _ _ (rd_rcomp_id_r_inv T k.2) d1))^.
  Qed.

  (** Butz's Lemma 6.1 (iii). *)
  Theorem isequalizer_rt_eqz `{Univalence}
    : @IsEqualizer (rt_cat T) a b rt_eqz (class_of _ f) (class_of _ g) rt_eqz_incl.
  Proof.
    refine (rt_eqz_square, _).
    intros d. srapply Quotient_ind_hprop. intros h E.
    pose proof (rt_class_path_deriv T (rfun_comp T h f) (rfun_comp T h g) E) as e.
    strip_truncations.
    refine (Build_Contr _ (class_of _ (rfun_eqz_med h e); rt_eqz_med_incl h e) _).
    intros [k e1]. apply path_sigma_hprop. exact (rt_eqz_med_unique h e k e1).
  Qed.

End Equaliser.

(** Every parallel pair of R(T) has an equaliser, merely. *)
Theorem rt_has_equalizers {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {a b : rt_ob (Sg := Sg)}
  (F G : rt_hom T a b)
  : merely {E : rt_ob & {e : rt_hom T E a & @IsEqualizer (rt_cat T) a b E F G e}}.
Proof.
  revert F. srapply Quotient_ind_hprop. intro f.
  revert G. srapply Quotient_ind_hprop. intro g.
  exact (tr (rt_eqz T f g; rt_eqz_incl T f g; isequalizer_rt_eqz T f g)).
Qed.

(** * 4. Examples *)

(** The equaliser of a formula with itself in one variable each side. *)
Example req_form_one {Sg : FolSig} (γ : rform Sg (1 + 1)%nat) : req_form γ γ = rexs 1 (rand γ γ)
  := idpath.

(** The inclusion is the identity's formula on [ε]. *)
Example rfun_eqz_incl_rid `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b : rt_ob (Sg := Sg)}
  (f g : rfun T a b)
  : (rfun_eqz_incl T f g).1 = rid_form (req_form f.1 g.1) := idpath.

Example rt_eqz_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b : rt_ob (Sg := Sg)}
  (f g : rfun T a b)
  : (rt_eqz T f g, rt_eqz_incl T f g) = ((a.1; rexs b.1 (rand f.1 g.1)), class_of _ (rfun_eqz_incl T f g))
  := idpath.

(** The mediating map has the formula of [h]. *)
Example rfun_eqz_med_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b d : rt_ob (Sg := Sg)}
  (f g : rfun T a b) (h : rfun T d a) (e : rderiv T (rcomp h.1 f.1) (rcomp h.1 g.1))
  : ((rfun_eqz_med T f g h e).1, rf_total T _ _ _ (rfun_eqz_med T f g h e).2)
    = (h.1, rf_total T _ _ _ h.2)
  := idpath.

Example rd_req_type `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b d : rt_ob (Sg := Sg)}
  (f g : rfun T a b) (h : rfun T d a) (e : rderiv T (rcomp h.1 f.1) (rcomp h.1 g.1))
  : rderiv T (req_form f.1 g.1) (rsubst a.2 tvar)
    * rderiv T (rfun_comp T (rfun_eqz_incl T f g) f).1 (rfun_comp T (rfun_eqz_incl T f g) g).1
    * rderiv T h.1 (rsubst (req_form f.1 g.1) (bvar a.1 d.1))
  := (rd_req_dom T f.2, rd_req_square T f.2, rd_req_mediate T f.2 h.2 e).
