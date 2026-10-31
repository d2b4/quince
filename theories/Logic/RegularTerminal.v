(** The terminal object of R(T), and equations between morphisms from
    one derivation. Two provably functional formulas [γ, γ'] from [p]
    to [q] with [γ ⊢ γ'] are provably equivalent: [γ'(x̄, ȳ)] gives
    [p(x̄)], so [∃ȳ' γ(x̄, ȳ')], hence [γ'(x̄, ȳ')], and
    single-valuedness of [γ'] gives [ȳ = ȳ'], so [γ(x̄, ȳ)] by
    replacement. In R(T) one derivation is then an equation of
    classes. The object [{· | ⊤}], the formula [⊤] in the empty
    context, is terminal: a morphism into it is a formula in the
    scope of its domain [p], and is provably equivalent to [p].

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Lemma 6.1 (i) and
    its proof (pp. 26-27), where the arrow into [{· | ⊤}] is "the one
    induced by the formula-in-context [(X̄∅, p(x̄))]" and uniqueness is
    argued both ways "by monotonicity of the deduction relation". The
    criterion [rd_rfun_converse] is the step Butz's proofs of Lemma
    6.1 repeat; here it is stated once.

    Contents:
    1. One derivation between functional formulas
    2. The terminal object
    3. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus,
    RegularDerived, RegularBlock, RegularFunctional, RegularCompose,
    RegularLaws, RegularSynCat; Categories Category, Terminal;
    TypeTheory Binding, Substitution; Hierarchy FinSets, FinBlocks;
    HoTT Basics, Types, Colimits.Quotient, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category Terminal.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularDerived RegularBlock
  RegularFunctional RegularCompose RegularLaws RegularSynCat.

(** * 1. One derivation between functional formulas *)

Section Converse.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.

  (** The witness block of [∃ȳ' γ(x̄, ȳ')] weakened under [ȳ]. *)
  Lemma rwk_rexs_blk {m k : nat} (γ : rform Sg (k + m)%nat)
    : rwk k (rexs k γ) = rexs k (rsubst γ (fin_app k m (blk1 k k m) (blk3 k k m))).
  Proof. refine (rsubst_rexs k γ _ @ ap (rexs k) (rsubst_ext _ _ _ _)). blk_pw. Qed.

  Context {m k : nat} {p : rform Sg m} {q : rform Sg k} {γ γ' : rform Sg (k + m)%nat}
    (fg : RFunctional T p q γ) (fg' : RFunctional T p q γ').

  (** [γ ⊢ γ'] gives [γ' ⊢ γ]. *)
  Definition rd_rfun_converse (d : rderiv T γ γ') : rderiv T γ' γ.
  Proof.
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ (rd_cut _ _ _ (rd_cut _ _ _ (rf_dom T _ _ _ fg')
              (rd_and_fst T _ _)) (rd_subst _ _ (ovar k m) (rf_total T _ _ _ fg))) (rd_refl _)) _).
    refine (transport (fun φ => rderiv T (rand φ γ') γ) (rwk_rexs_blk γ)^ _).
    refine (rd_cut _ _ _ (rd_exs_frob T k _ γ') (rd_exs_elim T k _ γ _)).
    refine (transport (fun φ => rderiv T (rand _ φ) _) (rwk_blk γ')^ _).
    refine (transport (rderiv T _) (rwk_blk γ)^ _).
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ _ (rd_and_fst T _ _)) (rd_replace T γ _ _)).
    refine (rd_reqs_app T (rd_reqs_sym T _) (rd_reqs_refl T _)).
    exact (rd_cut _ _ _ (rd_and_intro T _ _ _ (rd_and_snd T _ _)
             (rd_cut _ _ _ (rd_and_fst T _ _) (rd_subst _ _ _ d))) (rf_single T _ _ _ fg')).
  Defined. (* data: a derivation, which equations in R(T) use *)

End Converse.

(** One derivation is an equation of classes in R(T). *)
Definition rt_eq_of_deriv {Sg : FolSig} (T : RegTheory Sg) `{Funext} {a b : rt_ob}
  (f g : rfun T a b) (d : rderiv T f.1 g.1)
  : class_of (rfun_equiv T) f = class_of (rfun_equiv T) g
  := @qglue _ (rfun_equiv T) f g (d, rd_rfun_converse T f.2 g.2 d).

(** * 2. The terminal object *)

Section Terminal.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.

  (** [{· | ⊤}]. *)
  Definition rt_top : rt_ob (Sg := Sg) := (0%nat; rtop).

  (** [p(x̄)] itself, in scope [0 + m], is functional into [⊤]. *)
  Definition rbang_functional {m : nat} (p : rform Sg m) : RFunctional T p (rtop (n := 0)) p
    := Build_RFunctional T m 0 p rtop p
         (rd_and_intro T _ _ _ (transport (rderiv T p) (rsubst_var p)^ (rd_refl p)) (rd_top p))
         (rd_refl p) (rd_top _).

  Definition rfun_bang (a : rt_ob) : rfun T a rt_top := (a.2; rbang_functional a.2).

  Definition isterminal_rt_top : @IsTerminal (rt_cat T) rt_top.
  Proof.
    intro a. refine (Build_Contr _ (class_of _ (rfun_bang a)) _).
    srapply Quotient_ind_hprop. intro g.
    exact (rt_eq_of_deriv T (rfun_bang a) g (rf_total T _ _ _ g.2)).
  Defined. (* data: the unique morphism, which (d4) uses *)

End Terminal.

(** * 3. Examples *)

(** With no block the witness lemma is an equation of a formula. *)
Example rwk_rexs_blk_zero {Sg : FolSig} `{Funext} {m : nat} (γ : rform Sg (0 + m)%nat)
  : rwk 0 (rexs 0 γ) = rsubst γ (ovar 0 m) := idpath.

(** The converse of reflexivity starts from the domain condition. *)
Example rd_rfun_converse_refl `{Funext} {Sg : FolSig} (T : RegTheory Sg) {m k : nat}
  {p : rform Sg m} {q : rform Sg k} {γ : rform Sg (k + m)%nat} (fg : RFunctional T p q γ)
  : RFunctional T p q γ * rderiv T γ γ
  := (fg, rd_rfun_converse T fg fg (rd_refl γ)).

Example rt_eq_of_deriv_refl `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a b : rt_ob}
  (f : rfun T a b)
  : rt_eq_of_deriv T f f (rd_refl _) = qglue (rd_refl _, rd_rfun_converse T f.2 f.2 (rd_refl _))
  := idpath.

Example rt_top_unfold {Sg : FolSig} : rt_top (Sg := Sg) = (0%nat; rtop) := idpath.

(** The morphism into [{· | ⊤}] is the domain formula, total by [⊢]. *)
Example rfun_bang_unfold {Sg : FolSig} `{Funext} (T : RegTheory Sg) (a : rt_ob)
  : ((rfun_bang T a).1, rf_total T _ _ _ (rfun_bang T a).2) = (a.2, rd_refl a.2) := idpath.

Example rbang_functional_single {Sg : FolSig} `{Funext} (T : RegTheory Sg) {m : nat}
  (p : rform Sg m)
  : rf_single T _ _ _ (rbang_functional T p) = rd_top _ := idpath.

(** The center of contraction is the class of the domain formula. *)
Example isterminal_rt_top_center {Sg : FolSig} `{Funext} (T : RegTheory Sg) (a : rt_ob)
  : @center (rt_hom T a rt_top) (isterminal_rt_top T a) = class_of (rfun_equiv T) (rfun_bang T a)
  := idpath.
