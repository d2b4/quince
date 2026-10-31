(** Composition of provably functional formulas. For [γ(x̄, ȳ)]
    functional from [p(x̄)] to [q(ȳ)] and [χ(ȳ, z̄)] functional from
    [q(ȳ)] to [r(z̄)], the composite [∃ȳ (γ(x̄, ȳ) ∧ χ(ȳ, z̄))] is
    functional from [p(x̄)] to [r(z̄)]: it implies both, since each
    factor does; it is total, by [γ]'s totality, then [χ]'s at [ȳ],
    and Frobenius; and it is single-valued, since two witnesses [ȳ₁],
    [ȳ₂] are equal by [γ]'s single-valuedness, after which
    replacement moves [χ(ȳ₂, z̄₂)] to [χ(ȳ₁, z̄₂)] and [χ]'s
    single-valuedness gives [z̄₁ = z̄₂]. Composition is monotone in
    both factors, so it is invariant under provable equivalence of
    either, and a formula provably equivalent to a functional one is
    functional.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 6, p. 26,
    which defines the composite and leaves "as an exercise to show
    that this is indeed well-defined": that exercise is this file and
    Logic/RegularLaws.v. Scope [k + (l + m)] holds [ȳ], [z̄], [x̄] as
    the blocks [blk1], [blk2], [blk3] of Logic/RegularFunctional.v.

    Contents:
    1. Substitutions through blocks, pointwise
    2. The composite and its monotonicity
    3. The composite is functional
    4. Functionality under provable equivalence
    5. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus,
    RegularDerived, RegularBlock, RegularFunctional; TypeTheory
    Binding, Substitution; Hierarchy FinSets, FinBlocks; HoTT Basics,
    Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularDerived RegularBlock
  RegularFunctional.

(** * 1. Substitutions through blocks, pointwise *)

(** A pointwise goal: compute pairs of tuples and lifted
    substitutions at a variable of either block; [blk_pw] first splits
    a variable of a scope [a + b] into the two blocks. *)
Ltac blk_simp :=
  repeat (first [rewrite fin_app_l | rewrite fin_app_r | rewrite lift_sub_fin_l
                | rewrite lift_sub_fin_r | progress (unfold blk1, blk2, blk3, bvar, ovar; cbn)]);
  reflexivity.

Ltac blk_pw := refine (fin_split_ind _ _ _ _ _); intro; blk_simp.

Section Pointwise.

  Context {Sg : FolSig} `{Funext}.

  Lemma rsubst_rsubst_pw {l m n : nat} (φ : rform Sg l) (σ : Fin l -> term Sg m)
    (τ : Fin m -> term Sg n) (ρ : Fin l -> term Sg n) (h : forall x, subst (σ x) τ = ρ x)
    : rsubst (rsubst φ σ) τ = rsubst φ ρ.
  Proof. exact (rsubst_rsubst φ σ τ @ rsubst_ext φ _ _ h). Qed.

  Lemma rsubst3_pw {l m n n' : nat} (φ : rform Sg l) (σ : Fin l -> term Sg m)
    (ρ : Fin m -> term Sg n) (τ : Fin n -> term Sg n') (υ : Fin l -> term Sg n')
    (h : forall x, subst (subst (σ x) ρ) τ = υ x)
    : rsubst (rsubst (rsubst φ σ) ρ) τ = rsubst φ υ.
  Proof. exact (ap (fun ψ => rsubst ψ τ) (rsubst_rsubst φ σ ρ) @ rsubst_rsubst_pw φ _ τ υ h). Qed.

  (** The factors of the composite, weakened under [ȳ], are the
      weakened domain and codomain. *)
  Lemma rcomp_wk_dom {m k l : nat} (p : rform Sg m)
    : rsubst (rwk k p) (fin_app k m (blk1 k l m) (blk3 k l m)) = rwk k (rwk l p).
  Proof.
    exact (rwk_join k p _ _ @ (rsubst_rsubst_pw p (ovar l m) (ovar k (l + m)) (blk3 k l m)
                                 (fun x => idpath))^).
  Qed.

  Lemma rcomp_wk_cod {m k l : nat} (r : rform Sg l)
    : rsubst (rsubst r (bvar l k)) (fin_app l k (blk2 k l m) (blk1 k l m))
      = rwk k (rsubst r (bvar l m)).
  Proof.
    exact (rsubst_rsubst_pw r (bvar l k) _ (blk2 k l m) (fin_app_l l k _ _)
           @ (rsubst_rsubst_pw r (bvar l m) (ovar k (l + m)) (blk2 k l m) (fun x => idpath))^).
  Qed.

  (** The factors with [z̄] bound outside [ȳ], at the witness [ȳ]. *)
  Lemma rcomp_total_l {m k l : nat} (γ : rform Sg (k + m)%nat)
    : rsubst (rsubst (rsubst γ (fin_app k m (blk1 k l m) (blk3 k l m)))
                (lift_sub k (lift_sub l (ovar k m))))
        (fin_app k (l + (k + m)) (blk2 l k m) tvar)
      = rwk l γ.
  Proof. apply rsubst3_pw. blk_pw. Qed.

  Lemma rcomp_total_r {m k l : nat} (χ : rform Sg (l + k)%nat)
    : rsubst (rsubst (rsubst χ (fin_app l k (blk2 k l m) (blk1 k l m)))
                (lift_sub k (lift_sub l (ovar k m))))
        (fin_app k (l + (k + m)) (blk2 l k m) tvar)
      = rsubst χ (lift_sub l (bvar k m)).
  Proof. apply rsubst3_pw. blk_pw. Qed.

  (** Instantiating the three blocks of [a + (b + c)] with
      [Ȳ₁], [Ȳ₂], [X̄]. *)
  Lemma blk_inst1 {a b c n : nat} (φ : rform Sg (a + c)%nat) (Y1 : Fin a -> term Sg n)
    (Y2 : Fin b -> term Sg n) (X : Fin c -> term Sg n)
    : rsubst (rsubst φ (fin_app a c (blk1 a b c) (blk3 a b c)))
        (fin_app a (b + c) Y1 (fin_app b c Y2 X))
      = rsubst φ (fin_app a c Y1 X).
  Proof. apply rsubst_rsubst_pw. blk_pw. Qed.

  Lemma blk_inst2 {a b c n : nat} (φ : rform Sg (b + c)%nat) (Y1 : Fin a -> term Sg n)
    (Y2 : Fin b -> term Sg n) (X : Fin c -> term Sg n)
    : rsubst (rsubst φ (fin_app b c (blk2 a b c) (blk3 a b c)))
        (fin_app a (b + c) Y1 (fin_app b c Y2 X))
      = rsubst φ (fin_app b c Y2 X).
  Proof. apply rsubst_rsubst_pw. blk_pw. Qed.

  Lemma blk_inst_reqs {a c n : nat} (Y1 Y2 : Fin a -> term Sg n) (X : Fin c -> term Sg n)
    : rsubst (reqs (blk2 a a c) (blk1 a a c)) (fin_app a (a + c) Y1 (fin_app a c Y2 X))
      = reqs Y2 Y1.
  Proof.
    refine (rsubst_reqs _ _ _ @ ap011 reqs (path_forall _ _ _) (path_forall _ _ _)); intro i;
      unfold blk1, blk2, bvar; cbn; rewrite ?fin_app_r, ?fin_app_l; reflexivity.
  Qed.

  (** Two copies of the composite in scope [l + (l + m)], each opened
      by Frobenius, live in scope [k + (k + (l + (l + m)))]: the two
      witnesses [ȳ₂], [ȳ₁] are [blk1] and [blk2], and [z̄₂], [z̄₁], [x̄]
      are read through [blk3]. *)
  Definition sv_z2 (m k l : nat) (j : Fin l) : term Sg (k + (k + (l + (l + m))))%nat
    := blk3 k k _ (fin_l l (l + m) j).

  Definition sv_z1 (m k l : nat) (j : Fin l) : term Sg (k + (k + (l + (l + m))))%nat
    := blk3 k k _ (fin_r l (l + m) (fin_l l m j)).

  Definition sv_x (m k l : nat) (i : Fin m) : term Sg (k + (k + (l + (l + m))))%nat
    := blk3 k k _ (fin_r l (l + m) (fin_r l m i)).

  Lemma rcomp_single_gB {m k l : nat} (γ : rform Sg (k + m)%nat)
    : rsubst (rsubst (rsubst γ (fin_app k m (blk1 k l m) (blk3 k l m)))
                (lift_sub k (fin_app l m (blk1 l l m) (blk3 l l m))))
        (lift_sub k (ovar k (l + (l + m))))
      = rsubst γ (fin_app k m (blk1 k k _) (sv_x m k l)).
  Proof. apply rsubst3_pw. unfold sv_x. blk_pw. Qed.

  Lemma rcomp_single_xB {m k l : nat} (χ : rform Sg (l + k)%nat)
    : rsubst (rsubst (rsubst χ (fin_app l k (blk2 k l m) (blk1 k l m)))
                (lift_sub k (fin_app l m (blk1 l l m) (blk3 l l m))))
        (lift_sub k (ovar k (l + (l + m))))
      = rsubst χ (fin_app l k (sv_z2 m k l) (blk1 k k _)).
  Proof. apply rsubst3_pw. unfold sv_z2. blk_pw. Qed.

  Lemma rcomp_single_gA {m k l : nat} (γ : rform Sg (k + m)%nat)
    : rsubst (rsubst (rsubst γ (fin_app k m (blk1 k l m) (blk3 k l m)))
                (lift_sub k (fin_app l m (blk2 l l m) (blk3 l l m))))
        (ovar k (k + (l + (l + m))))
      = rsubst γ (fin_app k m (blk2 k k _) (sv_x m k l)).
  Proof. apply rsubst3_pw. unfold sv_x. blk_pw. Qed.

  Lemma rcomp_single_xA {m k l : nat} (χ : rform Sg (l + k)%nat)
    : rsubst (rsubst (rsubst χ (fin_app l k (blk2 k l m) (blk1 k l m)))
                (lift_sub k (fin_app l m (blk2 l l m) (blk3 l l m))))
        (ovar k (k + (l + (l + m))))
      = rsubst χ (fin_app l k (sv_z1 m k l) (blk2 k k _)).
  Proof. apply rsubst3_pw. unfold sv_z1. blk_pw. Qed.

  Lemma rcomp_single_eqs {m k l : nat}
    : rwk k (rwk k (reqs (blk2 l l m) (blk1 l l m))) = reqs (sv_z1 m k l) (sv_z2 m k l).
  Proof.
    exact (rsubst_rsubst_pw _ (ovar k (l + (l + m))) (ovar k (k + (l + (l + m))))
             (blk3 k k _) (fun _ => idpath) @ rsubst_reqs _ _ _).
  Qed.

End Pointwise.

(** * 2. The composite and its monotonicity *)

Section Compose.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.

  (** [∃ȳ (γ(x̄, ȳ) ∧ χ(ȳ, z̄))], in scope [l + m]. *)
  Definition rcomp {m k l : nat} (γ : rform Sg (k + m)%nat) (χ : rform Sg (l + k)%nat)
    : rform Sg (l + m)%nat
    := rexs k (rand (rsubst γ (fin_app k m (blk1 k l m) (blk3 k l m)))
                 (rsubst χ (fin_app l k (blk2 k l m) (blk1 k l m)))).

  Definition rd_rcomp_mono {m k l : nat} {γ γ' : rform Sg (k + m)%nat}
    {χ χ' : rform Sg (l + k)%nat} (d : rderiv T γ γ') (e : rderiv T χ χ')
    : rderiv T (rcomp γ χ) (rcomp γ' χ')
    := rd_exs_mono T k (rd_and_mono T (rd_subst _ _ _ d) (rd_subst _ _ _ e)).

  (** Equations between tuples: reflexivity, and two blocks at once. *)
  Definition rd_reqs_refl {n a : nat} {χ0 : rform Sg n} (s : Fin a -> term Sg n)
    : rderiv T χ0 (reqs s s)
    := rd_rconj_intro T _ (fun i => rd_cut _ _ _ (rd_top _) (rd_eq_refl _)).

  Definition rd_reqs_app {n a b : nat} {χ0 : rform Sg n} {s s' : Fin a -> term Sg n}
    {t t' : Fin b -> term Sg n} (d : rderiv T χ0 (reqs s s')) (e : rderiv T χ0 (reqs t t'))
    : rderiv T χ0 (reqs (fin_app a b s t) (fin_app a b s' t')).
  Proof.
    refine (rd_rconj_intro T _ (fin_split_ind a b _ _ _)); intro i.
    - exact (rd_req_transport T (fin_app_l a b s t i)^ (fin_app_l a b s' t' i)^
               (rd_cut _ _ _ d (rd_rconj_proj T _ i))).
    - exact (rd_req_transport T (fin_app_r a b s t i)^ (fin_app_r a b s' t' i)^
               (rd_cut _ _ _ e (rd_rconj_proj T _ i))).
  Defined. (* data: a derivation, which single-valuedness composes *)

  (** Single-valuedness read at two tuples [Ȳ₂], [Ȳ₁] over [X̄]. *)
  Definition rd_single_at {a c n : nat} {φ : rform Sg (a + c)%nat}
    (d : rderiv T (rand (rsubst φ (fin_app a c (blk2 a a c) (blk3 a a c)))
                    (rsubst φ (fin_app a c (blk1 a a c) (blk3 a a c))))
           (reqs (blk2 a a c) (blk1 a a c)))
    (Y1 Y2 : Fin a -> term Sg n) (X : Fin c -> term Sg n)
    : rderiv T (rand (rsubst φ (fin_app a c Y2 X)) (rsubst φ (fin_app a c Y1 X))) (reqs Y2 Y1)
    := transport (fun ψ => rderiv T ψ _) (ap011 rand (blk_inst2 φ Y1 Y2 X) (blk_inst1 φ Y1 Y2 X))
         (transport (rderiv T _) (blk_inst_reqs Y1 Y2 X)
            (rd_subst _ _ (fin_app a (a + c) Y1 (fin_app a c Y2 X)) d)).

  (** * 3. The composite is functional *)

  Context {m k l : nat} {p : rform Sg m} {q : rform Sg k} {r : rform Sg l}
    {γ : rform Sg (k + m)%nat} {χ : rform Sg (l + k)%nat}.

  (** The domain and totality of the composite need only the domains
      and totality of the factors, not their single-valuedness. *)
  Definition rd_rcomp_dom (dg : rderiv T γ (rand (rwk k p) (rsubst q (bvar k m))))
    (dx : rderiv T χ (rand (rwk l q) (rsubst r (bvar l k))))
    : rderiv T (rcomp γ χ) (rand (rwk l p) (rsubst r (bvar l m)))
    := rd_exs_elim T k _ (rand (rwk l p) (rsubst r (bvar l m))) (rd_and_mono T
         (transport (rderiv T _) (rcomp_wk_dom p)
            (rd_cut _ _ _ (rd_subst _ _ _ dg) (rd_and_fst T _ _)))
         (transport (rderiv T _) (rcomp_wk_cod r)
            (rd_cut _ _ _ (rd_subst _ _ _ dx) (rd_and_snd T _ _)))).

  Definition rd_rcomp_total (dg : rderiv T γ (rand (rwk k p) (rsubst q (bvar k m))))
    (tg : rderiv T p (rexs k γ)) (tx : rderiv T q (rexs l χ))
    : rderiv T p (rexs l (rcomp γ χ)).
  Proof.
    refine (rd_cut _ _ _ tg (rd_exs_elim T k γ _ _)).
    refine (transport (rderiv T γ) (rsubst_rexs l _ _ @ ap (rexs l) (rsubst_rexs k _ _))^ _).
    refine (rd_cut _ _ _ _ (rd_exs_mono T l (rd_exs_intro T k _ (blk2 l k m)))).
    refine (transport (fun φ => rderiv T γ (rexs l φ))
              (ap011 rand (rcomp_total_l γ) (rcomp_total_r χ))^ _).
    refine (rd_cut _ _ _ _ (rd_cut _ _ _ (rd_exs_frob T l _ γ) (rd_exs_mono T l (rd_and_comm T _ _)))).
    refine (rd_and_intro T _ _ _ _ (rd_refl _)).
    exact (transport (rderiv T γ) (rsubst_rexs l χ (bvar k m))
             (rd_cut _ _ _ (rd_cut _ _ _ dg (rd_and_snd T _ _))
                (rd_subst _ _ (bvar k m) tx))).
  Defined. (* data: a derivation, which the category's composition uses *)

  (** The core of single-valuedness, over two witnesses [ȳ₂], [ȳ₁]. *)
  Definition RCompCore : Type
    := rderiv T (rand (rand (rsubst γ (fin_app k m (blk1 k k _) (sv_x m k l)))
                         (rsubst χ (fin_app l k (sv_z2 m k l) (blk1 k k _))))
                   (rand (rsubst γ (fin_app k m (blk2 k k _) (sv_x m k l)))
                         (rsubst χ (fin_app l k (sv_z1 m k l) (blk2 k k _)))))
         (reqs (sv_z1 m k l) (sv_z2 m k l)).

  (** Single-valuedness from its core: Frobenius twice opens both
      copies of the composite, and two eliminations close them around
      the core. *)
  Definition rd_rcomp_single (core : RCompCore)
    : rderiv T (rand (rsubst (rcomp γ χ) (fin_app l m (blk2 l l m) (blk3 l l m)))
                  (rsubst (rcomp γ χ) (fin_app l m (blk1 l l m) (blk3 l l m))))
        (reqs (blk2 l l m) (blk1 l l m)).
  Proof.
    refine (transport (fun φ => rderiv T φ _) (ap011 rand (rsubst_rexs k _ _) (rsubst_rexs k _ _))^ _).
    refine (rd_cut _ _ _ (rd_exs_frob T k _ _) _).
    refine (transport (fun φ => rderiv T (rexs k (rand _ φ)) _)
              (rsubst_rexs k _ (ovar k (l + (l + m))))^ _).
    refine (rd_cut _ _ _ (rd_exs_mono T k (rd_cut _ _ _ (rd_and_comm T _ _) (rd_exs_frob T k _ _))) _).
    refine (rd_exs_elim T k _ _ (rd_exs_elim T k _ _ _)).
    refine (transport (fun φ => rderiv T φ _)
              (ap011 rand (ap011 rand (rcomp_single_gB γ) (rcomp_single_xB χ))
                 (ap011 rand (rcomp_single_gA γ) (rcomp_single_xA χ)))^ _).
    exact (transport (rderiv T _) rcomp_single_eqs^ core).
  Defined. (* data: a derivation, which the category's composition uses *)

  Context (fg : RFunctional T p q γ) (fx : RFunctional T q r χ).

  (** [γ(x̄, ȳ₂) ∧ χ(ȳ₂, z̄₂) ∧ γ(x̄, ȳ₁) ∧ χ(ȳ₁, z̄₁) ⊢ z̄₁ = z̄₂]:
      [ȳ₂ = ȳ₁] by [γ], so [χ(ȳ₁, z̄₂)] by replacement, and then
      [z̄₁ = z̄₂] by [χ]. *)
  Definition rd_rcomp_core : RCompCore.
  Proof.
    unfold RCompCore.
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ (rd_cut _ _ _ (rd_and_snd T _ _) (rd_and_snd T _ _)) _)
              (rd_single_at (rf_single T _ _ _ fx) (sv_z2 m k l) (sv_z1 m k l) (blk2 k k _))).
    refine (rd_cut _ _ _ (rd_and_intro T _ _ _ (rd_reqs_app (rd_reqs_refl (sv_z2 m k l)) _)
                            (rd_cut _ _ _ (rd_and_fst T _ _) (rd_and_snd T _ _)))
              (rd_replace T χ (fin_app l k (sv_z2 m k l) (blk1 k k _))
                 (fin_app l k (sv_z2 m k l) (blk2 k k _)))).
    exact (rd_cut _ _ _ (rd_and_mono T (rd_and_fst T _ _) (rd_and_fst T _ _))
             (rd_single_at (rf_single T _ _ _ fg) (blk2 k k _) (blk1 k k _) (sv_x m k l))).
  Defined. (* data: a derivation, which single-valuedness composes *)

  Definition rcomp_functional : RFunctional T p r (rcomp γ χ)
    := Build_RFunctional T _ _ p r (rcomp γ χ) (rd_rcomp_dom (rf_dom T _ _ _ fg) (rf_dom T _ _ _ fx))
         (rd_rcomp_total (rf_dom T _ _ _ fg) (rf_total T _ _ _ fg) (rf_total T _ _ _ fx))
         (rd_rcomp_single rd_rcomp_core).

End Compose.

(** * 4. Functionality under provable equivalence *)

Section Equiv.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.

  (** A formula provably equivalent to a functional one is functional;
      with [rd_rcomp_mono] both ways, the composite of equivalent
      factors is equivalent. *)
  Definition rf_equiv {m k : nat} {p : rform Sg m} {q : rform Sg k} {γ γ' : rform Sg (k + m)%nat}
    (f : RFunctional T p q γ) (d : rderiv T γ γ') (e : rderiv T γ' γ) : RFunctional T p q γ'
    := Build_RFunctional T _ _ p q γ' (rd_cut _ _ _ e (rf_dom T _ _ _ f))
         (rd_cut _ _ _ (rf_total T _ _ _ f) (rd_exs_mono T k d))
         (rd_cut _ _ _ (rd_and_mono T (rd_subst _ _ _ e) (rd_subst _ _ _ e)) (rf_single T _ _ _ f)).

End Equiv.

(** * 5. Examples *)

(** With one variable in each block, the single-valuedness scope has
    five: [ȳ₂], [ȳ₁], [z₂], [z₁], [x], innermost first. *)
Example sv_one {Sg : FolSig}
  : (sv_z2 (Sg := Sg) 1 1 1 (inr tt), sv_z1 (Sg := Sg) 1 1 1 (inr tt), sv_x (Sg := Sg) 1 1 1 (inr tt))
    = (tvar (fin_r 2 3 (inr tt)), tvar (fin_r 3 2 (inr tt)), tvar (fin_r 4 1 (inr tt)))
  := idpath.

(** Over a one-variable middle block the composite is one [∃]. *)
Example rcomp_one {Sg : FolSig} {m l : nat} (γ : rform Sg (1 + m)%nat) (χ : rform Sg (l + 1)%nat)
  : rcomp γ χ = rex (rand (rsubst γ (fin_app 1 m (blk1 1 l m) (blk3 1 l m)))
                      (rsubst χ (fin_app l 1 (blk2 1 l m) (blk1 1 l m))))
  := idpath.

Example rd_rcomp_mono_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) {m k l : nat}
  {γ γ' : rform Sg (k + m)%nat} {χ χ' : rform Sg (l + k)%nat} (d : rderiv T γ γ') (e : rderiv T χ χ')
  : rd_rcomp_mono T d e = rd_exs_mono T k (rd_and_mono T (rd_subst _ _ _ d) (rd_subst _ _ _ e))
  := idpath.

(** Over empty tuples the equations are [⊤]. *)
Example rd_reqs_refl_zero `{Funext} {Sg : FolSig} (T : RegTheory Sg) {n : nat} (χ0 : rform Sg n)
  (s : Fin 0 -> term Sg n)
  : rd_reqs_refl T (χ0 := χ0) s = rd_top χ0 := idpath.

Example rd_reqs_app_zero `{Funext} {Sg : FolSig} (T : RegTheory Sg) {n : nat} (χ0 : rform Sg n)
  (s s' t t' : Fin 0 -> term Sg n) (d : rderiv T χ0 (reqs s s')) (e : rderiv T χ0 (reqs t t'))
  : rd_reqs_app T (a := 0) (b := 0) d e = rd_top χ0 := idpath.

Example rd_single_at_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) {a c n : nat}
  {φ : rform Sg (a + c)%nat} d (Y1 Y2 : Fin a -> term Sg n) (X : Fin c -> term Sg n)
  : rd_single_at T (φ := φ) d Y1 Y2 X
    = transport (fun ψ => rderiv T ψ _) (ap011 rand (blk_inst2 φ Y1 Y2 X) (blk_inst1 φ Y1 Y2 X))
        (transport (rderiv T _) (blk_inst_reqs Y1 Y2 X)
           (rd_subst _ _ (fin_app a (a + c) Y1 (fin_app a c Y2 X)) d))
  := idpath.

(** The identity composed with itself is functional, and the
    composite's three derivations are those of section 3. *)
Example rcomp_id_id `{Funext} {Sg : FolSig} (T : RegTheory Sg) {m : nat} (p : rform Sg m)
  : RFunctional T p p (rcomp (rid_form p) (rid_form p))
  := rcomp_functional T (rid_functional T p) (rid_functional T p).

Example rcomp_functional_parts `{Funext} {Sg : FolSig} (T : RegTheory Sg) {m k l : nat}
  {p : rform Sg m} {q : rform Sg k} {r : rform Sg l} {γ : rform Sg (k + m)%nat}
  {χ : rform Sg (l + k)%nat} (fg : RFunctional T p q γ) (fx : RFunctional T q r χ)
  : (rf_dom T _ _ _ (rcomp_functional T fg fx), rf_total T _ _ _ (rcomp_functional T fg fx),
     rf_single T _ _ _ (rcomp_functional T fg fx))
    = (rd_rcomp_dom T (rf_dom T _ _ _ fg) (rf_dom T _ _ _ fx),
       rd_rcomp_total T (rf_dom T _ _ _ fg) (rf_total T _ _ _ fg) (rf_total T _ _ _ fx),
       rd_rcomp_single T (rd_rcomp_core T fg fx))
  := idpath.

Example rf_equiv_dom `{Funext} {Sg : FolSig} (T : RegTheory Sg) {m k : nat} {p : rform Sg m}
  {q : rform Sg k} {γ γ' : rform Sg (k + m)%nat} (f : RFunctional T p q γ) (d : rderiv T γ γ')
  (e : rderiv T γ' γ)
  : rf_dom T _ _ _ (rf_equiv T f d e) = rd_cut _ _ _ e (rf_dom T _ _ _ f) := idpath.
