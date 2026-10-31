(** Provably functional formulas, the morphisms of the syntactic
    category R(T) of a regular theory. A formula [γ(x̄, ȳ)] in scope
    [k + m] is provably functional from [p(x̄)] to [q(ȳ)] when it
    implies both, [p(x̄) ⊢ ∃ȳ γ(x̄, ȳ)], and
    [γ(x̄, ȳ₁) ∧ γ(x̄, ȳ₂) ⊢ ȳ₁ = ȳ₂]. Two copies of a block and the
    outer variables are the three blocks [blk1], [blk2], [blk3] of a
    scope [a + (b + c)]. The identity [p(x̄) ∧ x̄ = x̄'] is functional.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 6, p. 26.
    The derivations are kept as data in a record. Butz names the
    identity only through the projections of Lemma 6.1 (ii);
    single-valuedness is stated with [ȳ₂] innermost and concluded as
    [ȳ₂ = ȳ₁].

    Contents:
    1. Three blocks
    2. Provably functional formulas and the identity
    3. Examples

    Layer: Logic.
    Dependencies: Syntax, RegularSyntax, RegularCalculus,
    RegularDerived, RegularBlock; TypeTheory Binding, Substitution;
    Hierarchy FinSets, FinBlocks; HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularDerived RegularBlock.

(** * 1. Three blocks *)

Section Blocks.

  Context {Sg : FolSig}.

  (** The three blocks of scope [a + (b + c)], innermost first. *)
  Definition blk1 (a b c : nat) : Fin a -> term Sg (a + (b + c))%nat := bvar a (b + c).

  Definition blk2 (a b c : nat) (j : Fin b) : term Sg (a + (b + c))%nat
    := tvar (fin_r a (b + c) (fin_l b c j)).

  Definition blk3 (a b c : nat) (i : Fin c) : term Sg (a + (b + c))%nat
    := tvar (fin_r a (b + c) (fin_r b c i)).

End Blocks.

(** * 2. Provably functional formulas and the identity *)

Section Functional.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Funext}.

  (** A formula [γ(x̄, ȳ)] in scope [k + m] is provably functional from
      [p(x̄)] to [q(ȳ)] when it implies both, is total on [p], and is
      single-valued: [γ(x̄, ȳ₁) ∧ γ(x̄, ȳ₂) ⊢ ȳ₁ = ȳ₂], with [ȳ₂]
      innermost. *)
  Record RFunctional {m k : nat} (p : rform Sg m) (q : rform Sg k) (γ : rform Sg (k + m)%nat)
    := {
    rf_dom : rderiv T γ (rand (rwk k p) (rsubst q (bvar k m)));
    rf_total : rderiv T p (rexs k γ);
    rf_single : rderiv T (rand (rsubst γ (fin_app k m (blk2 k k m) (blk3 k k m)))
                            (rsubst γ (fin_app k m (blk1 k k m) (blk3 k k m))))
                  (reqs (blk2 k k m) (blk1 k k m)) }.

  (** One equation of a substituted tuple of equations. *)
  Definition rd_rsubst_reqs_proj {k m n : nat} (s t : Fin k -> term Sg m)
    (σ : Fin m -> term Sg n) (i : Fin k)
    : rderiv T (rsubst (reqs s t) σ) (req (subst (s i) σ) (subst (t i) σ))
    := transport (fun φ => rderiv T φ _) (rsubst_reqs s t σ)^ (rd_rconj_proj T _ i).

  Definition rd_req_transport {n : nat} {χ : rform Sg n} {s s' t t' : term Sg n}
    (ps : s = s') (pt : t = t') (d : rderiv T χ (req s t)) : rderiv T χ (req s' t')
    := transport (rderiv T χ) (ap011 req ps pt) d.

  (** The identity on [p(x̄)]: [p(x̄) ∧ x̄ = x̄'], with [x̄'] the block. *)
  Definition rid_form {m : nat} (p : rform Sg m) : rform Sg (m + m)%nat
    := rand (rwk m p) (reqs (ovar m m) (bvar m m)).

  Definition rid_functional {m : nat} (p : rform Sg m) : RFunctional p p (rid_form p).
  Proof.
    constructor.
    - exact (rd_and_intro T _ _ _ (rd_and_fst T _ _)
               (rd_cut _ _ _ (rd_and_comm T _ _) (rd_replace T p (ovar m m) (bvar m m)))).
    - refine (rd_cut _ _ _ _ (rd_exs_intro T m (rid_form p) tvar)).
      refine (rd_and_intro T _ _ _ _ _).
      + exact (transport (rderiv T p) (rwk_join m p tvar tvar @ rsubst_var p)^ (rd_refl p)).
      + refine (transport (rderiv T p) (rsubst_reqs _ _ _)^ (rd_rconj_intro T _ _)).
        intro i.
        exact (rd_req_transport (fin_app_r m m tvar tvar i)^ (fin_app_l m m tvar tvar i)^
                 (rd_cut _ _ _ (rd_top p) (rd_eq_refl (tvar i)))).
    - refine (rd_rconj_intro T _ _). intro i.
      pose (e := fun (ys : Fin m -> term Sg (m + (m + m))%nat) =>
                   rd_req_transport (fin_app_r m m ys (blk3 m m m) i) (fin_app_l m m ys _ i)
                     (rd_rsubst_reqs_proj (ovar m m) (bvar m m) (fin_app m m ys (blk3 m m m)) i)).
      exact (rd_trans T (rd_sym T (rd_cut _ _ _ (rd_and_fst T _ _) (rd_cut _ _ _ (rd_and_snd T _ _) (e _))))
               (rd_cut _ _ _ (rd_and_snd T _ _) (rd_cut _ _ _ (rd_and_snd T _ _) (e _)))).
  Defined. (* data: the three derivations, which composition uses *)

End Functional.

(** * 3. Examples *)

(** In scope [1 + (1 + 0)] the first block is the innermost variable. *)
Example blk1_blk2_one {Sg : FolSig}
  : (blk1 (Sg := Sg) 1 1 0 (inr tt), blk2 (Sg := Sg) 1 1 0 (inr tt)) = (tvar var0, tvar var1)
  := idpath.

Example blk3_one {Sg : FolSig} (i : Fin 1)
  : blk3 (Sg := Sg) 0 0 1 i = tvar i := idpath.

Example rd_rsubst_reqs_proj_unfold `{Funext} {Sg : FolSig} (T : RegTheory Sg) {k m n : nat}
  (s t : Fin k -> term Sg m) (σ : Fin m -> term Sg n) (i : Fin k)
  : rd_rsubst_reqs_proj T s t σ i
    = transport (fun φ => rderiv T φ _) (rsubst_reqs s t σ)^ (rd_rconj_proj T _ i) := idpath.

Example rd_req_transport_idpath {Sg : FolSig} (T : RegTheory Sg) {n : nat}
  {χ : rform Sg n} {s t : term Sg n} (d : rderiv T χ (req s t))
  : rd_req_transport T idpath idpath d = d := idpath.

(** The identity on a formula in one variable: [p(x) ∧ x = x']. *)
Example rid_form_one {Sg : FolSig} (p : rform Sg 1)
  : rid_form p = rand (rwk 1 p) (rand rtop (req (tvar var1) (tvar var0))) := idpath.

(** The identity on [⊤] in the empty context is functional, and its
    first derivation is the one built from replacement. *)
Example rid_functional_dom `{Funext} {Sg : FolSig} (T : RegTheory Sg)
  : rf_dom T _ _ _ (rid_functional T (rtop (n := 0)))
    = rd_and_intro T _ _ _ (rd_and_fst T _ _)
        (rd_cut _ _ _ (rd_and_comm T _ _) (rd_replace T rtop (ovar 0 0) (bvar 0 0)))
  := idpath.
